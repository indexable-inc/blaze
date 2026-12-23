//! COFF relocatable object and Windows `.lib` import archive reader & relocator
//! (`IMAGE_FILE_MACHINE_AMD64 = 0x8664`, `IMAGE_FILE_MACHINE_ARM64 = 0xAA64`).
//!
//! Parsing and verification borrow the input bytes without allocating.
//!
//! - [`VerifiedCoff`] proves header, section table, `/N` long section names via the COFF string
//!   table, `IMAGE_SCN_LNK_NRELOC_OVFL` extended relocation counts, symbol table + auxiliary
//!   records, and all relocation entries are bounds-checked and valid once at construction.
//! - [`VerifiedShortImport`] proves Windows import-library short import headers
//!   (`Sig1 == 0x0000`, `Sig2 == 0xFFFF`, `IMPORT_OBJECT_HDR`) so `.lib` import archives from
//!   the Windows SDK / MSVC / UCRT resolve cleanly.
//! - [`VerifiedCoffLib`] proves a Windows `.lib` (`!<arch>\n`) archive whose members are either
//!   standard COFF objects or short import headers, skipping linker symbol-index members (`/`).
//! - [`apply_relocation`] applies AMD64 and ARM64 COFF relocations with exact bounds, alignment,
//!   and range checks.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

/// `IMAGE_FILE_MACHINE_AMD64`.
pub const IMAGE_FILE_MACHINE_AMD64: u16 = 0x8664;
/// `IMAGE_FILE_MACHINE_ARM64`.
pub const IMAGE_FILE_MACHINE_ARM64: u16 = 0xAA64;

/// Size of `IMAGE_FILE_HEADER` (COFF header).
pub const COFF_HEADER_LEN: usize = 20;
/// Size of `IMAGE_SECTION_HEADER`.
pub const COFF_SECTION_HEADER_LEN: usize = 40;
/// Size of `IMAGE_SYMBOL` (standard COFF symbol record and auxiliary record).
pub const COFF_SYMBOL_LEN: usize = 18;
/// Size of `IMAGE_RELOCATION`.
pub const COFF_RELOC_LEN: usize = 10;
/// Size of `IMPORT_OBJECT_HEADER`.
pub const IMPORT_OBJECT_HDR_LEN: usize = 20;

/// Short import header `Sig1` (`IMAGE_FILE_MACHINE_UNKNOWN`).
pub const IMPORT_OBJECT_SIG1: u16 = 0x0000;
/// Short import header `Sig2` (`IMPORT_OBJECT_HDR_SIG2`).
pub const IMPORT_OBJECT_SIG2: u16 = 0xFFFF;
/// Short import header version (`IMPORT_OBJECT_HDR_VERSION`).
pub const IMPORT_OBJECT_VERSION: u16 = 0;

// Section characteristics.
pub const IMAGE_SCN_CNT_CODE: u32 = 0x0000_0020;
pub const IMAGE_SCN_CNT_INITIALIZED_DATA: u32 = 0x0000_0040;
pub const IMAGE_SCN_CNT_UNINITIALIZED_DATA: u32 = 0x0000_0080;
pub const IMAGE_SCN_LNK_INFO: u32 = 0x0000_0200;
pub const IMAGE_SCN_LNK_REMOVE: u32 = 0x0000_0800;
pub const IMAGE_SCN_LNK_COMDAT: u32 = 0x0000_1000;
pub const IMAGE_SCN_ALIGN_MASK: u32 = 0x00F0_0000;
pub const IMAGE_SCN_LNK_NRELOC_OVFL: u32 = 0x0100_0000;
pub const IMAGE_SCN_MEM_DISCARDABLE: u32 = 0x0200_0000;
pub const IMAGE_SCN_MEM_EXECUTE: u32 = 0x2000_0000;
pub const IMAGE_SCN_MEM_READ: u32 = 0x4000_0000;
pub const IMAGE_SCN_MEM_WRITE: u32 = 0x8000_0000;

// Special COFF symbol section numbers.
pub const IMAGE_SYM_UNDEFINED: i16 = 0;
pub const IMAGE_SYM_ABSOLUTE: i16 = -1;
pub const IMAGE_SYM_DEBUG: i16 = -2;

// COFF symbol storage classes.
pub const IMAGE_SYM_CLASS_EXTERNAL: u8 = 2;
pub const IMAGE_SYM_CLASS_STATIC: u8 = 3;
pub const IMAGE_SYM_CLASS_LABEL: u8 = 6;
pub const IMAGE_SYM_CLASS_FUNCTION: u8 = 101;
pub const IMAGE_SYM_CLASS_FILE: u8 = 103;
pub const IMAGE_SYM_CLASS_SECTION: u8 = 104;
pub const IMAGE_SYM_CLASS_WEAK_EXTERNAL: u8 = 105;
pub const IMAGE_SYM_CLASS_CLR_TOKEN: u8 = 107;

// COMDAT selection values in Section Definition auxiliary records.
pub const IMAGE_COMDAT_SELECT_NODUPLICATES: u8 = 1;
pub const IMAGE_COMDAT_SELECT_ANY: u8 = 2;
pub const IMAGE_COMDAT_SELECT_SAME_SIZE: u8 = 3;
pub const IMAGE_COMDAT_SELECT_EXACT_MATCH: u8 = 4;
pub const IMAGE_COMDAT_SELECT_ASSOCIATIVE: u8 = 5;
pub const IMAGE_COMDAT_SELECT_LARGEST: u8 = 6;

// Weak external characteristics.
pub const IMAGE_WEAK_EXTERN_SEARCH_NOLIBRARY: u32 = 1;
pub const IMAGE_WEAK_EXTERN_SEARCH_LIBRARY: u32 = 2;
pub const IMAGE_WEAK_EXTERN_SEARCH_ALIAS: u32 = 3;

// AMD64 relocation types (`IMAGE_REL_AMD64_*`).
pub const IMAGE_REL_AMD64_ABSOLUTE: u16 = 0x0000;
pub const IMAGE_REL_AMD64_ADDR64: u16 = 0x0001;
pub const IMAGE_REL_AMD64_ADDR32: u16 = 0x0002;
pub const IMAGE_REL_AMD64_ADDR32NB: u16 = 0x0003;
pub const IMAGE_REL_AMD64_REL32: u16 = 0x0004;
pub const IMAGE_REL_AMD64_REL32_1: u16 = 0x0005;
pub const IMAGE_REL_AMD64_REL32_2: u16 = 0x0006;
pub const IMAGE_REL_AMD64_REL32_3: u16 = 0x0007;
pub const IMAGE_REL_AMD64_REL32_4: u16 = 0x0008;
pub const IMAGE_REL_AMD64_REL32_5: u16 = 0x0009;
pub const IMAGE_REL_AMD64_SECTION: u16 = 0x000A;
pub const IMAGE_REL_AMD64_SECREL: u16 = 0x000B;

// ARM64 relocation types (`IMAGE_REL_ARM64_*`).
pub const IMAGE_REL_ARM64_ABSOLUTE: u16 = 0x0000;
pub const IMAGE_REL_ARM64_ADDR32: u16 = 0x0001;
pub const IMAGE_REL_ARM64_ADDR32NB: u16 = 0x0002;
pub const IMAGE_REL_ARM64_BRANCH26: u16 = 0x0003;
pub const IMAGE_REL_ARM64_PAGEBASE_REL21: u16 = 0x0004;
pub const IMAGE_REL_ARM64_REL21: u16 = 0x0005;
pub const IMAGE_REL_ARM64_PAGEOFFSET_12A: u16 = 0x0006;
pub const IMAGE_REL_ARM64_PAGEOFFSET_12L: u16 = 0x0007;
pub const IMAGE_REL_ARM64_SECREL: u16 = 0x0008;
pub const IMAGE_REL_ARM64_SECTION: u16 = 0x000D;
pub const IMAGE_REL_ARM64_ADDR64: u16 = 0x000E;
pub const IMAGE_REL_ARM64_BRANCH19: u16 = 0x000F;
pub const IMAGE_REL_ARM64_BRANCH14: u16 = 0x0010;

/// Supported COFF target machine architectures.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CoffMachine {
    Amd64,
    Arm64,
}

impl CoffMachine {
    /// Parses a COFF machine field (`0x8664` or `0xAA64`).
    pub fn from_raw(machine: u16) -> Result<Self, CoffError> {
        match machine {
            IMAGE_FILE_MACHINE_AMD64 => Ok(Self::Amd64),
            IMAGE_FILE_MACHINE_ARM64 => Ok(Self::Arm64),
            other => Err(CoffError::UnsupportedMachine { machine: other }),
        }
    }

    /// Raw COFF `Machine` constant.
    pub const fn to_raw(self) -> u16 {
        match self {
            Self::Amd64 => IMAGE_FILE_MACHINE_AMD64,
            Self::Arm64 => IMAGE_FILE_MACHINE_ARM64,
        }
    }
}

/// Typed error for COFF verification, short import verification, `.lib` reading, and relocation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CoffError {
    /// Bytes ended before the structure at `at` completed.
    Truncated { at: u32 },
    /// Machine field is neither AMD64 (`0x8664`) nor ARM64 (`0xAA64`).
    UnsupportedMachine { machine: u16 },
    /// Relocation type code is not supported for `machine`.
    UnsupportedReloc { machine: CoffMachine, kind: u16, at: u32 },
    /// Structural invariant violation named by `what` at byte offset `at`.
    Malformed { what: &'static str, at: u32 },
    /// Relocation site runs outside the target section slice.
    RelocOutOfRange { at: u32 },
    /// Relocation target or displacement violates required instruction alignment.
    RelocMisaligned { at: u32 },
    /// Relocation displacement or value does not fit in its encoded bit width.
    RelocOverflow { at: u32 },
    /// Archive framing or member header error in a `.lib` file.
    InvalidArchive { what: &'static str, at: u32 },
}

/// Decoded COFF relocation kind (AMD64 and ARM64).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CoffRelocKind {
    Absolute,
    Addr64,
    Addr32,
    Addr32Nb,
    Rel32,
    Rel32_1,
    Rel32_2,
    Rel32_3,
    Rel32_4,
    Rel32_5,
    SecRel,
    Section,
    Arm64Branch26,
    Arm64PageBaseRel21,
    Arm64Rel21,
    Arm64PageOffset12A,
    Arm64PageOffset12L,
    Arm64Branch19,
    Arm64Branch14,
}

impl CoffRelocKind {
    /// Decodes a raw COFF relocation `Type` field for `machine`.
    pub fn from_raw(machine: CoffMachine, raw: u16, at: u32) -> Result<Self, CoffError> {
        match machine {
            CoffMachine::Amd64 => match raw {
                IMAGE_REL_AMD64_ABSOLUTE => Ok(Self::Absolute),
                IMAGE_REL_AMD64_ADDR64 => Ok(Self::Addr64),
                IMAGE_REL_AMD64_ADDR32 => Ok(Self::Addr32),
                IMAGE_REL_AMD64_ADDR32NB => Ok(Self::Addr32Nb),
                IMAGE_REL_AMD64_REL32 => Ok(Self::Rel32),
                IMAGE_REL_AMD64_REL32_1 => Ok(Self::Rel32_1),
                IMAGE_REL_AMD64_REL32_2 => Ok(Self::Rel32_2),
                IMAGE_REL_AMD64_REL32_3 => Ok(Self::Rel32_3),
                IMAGE_REL_AMD64_REL32_4 => Ok(Self::Rel32_4),
                IMAGE_REL_AMD64_REL32_5 => Ok(Self::Rel32_5),
                IMAGE_REL_AMD64_SECTION => Ok(Self::Section),
                IMAGE_REL_AMD64_SECREL => Ok(Self::SecRel),
                _ => Err(CoffError::UnsupportedReloc { machine, kind: raw, at }),
            },
            CoffMachine::Arm64 => match raw {
                IMAGE_REL_ARM64_ABSOLUTE => Ok(Self::Absolute),
                IMAGE_REL_ARM64_ADDR32 => Ok(Self::Addr32),
                IMAGE_REL_ARM64_ADDR32NB => Ok(Self::Addr32Nb),
                IMAGE_REL_ARM64_BRANCH26 => Ok(Self::Arm64Branch26),
                IMAGE_REL_ARM64_PAGEBASE_REL21 => Ok(Self::Arm64PageBaseRel21),
                IMAGE_REL_ARM64_REL21 => Ok(Self::Arm64Rel21),
                IMAGE_REL_ARM64_PAGEOFFSET_12A => Ok(Self::Arm64PageOffset12A),
                IMAGE_REL_ARM64_PAGEOFFSET_12L => Ok(Self::Arm64PageOffset12L),
                IMAGE_REL_ARM64_SECREL => Ok(Self::SecRel),
                IMAGE_REL_ARM64_SECTION => Ok(Self::Section),
                IMAGE_REL_ARM64_ADDR64 => Ok(Self::Addr64),
                IMAGE_REL_ARM64_BRANCH19 => Ok(Self::Arm64Branch19),
                IMAGE_REL_ARM64_BRANCH14 => Ok(Self::Arm64Branch14),
                _ => Err(CoffError::UnsupportedReloc { machine, kind: raw, at }),
            },
        }
    }

    /// Number of bytes at the relocation site read and rewritten by this relocation.
    pub const fn patch_width(self) -> u32 {
        match self {
            Self::Absolute => 0,
            Self::Section => 2,
            Self::Addr64 => 8,
            Self::Addr32
            | Self::Addr32Nb
            | Self::Rel32
            | Self::Rel32_1
            | Self::Rel32_2
            | Self::Rel32_3
            | Self::Rel32_4
            | Self::Rel32_5
            | Self::SecRel
            | Self::Arm64Branch26
            | Self::Arm64PageBaseRel21
            | Self::Arm64Rel21
            | Self::Arm64PageOffset12A
            | Self::Arm64PageOffset12L
            | Self::Arm64Branch19
            | Self::Arm64Branch14 => 4,
        }
    }
}

/// One COFF relocation record.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CoffReloc {
    pub virtual_address: u32,
    pub symbol_index: u32,
    pub kind: CoffRelocKind,
}

/// Decoded COFF section view borrowing from a [`VerifiedCoff`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CoffSection<'a> {
    /// 0-based section index (symbol `SectionNumber` is `index + 1`).
    pub index: u16,
    pub name: &'a [u8],
    pub virtual_size: u32,
    pub virtual_address: u32,
    pub size_of_raw_data: u32,
    pub raw_data: &'a [u8],
    pub characteristics: u32,
    pub align_log2: u8,
    pub reloc_count: u32,
    reloc_offset: usize,
}

impl<'a> CoffSection<'a> {
    /// Whether this section is marked `IMAGE_SCN_LNK_COMDAT`.
    pub const fn is_comdat(&self) -> bool {
        (self.characteristics & IMAGE_SCN_LNK_COMDAT) != 0
    }

    /// Whether this section holds uninitialized data (`IMAGE_SCN_CNT_UNINITIALIZED_DATA`).
    pub const fn is_bss(&self) -> bool {
        (self.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA) != 0
    }

    /// Whether this section is discardable (`IMAGE_SCN_MEM_DISCARDABLE` or `IMAGE_SCN_LNK_REMOVE`).
    pub const fn is_discardable(&self) -> bool {
        (self.characteristics & (IMAGE_SCN_MEM_DISCARDABLE | IMAGE_SCN_LNK_REMOVE)) != 0
    }
}

/// Decoded `SectionNumber` field of a COFF symbol.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CoffSectionNumber {
    Undefined,
    Absolute,
    Debug,
    /// 1-based section number, proven in `1..=section_count`.
    Section(u16),
}

/// Decoded primary COFF symbol view borrowing from a [`VerifiedCoff`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CoffSymbol<'a> {
    /// 0-based index in the COFF symbol table (matches relocation `symbol_index`).
    pub index: u32,
    pub name: &'a [u8],
    pub value: u32,
    pub section: CoffSectionNumber,
    pub sym_type: u16,
    pub storage_class: u8,
    pub aux_count: u8,
    /// Raw bytes of the `aux_count` auxiliary records immediately following this symbol.
    pub aux_bytes: &'a [u8],
}

/// Auxiliary format 5: Section Definition (`IMAGE_AUX_SYMBOL_SECTION_DEF`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CoffAuxSectionDef {
    pub length: u32,
    pub number_of_relocations: u16,
    pub number_of_linenumbers: u16,
    pub checksum: u32,
    pub number: u16,
    pub selection: u8,
}

/// Auxiliary format 3: Weak External (`IMAGE_AUX_SYMBOL_WEAK_EXTERNAL`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CoffAuxWeakExternal {
    pub tag_index: u32,
    pub characteristics: u32,
}

/// Typed view over one 18-byte COFF auxiliary symbol record.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CoffAuxRecord<'a> {
    SectionDef(CoffAuxSectionDef),
    WeakExternal(CoffAuxWeakExternal),
    File(&'a [u8]),
    Raw(&'a [u8]),
}

/// Rule-74 verify-once proof wrapper over a standard COFF object file.
///
/// Constructible exclusively via [`VerifiedCoff::verify`]. Once verified, every section header,
/// `/N` long section name, extended relocation table (`IMAGE_SCN_LNK_NRELOC_OVFL`), symbol table
/// entry, auxiliary record slice, and active relocation target index is proven in-bounds and
/// structurally valid. ABSOLUTE padding records carry no target.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedCoff<'a> {
    bytes: &'a [u8],
    machine: CoffMachine,
    time_date_stamp: u32,
    characteristics: u16,
    section_table_offset: usize,
    section_count: u16,
    sym_table_offset: usize,
    sym_count: u32,
    strtab: &'a [u8],
}

// Distance from each block boundary to the first primary slot at or after it.
// An auxiliary run is at most 255 slots. Even a 4 GiB file has fewer than
// 2^28 slots, so the large-object stride covers the full input domain.
const PRIMARY_BLOCKS: usize = 1 << 14;

impl<'a> VerifiedCoff<'a> {
    // Standard COFF reserves 0xff00..=0xffff for special section numbers.
    const MAX_SECTION: u16 = 0xfeff;

    /// Verifies `bytes` as a standard AMD64 or ARM64 COFF object file in a single pass.
    pub fn verify(bytes: &'a [u8]) -> Result<Self, CoffError> {
        if u32::try_from(bytes.len()).is_err() {
            return Err(CoffError::Malformed { what: "coff object exceeds 4 GiB", at: 0 });
        }
        if bytes.len() < COFF_HEADER_LEN {
            return Err(CoffError::Truncated { at: 0 });
        }
        let raw_machine = u16_at(bytes, 0)?;
        let raw_sec_count = u16_at(bytes, 2)?;
        if raw_machine == IMPORT_OBJECT_SIG1 && raw_sec_count == IMPORT_OBJECT_SIG2 {
            return Err(CoffError::Malformed {
                what: "short import header (Sig1=0, Sig2=0xFFFF) passed to VerifiedCoff::verify",
                at: 0,
            });
        }
        let machine = CoffMachine::from_raw(raw_machine)?;
        if raw_sec_count > Self::MAX_SECTION {
            return Err(CoffError::Malformed { what: "too many sections for standard COFF", at: 2 });
        }
        let time_date_stamp = u32_at(bytes, 4)?;
        let sym_ptr = u32_at(bytes, 8)?;
        let sym_count = u32_at(bytes, 12)?;
        let opt_hdr_size = u16_at(bytes, 16)?;
        let characteristics = u16_at(bytes, 18)?;
        // IMAGE_FILE_EXECUTABLE_IMAGE marks a linked image. Its section
        // addresses and raw data follow PE rules, not object-file rules.
        if characteristics & 0x0002 != 0 {
            return Err(CoffError::Malformed { what: "executable image passed to COFF object reader", at: 18 });
        }

        let section_table_offset = COFF_HEADER_LEN
            .checked_add(usize::from(opt_hdr_size))
            .ok_or(CoffError::Truncated { at: 16 })?;
        let section_table_bytes = usize::from(raw_sec_count)
            .checked_mul(COFF_SECTION_HEADER_LEN)
            .ok_or(CoffError::Truncated { at: 2 })?;
        let headers_end = checked_end(bytes, section_table_offset, section_table_bytes, 2)?;

        // Verify symbol table & string table bounds.
        let sym_table_offset = u32_to_usize(sym_ptr).ok_or(CoffError::Truncated { at: 8 })?;
        let sym_count_usize = u32_to_usize(sym_count).ok_or(CoffError::Truncated { at: 12 })?;
        if sym_count > 0 && sym_ptr == 0 {
            return Err(CoffError::Malformed { what: "number_of_symbols > 0 with pointer_to_symbol_table == 0", at: 8 });
        }
        let (strtab_offset, strtab_len) = if sym_ptr == 0 {
            (bytes.len(), 0)
        } else {
            if sym_table_offset < headers_end {
                return Err(CoffError::Malformed { what: "symbol table overlaps headers", at: 8 });
            }
            let sym_table_bytes = sym_count_usize
                .checked_mul(COFF_SYMBOL_LEN)
                .ok_or(CoffError::Truncated { at: 12 })?;
            checked_range(bytes, sym_table_offset, sym_table_bytes, 8)?;
            let st_off = sym_table_offset
                .checked_add(sym_table_bytes)
                .ok_or(CoffError::Truncated { at: 12 })?;
            if st_off == bytes.len() {
                (st_off, 0)
            } else {
                let st_len_u32 = u32_at(bytes, st_off)?;
                if st_len_u32 < 4 {
                    return Err(CoffError::Malformed { what: "coff string table length < 4", at: at32(st_off) });
                }
                let st_len = u32_to_usize(st_len_u32).ok_or(CoffError::Truncated { at: at32(st_off) })?;
                (st_off, st_len)
            }
        };

        let strtab = checked_range(bytes, strtab_offset, strtab_len, at32(strtab_offset))?;
        let symbols_end = strtab_offset.strict_add(strtab_len);
        let overlaps_symbols = |start: usize, end: usize| {
            sym_ptr != 0 && sym_table_offset < symbols_end && start < symbols_end && sym_table_offset < end
        };
        // Even an unreferenced last string must be complete. A final NUL
        // proves termination for every in-range offset without scanning.
        if strtab.len() > 4 && strtab.last() != Some(&0) {
            return Err(CoffError::Malformed { what: "unterminated COFF string table", at: at32(strtab_offset) });
        }
        let terminated = strtab.len();

        // The complete tables are range checked before computing field offsets.
        // Walk symbol table once: validate names, section numbers, aux counts, and mark primary indices.
        // Small objects use the same storage as a direct primary-slot bitmap.
        let bitmap = sym_count_usize <= PRIMARY_BLOCKS * 8;
        // Round up without adding to the symbol count. Empty tables also use the minimum stride.
        let block_shift = sym_count_usize.div_ceil(PRIMARY_BLOCKS).max(256)
            .checked_next_power_of_two().ok_or(CoffError::Truncated { at: 12 })?.trailing_zeros();
        let mut primary_offsets = [0u8; PRIMARY_BLOCKS];
        let mut has_aux = false;
        let mut sym_i: usize = 0;
        while sym_i < sym_count_usize {
            let at = sym_table_offset.strict_add(sym_i.strict_mul(COFF_SYMBOL_LEN));
            // Validate symbol name (short or string-table offset).
            if u32_at(bytes, at)? == 0 {
                let off = u32_at(bytes, at.strict_add(4))?;
                verify_strtab_offset(terminated, off, at32(at))?;
            }
            let sec_num = i16::from_le_bytes(u16_at(bytes, at.strict_add(12))?.to_le_bytes());
            decode_section_number(sec_num, raw_sec_count, at32(at.strict_add(12)))?;
            let aux_count = usize::from(*bytes.get(at.strict_add(17)).ok_or(CoffError::Truncated { at: at32(at) })?);
            let next_i = sym_i
                .checked_add(1)
                .and_then(|v| v.checked_add(aux_count))
                .ok_or(CoffError::Malformed { what: "symbol aux count overflow", at: at32(at.strict_add(17)) })?;
            if next_i > sym_count_usize {
                return Err(CoffError::Malformed { what: "symbol auxiliary records run past symbol table", at: at32(at.strict_add(17)) });
            }
            if bitmap {
                *primary_offsets.get_mut(sym_i >> 3).ok_or(CoffError::Truncated { at: at32(at) })? |= 1u8 << (sym_i & 7);
            } else if aux_count != 0 {
                has_aux = true;
                let next_block = sym_i.strict_shr(block_shift).strict_add(1);
                let boundary = next_block.strict_shl(block_shift);
                if boundary < next_i {
                    let slot = primary_offsets.get_mut(next_block).ok_or(CoffError::Truncated { at: at32(at) })?;
                    let Ok(run) = u8::try_from(next_i.strict_sub(boundary)) else {
                        return Err(CoffError::Malformed { what: "auxiliary run overflow", at: at32(at.strict_add(17)) });
                    };
                    *slot = run;
                }
            }
            sym_i = next_i;
        }

        // Walk every section header and verify names, raw data bounds, alignment, and relocations.
        let mut remaining_relocs = bytes.len().strict_sub(headers_end) / COFF_RELOC_LEN;
        // Keep two proven starts for repeated, alternating and ascending targets.
        // Slot zero is primary whenever the table is nonempty.
        let mut last_primary = 0usize;
        let mut previous_primary = 0usize;
        for sec_idx in 0..usize::from(raw_sec_count) {
            let sh_at = section_table_offset.strict_add(sec_idx.strict_mul(COFF_SECTION_HEADER_LEN));
            let name_field = checked_range(bytes, sh_at, 8, at32(sh_at))?;
            verify_section_name(name_field, terminated, at32(sh_at))?;

            let size_of_raw = u32_at(bytes, sh_at.strict_add(16))?;
            let ptr_to_raw = u32_at(bytes, sh_at.strict_add(20))?;
            let ptr_to_relocs = u32_at(bytes, sh_at.strict_add(24))?;
            let num_relocs_u16 = u16_at(bytes, sh_at.strict_add(32))?;
            let scn_chars = u32_at(bytes, sh_at.strict_add(36))?;

            // Legacy line-number records occupy six bytes each. We don't
            // expose their contents, but the advertised table must exist.
            let lines = usize::from(u16_at(bytes, sh_at.strict_add(34))?);
            let line_range = if lines != 0 {
                let field = at32(sh_at.strict_add(28));
                let offset = u32_to_usize(u32_at(bytes, sh_at.strict_add(28))?)
                    .ok_or(CoffError::Truncated { at: field })?;
                if offset < headers_end {
                    return Err(CoffError::Malformed { what: "missing line-number table or overlaps headers", at: field });
                }
                let len = lines.checked_mul(6).ok_or(CoffError::Truncated { at: at32(sh_at.strict_add(34)) })?;
                let lines_end = checked_end(bytes, offset, len, field)?;
                if overlaps_symbols(offset, lines_end) {
                    return Err(CoffError::Malformed { what: "line numbers overlap symbol or string table", at: field });
                }
                Some(offset..lines_end)
            } else {
                None
            };

            // Alignment field (bits 20..23): 0 = default, 1..=14 = 2^(n-1), 15 = invalid.
            let align_nibble = (scn_chars & IMAGE_SCN_ALIGN_MASK) >> 20;
            if align_nibble > 14 {
                return Err(CoffError::Malformed { what: "invalid COFF section alignment nibble (15)", at: at32(sh_at.strict_add(36)) });
            }

            let is_bss = (scn_chars & IMAGE_SCN_CNT_UNINITIALIZED_DATA) != 0;
            if !is_bss && size_of_raw != 0 && ptr_to_raw == 0 {
                return Err(CoffError::Malformed { what: "missing raw section data", at: at32(sh_at.strict_add(20)) });
            }
            let raw_range = if !is_bss && ptr_to_raw != 0 {
                let raw_off = u32_to_usize(ptr_to_raw).ok_or(CoffError::Truncated { at: at32(sh_at.strict_add(20)) })?;
                let raw_len = u32_to_usize(size_of_raw).ok_or(CoffError::Truncated { at: at32(sh_at.strict_add(16)) })?;
                if raw_len != 0 && raw_off < headers_end {
                    return Err(CoffError::Malformed { what: "section data overlaps headers", at: at32(sh_at.strict_add(20)) });
                }
                let raw_end = checked_end(bytes, raw_off, raw_len, at32(sh_at.strict_add(20)))?;
                if raw_len != 0 && overlaps_symbols(raw_off, raw_end) {
                    return Err(CoffError::Malformed { what: "section data overlaps symbol or string table", at: at32(sh_at.strict_add(20)) });
                }
                if let Some(lines) = &line_range {
                    if raw_len != 0 && raw_off < lines.end && lines.start < raw_end {
                        return Err(CoffError::Malformed { what: "line numbers overlap section data", at: at32(sh_at.strict_add(28)) });
                    }
                }
                (raw_len != 0).then_some(raw_off..raw_end)
            } else {
                None
            };

            // Extended relocation count (`IMAGE_SCN_LNK_NRELOC_OVFL`) handling.
            let has_ovfl = (scn_chars & IMAGE_SCN_LNK_NRELOC_OVFL) != 0;
            let base_off = u32_to_usize(ptr_to_relocs).ok_or(CoffError::Truncated { at: at32(sh_at.strict_add(24)) })?;
            if num_relocs_u16 != 0 && base_off < headers_end {
                return Err(CoffError::Malformed { what: "missing relocation table or overlaps headers", at: at32(sh_at.strict_add(24)) });
            }
            let (reloc_off, reloc_count_usize, table_entries) = if has_ovfl {
                if num_relocs_u16 != 0xFFFF {
                    return Err(CoffError::Malformed {
                        what: "IMAGE_SCN_LNK_NRELOC_OVFL set without NumberOfRelocations == 0xFFFF",
                        at: at32(sh_at.strict_add(32)),
                    });
                }
                checked_range(bytes, base_off, COFF_RELOC_LEN, at32(sh_at.strict_add(24)))?;
                let total_entries = u32_at(bytes, base_off)?;
                // The first entry counts itself in addition to at least 0xffff real entries.
                if total_entries <= u32::from(u16::MAX) {
                    return Err(CoffError::Malformed {
                        what: "extended relocation count below overflow threshold",
                        at: at32(base_off),
                    });
                }
                if u32_at(bytes, base_off.strict_add(4))? != 0 || u16_at(bytes, base_off.strict_add(8))? != 0 {
                    return Err(CoffError::Malformed {
                        what: "nonzero symbol index or type in relocation count sentinel",
                        at: at32(base_off),
                    });
                }
                let total_usize = u32_to_usize(total_entries).ok_or(CoffError::Truncated { at: at32(base_off) })?;
                (base_off.strict_add(COFF_RELOC_LEN), total_usize.strict_sub(1), total_usize)
            } else {
                let count = usize::from(num_relocs_u16);
                (base_off, count, count)
            };

            if table_entries != 0 {
                // Include the overflow sentinel in both overlap and work bounds.
                let field = if has_ovfl { at32(base_off) } else { at32(sh_at.strict_add(24)) };
                let len = table_entries.checked_mul(COFF_RELOC_LEN).ok_or(CoffError::Truncated { at: field })?;
                let end = checked_end(bytes, base_off, len, field)?;
                if overlaps_symbols(base_off, end) {
                    return Err(CoffError::Malformed { what: "relocations overlap symbol or string table", at: at32(sh_at.strict_add(24)) });
                }
                if let Some(lines) = line_range {
                    if base_off < lines.end && lines.start < end {
                        return Err(CoffError::Malformed { what: "line numbers overlap relocations", at: at32(sh_at.strict_add(28)) });
                    }
                }
                if let Some(raw) = raw_range {
                    if base_off < raw.end && raw.start < end {
                        return Err(CoffError::Malformed { what: "relocations overlap section data", at: at32(sh_at.strict_add(24)) });
                    }
                }
            }
            // Aliasing the same table across many section headers must not
            // multiply verification work beyond the total number of records.
            remaining_relocs = remaining_relocs.checked_sub(table_entries)
                .ok_or(CoffError::Malformed { what: "overlapping relocation tables", at: at32(sh_at.strict_add(24)) })?;
            let section_content_len = if is_bss || ptr_to_raw == 0 { 0 } else { size_of_raw };
            for r_i in 0..reloc_count_usize {
                let r_at = reloc_off.strict_add(r_i.strict_mul(COFF_RELOC_LEN));
                let r_vaddr = u32_at(bytes, r_at)?;
                let r_sym = u32_at(bytes, r_at.strict_add(4))?;
                let r_type = u16_at(bytes, r_at.strict_add(8))?;
                let kind = CoffRelocKind::from_raw(machine, r_type, at32(r_at.strict_add(8)))?;

                // ABSOLUTE is padding. Neither the site nor the symbol index is used.
                if kind == CoffRelocKind::Absolute {
                    continue;
                }
                if r_sym >= sym_count {
                    return Err(CoffError::Malformed {
                        what: "relocation symbol index out of bounds",
                        at: at32(r_at.strict_add(4)),
                    });
                }
                let r_sym_usize = u32_to_usize(r_sym).ok_or(CoffError::Truncated { at: at32(r_at.strict_add(4)) })?;
                let primary = if bitmap {
                    let mask = primary_offsets.get(r_sym_usize >> 3).ok_or(CoffError::Truncated { at: at32(r_at) })?;
                    *mask & (1u8 << (r_sym_usize & 7)) != 0
                } else if !has_aux {
                    true
                } else {
                    let block = r_sym_usize.strict_shr(block_shift);
                    let skip = primary_offsets.get(block).ok_or(CoffError::Truncated { at: at32(r_at) })?;
                    let first = block.strict_shl(block_shift).strict_add(usize::from(*skip));
                    let mut start = first;
                    if last_primary <= r_sym_usize {
                        start = start.max(last_primary);
                    }
                    if previous_primary <= r_sym_usize {
                        start = start.max(previous_primary);
                    }
                    let valid = is_primary_symbol_scan(bytes, sym_table_offset, start, r_sym_usize);
                    if valid && last_primary != r_sym_usize {
                        previous_primary = last_primary;
                        last_primary = r_sym_usize;
                    }
                    valid
                };
                if !primary {
                    return Err(CoffError::Malformed {
                        what: "relocation targets an auxiliary symbol slot",
                        at: at32(r_at.strict_add(4)),
                    });
                }

                let width = kind.patch_width();
                let end = r_vaddr.checked_add(width).ok_or(CoffError::RelocOutOfRange { at: at32(r_at) })?;
                if end > section_content_len {
                    return Err(CoffError::RelocOutOfRange { at: at32(r_at) });
                }
            }
        }

        Ok(Self {
            bytes,
            machine,
            time_date_stamp,
            characteristics,
            section_table_offset,
            section_count: raw_sec_count,
            sym_table_offset,
            sym_count,
            strtab,
        })
    }

    pub const fn machine(&self) -> CoffMachine {
        self.machine
    }

    pub const fn time_date_stamp(&self) -> u32 {
        self.time_date_stamp
    }

    pub const fn characteristics(&self) -> u16 {
        self.characteristics
    }

    pub const fn section_count(&self) -> u16 {
        self.section_count
    }

    pub const fn symbol_count(&self) -> u32 {
        self.sym_count
    }

    pub const fn raw_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    /// Reads section header `index` (0-based). Returns `None` if `index >= section_count()`.
    pub fn section(&self, index: u16) -> Option<CoffSection<'a>> {
        self.decode_section_at(index, &mut None)
    }

    fn decode_section_at(&self, index: u16, names: &mut NameRange) -> Option<CoffSection<'a>> {
        if index >= self.section_count {
            return None;
        }
        let headers = self.bytes.get(self.section_table_offset..)?;
        let (records, _) = headers.as_chunks::<COFF_SECTION_HEADER_LEN>();
        let record = records.get(usize::from(index))?;
        let name_field = record.get(..8)?;
        let name = resolve_section_name_verified(name_field, self.strtab, names)?;
        let virtual_size = u32::from_le_bytes(read_bytes(record, 8)?);
        let virtual_address = u32::from_le_bytes(read_bytes(record, 12)?);
        let size_of_raw_data = u32::from_le_bytes(read_bytes(record, 16)?);
        let ptr_to_raw = u32::from_le_bytes(read_bytes(record, 20)?);
        let ptr_to_relocs = u32::from_le_bytes(read_bytes(record, 24)?);
        let num_relocs_u16 = u16::from_le_bytes(read_bytes(record, 32)?);
        let characteristics = u32::from_le_bytes(read_bytes(record, 36)?);

        let align_nibble = (characteristics & IMAGE_SCN_ALIGN_MASK) >> 20;
        // Legacy IMAGE_SCN_TYPE_NO_PAD requests byte alignment. Otherwise
        // an omitted alignment field defaults to 16 bytes in COFF objects.
        let align_log2 = if characteristics & 0x0000_0008 != 0 {
            0
        } else if align_nibble == 0 {
            4
        } else {
            let Ok(log2) = u8::try_from(align_nibble.strict_sub(1)) else {
                return None;
            };
            log2
        };

        let is_bss = (characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA) != 0;
        let raw_data = if is_bss || ptr_to_raw == 0 {
            &[]
        } else {
            let off = u32_to_usize(ptr_to_raw)?;
            let len = u32_to_usize(size_of_raw_data)?;
            self.bytes.get(off..off.checked_add(len)?)?
        };

        let (reloc_offset, reloc_count) = if (characteristics & IMAGE_SCN_LNK_NRELOC_OVFL) != 0 {
            let base = u32_to_usize(ptr_to_relocs)?;
            let total = u32::from_le_bytes(read_bytes(self.bytes, base)?);
            (base.checked_add(COFF_RELOC_LEN)?, total.checked_sub(1)?)
        } else if num_relocs_u16 > 0 {
            (u32_to_usize(ptr_to_relocs)?, u32::from(num_relocs_u16))
        } else {
            (0, 0)
        };

        Some(CoffSection {
            index,
            name,
            virtual_size,
            virtual_address,
            size_of_raw_data,
            raw_data,
            characteristics,
            align_log2,
            reloc_count,
            reloc_offset,
        })
    }

    /// Iterates all sections in header order.
    pub const fn sections(&self) -> CoffSectionIter<'a> {
        CoffSectionIter { coff: *self, next: 0, names: None }
    }

    /// Iterates relocations of section `index` (0-based), transparently handling
    /// `IMAGE_SCN_LNK_NRELOC_OVFL`.
    pub fn section_relocs(&self, index: u16) -> Option<CoffRelocIter<'a>> {
        let sec = self.section(index)?;
        Some(CoffRelocIter {
            bytes: self.bytes,
            machine: self.machine,
            offset: sec.reloc_offset,
            remaining: sec.reloc_count,
        })
    }

    /// Looks up a primary symbol by its 0-based COFF symbol table index.
    /// Returns `None` if `index` is out of bounds or points to an auxiliary record slot.
    pub fn symbol(&self, index: u32) -> Option<CoffSymbol<'a>> {
        if index >= self.sym_count {
            return None;
        }
        let target = u32_to_usize(index)?;
        if !is_primary_symbol_scan(self.bytes, self.sym_table_offset, 0, target) {
            return None;
        }
        self.decode_symbol_at(index, &mut None)
    }

    /// Iterates all primary symbols (skipping auxiliary record slots).
    pub const fn symbols(&self) -> CoffSymbolIter<'a> {
        CoffSymbolIter { coff: *self, next: 0, names: None }
    }

    /// Iterates the auxiliary records attached to `sym`.
    pub fn aux_records(&self, sym: &CoffSymbol<'a>) -> CoffAuxIter<'a> {
        CoffAuxIter {
            storage_class: sym.storage_class,
            section: sym.section,
            bytes: sym.aux_bytes,
            next: 0,
            count: sym.aux_count,
        }
    }

    fn decode_symbol_at(&self, index: u32, names: &mut NameRange) -> Option<CoffSymbol<'a>> {
        let idx = u32_to_usize(index)?;
        let symbols = self.bytes.get(self.sym_table_offset..)?;
        let tail = symbols.get(idx.checked_mul(COFF_SYMBOL_LEN)?..)?;
        let (record, after) = tail.split_first_chunk::<COFF_SYMBOL_LEN>()?;
        let name = if u32::from_le_bytes(read_bytes(record, 0)?) == 0 {
            let off = u32::from_le_bytes(read_bytes(record, 4)?);
            read_strtab_cstr_verified(self.strtab, off, names)?
        } else {
            trim_nul(record.get(..8)?)
        };
        let value = u32::from_le_bytes(read_bytes(record, 8)?);
        let sec_num = i16::from_le_bytes(read_bytes(record, 12)?);
        let section = match sec_num {
            IMAGE_SYM_UNDEFINED => CoffSectionNumber::Undefined,
            IMAGE_SYM_ABSOLUTE => CoffSectionNumber::Absolute,
            IMAGE_SYM_DEBUG => CoffSectionNumber::Debug,
            n => CoffSectionNumber::Section(u16::from_le_bytes(n.to_le_bytes())),
        };
        let sym_type = u16::from_le_bytes(read_bytes(record, 14)?);
        let storage_class = *record.get(16)?;
        let aux_count = *record.get(17)?;
        let aux_len = usize::from(aux_count).strict_mul(COFF_SYMBOL_LEN);
        let aux_bytes = after.get(..aux_len)?;

        Some(CoffSymbol {
            index,
            name,
            value,
            section,
            sym_type,
            storage_class,
            aux_count,
            aux_bytes,
        })
    }
}

/// Zero-allocation iterator over sections in a [`VerifiedCoff`].
#[derive(Clone, Copy)]
pub struct CoffSectionIter<'a> {
    coff: VerifiedCoff<'a>,
    next: u16,
    names: NameRange,
}

impl<'a> Iterator for CoffSectionIter<'a> {
    type Item = CoffSection<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        let sec = self.coff.decode_section_at(self.next, &mut self.names)?;
        self.next = self.next.strict_add(1);
        Some(sec)
    }
}

/// Zero-allocation iterator over relocations of one section in a [`VerifiedCoff`].
#[derive(Clone, Copy)]
pub struct CoffRelocIter<'a> {
    bytes: &'a [u8],
    machine: CoffMachine,
    offset: usize,
    remaining: u32,
}

impl<'a> Iterator for CoffRelocIter<'a> {
    type Item = CoffReloc;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        let at = self.offset;
        let virtual_address = u32::from_le_bytes(read_bytes(self.bytes, at)?);
        let symbol_index = u32::from_le_bytes(read_bytes(self.bytes, at.strict_add(4))?);
        let raw_type = u16::from_le_bytes(read_bytes(self.bytes, at.strict_add(8))?);
        let kind = match CoffRelocKind::from_raw(self.machine, raw_type, 0) {
            Ok(k) => k,
            Err(CoffError::UnsupportedReloc { .. })
            | Err(CoffError::Truncated { .. })
            | Err(CoffError::UnsupportedMachine { .. })
            | Err(CoffError::Malformed { .. })
            | Err(CoffError::RelocOutOfRange { .. })
            | Err(CoffError::RelocMisaligned { .. })
            | Err(CoffError::RelocOverflow { .. })
            | Err(CoffError::InvalidArchive { .. }) => return None,
        };
        self.offset = self.offset.strict_add(COFF_RELOC_LEN);
        self.remaining = self.remaining.strict_sub(1);
        Some(CoffReloc {
            virtual_address,
            symbol_index,
            kind,
        })
    }
}

/// Zero-allocation iterator over primary symbols in a [`VerifiedCoff`].
#[derive(Clone, Copy)]
pub struct CoffSymbolIter<'a> {
    coff: VerifiedCoff<'a>,
    next: u32,
    names: NameRange,
}

impl<'a> Iterator for CoffSymbolIter<'a> {
    type Item = CoffSymbol<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.next >= self.coff.sym_count {
            return None;
        }
        let sym = self.coff.decode_symbol_at(self.next, &mut self.names)?;
        self.next = self.next.strict_add(u32::from(sym.aux_count).strict_add(1));
        Some(sym)
    }
}

/// Zero-allocation iterator over auxiliary records of a [`CoffSymbol`].
#[derive(Clone, Copy)]
pub struct CoffAuxIter<'a> {
    storage_class: u8,
    section: CoffSectionNumber,
    bytes: &'a [u8],
    next: u8,
    count: u8,
}

impl<'a> Iterator for CoffAuxIter<'a> {
    type Item = CoffAuxRecord<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.next >= self.count {
            return None;
        }
        // CoffSymbol fields are public, so callers can supply inconsistent counts.
        let (records, _) = self.bytes.as_chunks::<COFF_SYMBOL_LEN>();
        let rec = records.get(usize::from(self.next))?;
        self.next = self.next.strict_add(1);
        let decoded = if self.storage_class == IMAGE_SYM_CLASS_STATIC
            && matches!(self.section, CoffSectionNumber::Section(_))
        {
            CoffAuxRecord::SectionDef(CoffAuxSectionDef {
                length: u32::from_le_bytes(read_bytes(rec, 0)?),
                number_of_relocations: u16::from_le_bytes(read_bytes(rec, 4)?),
                number_of_linenumbers: u16::from_le_bytes(read_bytes(rec, 6)?),
                checksum: u32::from_le_bytes(read_bytes(rec, 8)?),
                number: u16::from_le_bytes(read_bytes(rec, 12)?),
                selection: *rec.get(14)?,
            })
        } else if self.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL {
            CoffAuxRecord::WeakExternal(CoffAuxWeakExternal {
                tag_index: u32::from_le_bytes(read_bytes(rec, 0)?),
                characteristics: u32::from_le_bytes(read_bytes(rec, 4)?),
            })
        } else if self.storage_class == IMAGE_SYM_CLASS_FILE {
            CoffAuxRecord::File(trim_nul(rec))
        } else {
            CoffAuxRecord::Raw(rec)
        };
        Some(decoded)
    }
}

// ---- Windows Import-Library Short Import Headers (`IMPORT_OBJECT_HDR`) ----

/// Import payload type (`IMPORT_TYPE`, bits `0..2` of `TypeInfo`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ImportType {
    /// Executable code (`IMPORT_CODE = 0`).
    Code,
    /// Data symbol (`IMPORT_DATA = 1`).
    Data,
    /// Constant (`IMPORT_CONST = 2`).
    Const,
}

/// How the symbol name maps to the DLL's export name (`IMPORT_NAME_TYPE`, bits `2..5` of `TypeInfo`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ImportNameType {
    /// Import by ordinal only (`IMPORT_ORDINAL = 0`).
    Ordinal,
    /// Export name equals symbol name verbatim (`IMPORT_NAME = 1`).
    Name,
    /// Strip leading `?`, `@`, or `_` (`IMPORT_NAME_NOPREFIX = 2`).
    NameNoPrefix,
    /// Strip leading `?`/`@`/`_` and trailing `@digits` (`IMPORT_NAME_UNDECORATE = 3`).
    NameUndecorate,
    /// Explicit alias string provided as third NUL-terminated string (`IMPORT_NAME_EXPORTAS = 4`).
    NameExportAs,
}

/// Rule-74 verify-once proof wrapper for a Windows `.lib` short import header (`IMPORT_OBJECT_HDR`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedShortImport<'a> {
    machine: CoffMachine,
    time_date_stamp: u32,
    ordinal_or_hint: u16,
    import_type: ImportType,
    name_type: ImportNameType,
    symbol_name: &'a [u8],
    dll_name: &'a [u8],
    export_name: Option<&'a [u8]>,
}

/// Returns `true` if `bytes` starts with the short import header signature (`Sig1 == 0x0000`, `Sig2 == 0xFFFF`).
pub fn is_short_import(bytes: &[u8]) -> bool {
    bytes.starts_with(&[0, 0, 0xff, 0xff])
}

impl<'a> VerifiedShortImport<'a> {
    /// Verifies `bytes` as a Windows `IMPORT_OBJECT_HDR` short import member.
    pub fn verify(bytes: &'a [u8]) -> Result<Self, CoffError> {
        if u32::try_from(bytes.len()).is_err() {
            return Err(CoffError::Malformed { what: "short import exceeds 4 GiB", at: 0 });
        }
        if bytes.len() < IMPORT_OBJECT_HDR_LEN {
            return Err(CoffError::Truncated { at: 0 });
        }
        let sig1 = u16_at(bytes, 0)?;
        let sig2 = u16_at(bytes, 2)?;
        if sig1 != IMPORT_OBJECT_SIG1 || sig2 != IMPORT_OBJECT_SIG2 {
            return Err(CoffError::Malformed { what: "short import magic is not (0x0000, 0xFFFF)", at: 0 });
        }
        let version = u16_at(bytes, 4)?;
        if version != IMPORT_OBJECT_VERSION {
            return Err(CoffError::Malformed { what: "unsupported short import header version", at: 4 });
        }
        let machine = CoffMachine::from_raw(u16_at(bytes, 6)?)?;
        let time_date_stamp = u32_at(bytes, 8)?;
        let size_of_data = u32_at(bytes, 12)?;
        let ordinal_or_hint = u16_at(bytes, 16)?;
        let type_info = u16_at(bytes, 18)?;

        if (type_info & !0x001F) != 0 {
            return Err(CoffError::Malformed { what: "non-zero reserved bits in short import TypeInfo", at: 18 });
        }
        let import_type = match type_info & 0x3 {
            0 => ImportType::Code,
            1 => ImportType::Data,
            2 => ImportType::Const,
            _ => return Err(CoffError::Malformed { what: "invalid short import ImportType (3)", at: 18 }),
        };
        let name_type = match (type_info >> 2) & 0x7 {
            0 => ImportNameType::Ordinal,
            1 => ImportNameType::Name,
            2 => ImportNameType::NameNoPrefix,
            3 => ImportNameType::NameUndecorate,
            4 => ImportNameType::NameExportAs,
            _ => return Err(CoffError::Malformed { what: "invalid short import ImportNameType", at: 18 }),
        };

        let payload_len = u32_to_usize(size_of_data).ok_or(CoffError::Truncated { at: 12 })?;
        let payload = checked_range(bytes, IMPORT_OBJECT_HDR_LEN, payload_len, 12)?;
        if bytes.len().strict_sub(IMPORT_OBJECT_HDR_LEN) != payload.len() {
            return Err(CoffError::Malformed { what: "bytes after short import payload", at: 12 });
        }

        let (symbol_name, rest) = split_cstr(payload, at32(IMPORT_OBJECT_HDR_LEN))?;
        if symbol_name.is_empty() {
            return Err(CoffError::Malformed { what: "empty symbol name in short import", at: at32(IMPORT_OBJECT_HDR_LEN) });
        }
        let dll_at = bytes.len().strict_sub(rest.len());
        let (dll_name, tail) = split_cstr(rest, at32(dll_at))?;
        if dll_name.is_empty() {
            return Err(CoffError::Malformed { what: "empty DLL name in short import", at: at32(dll_at) });
        }

        let (export_name, trailing) = if name_type == ImportNameType::NameExportAs {
            let exp_at = bytes.len().strict_sub(tail.len());
            let (exp, after) = split_cstr(tail, at32(exp_at))?;
            if exp.is_empty() {
                return Err(CoffError::Malformed { what: "empty export alias in NameExportAs short import", at: at32(exp_at) });
            }
            (Some(exp), after)
        } else {
            (None, tail)
        };
        if !trailing.is_empty() {
            return Err(CoffError::Malformed {
                what: "unexpected data after short import names",
                at: at32(bytes.len().strict_sub(trailing.len())),
            });
        }

        let import = Self {
            machine,
            time_date_stamp,
            ordinal_or_hint,
            import_type,
            name_type,
            symbol_name,
            dll_name,
            export_name,
        };
        if let Some(name) = import.resolved_export_name() {
            if name.is_empty() {
                return Err(CoffError::Malformed { what: "empty resolved export name", at: at32(IMPORT_OBJECT_HDR_LEN) });
            }
        }
        Ok(import)
    }

    pub const fn machine(&self) -> CoffMachine {
        self.machine
    }

    pub const fn time_date_stamp(&self) -> u32 {
        self.time_date_stamp
    }

    pub const fn ordinal_or_hint(&self) -> u16 {
        self.ordinal_or_hint
    }

    pub const fn import_type(&self) -> ImportType {
        self.import_type
    }

    pub const fn name_type(&self) -> ImportNameType {
        self.name_type
    }

    pub const fn symbol_name(&self) -> &'a [u8] {
        self.symbol_name
    }

    pub const fn dll_name(&self) -> &'a [u8] {
        self.dll_name
    }

    /// Resolved export name in the target DLL, or `None` when importing strictly by ordinal.
    pub fn resolved_export_name(&self) -> Option<&'a [u8]> {
        match self.name_type {
            ImportNameType::Ordinal => None,
            ImportNameType::Name => Some(self.symbol_name),
            ImportNameType::NameNoPrefix => Some(strip_leading_prefix(self.symbol_name)),
            ImportNameType::NameUndecorate => {
                let s = strip_leading_prefix(self.symbol_name);
                match s.iter().position(|&b| b == b'@') {
                    Some(pos) => s.get(..pos),
                    None => Some(s),
                }
            }
            ImportNameType::NameExportAs => self.export_name,
        }
    }
}

/// One classified and verified member of a Windows `.lib` archive.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CoffArchiveMember<'a> {
    Object(VerifiedCoff<'a>),
    ShortImport(VerifiedShortImport<'a>),
}

/// Verifies a single archive member payload as either a short import header or a COFF object.
pub fn verify_archive_member<'a>(bytes: &'a [u8]) -> Result<CoffArchiveMember<'a>, CoffError> {
    if is_short_import(bytes) {
        Ok(CoffArchiveMember::ShortImport(VerifiedShortImport::verify(bytes)?))
    } else {
        Ok(CoffArchiveMember::Object(VerifiedCoff::verify(bytes)?))
    }
}

// ---- Zero-Allocation Windows `.lib` Archive Reader ----

/// Global header shared by Unix `ar` archives and Windows import libraries.
pub const AR_GLOBAL_HEADER: &[u8; 8] = b"!<arch>\n";
const AR_HEADER_LEN: usize = 60;
const AR_FMAG: &[u8; 2] = b"`\n";

/// Rule-74 verify-once proof wrapper for a Windows `.lib` archive (`!<arch>\n`).
///
/// Handles MSVC's dual `/` linker members, NUL-terminated or `/\n`-terminated `//` long-name
/// tables, and verifies every object or short-import member once up front.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedCoffLib<'a> {
    bytes: &'a [u8],
    long_names: Option<&'a [u8]>,
    member_count: u32,
}

/// One entry yielded by [`VerifiedCoffLib::members`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CoffLibEntry<'a> {
    pub name: &'a [u8],
    pub offset: u32,
    pub member: CoffArchiveMember<'a>,
}

impl<'a> VerifiedCoffLib<'a> {
    /// Verifies a `.lib` archive and all of its non-index members once.
    pub fn verify(bytes: &'a [u8]) -> Result<Self, CoffError> {
        if u32::try_from(bytes.len()).is_err() {
            return Err(CoffError::InvalidArchive { what: "archive exceeds 4 GiB", at: 0 });
        }
        if !bytes.starts_with(AR_GLOBAL_HEADER) {
            return Err(CoffError::InvalidArchive { what: "missing !<arch>\\n header", at: 0 });
        }

        let mut at = AR_GLOBAL_HEADER.len();
        let mut long_names: Option<&'a [u8]> = None;
        let mut member_count: u32 = 0;

        while at < bytes.len() {
            let (raw_name, data, next_at) = read_ar_header(bytes, at)?;
            if raw_name == b"/" || raw_name == b"/SYM64/" || raw_name == b"/<ECSYMBOLS>/" {
                at = next_at;
                continue;
            }
            if raw_name == b"//" {
                if long_names.is_some() {
                    return Err(CoffError::InvalidArchive { what: "duplicate // long-name table", at: at32(at) });
                }
                verify_long_names(data, at.strict_add(AR_HEADER_LEN))?;
                long_names = Some(data);
                at = next_at;
                continue;
            }
            verify_lib_member_name(raw_name, long_names, at32(at))?;
            let _member = verify_archive_member(data)?;
            member_count = member_count
                .checked_add(1)
                .ok_or(CoffError::InvalidArchive { what: "member count overflow", at: at32(at) })?;
            at = next_at;
        }

        Ok(Self {
            bytes,
            long_names,
            member_count,
        })
    }

    pub const fn member_count(&self) -> u32 {
        self.member_count
    }

    /// Iterates verified members in archive order.
    pub const fn members(&self) -> CoffLibIter<'a> {
        CoffLibIter {
            bytes: self.bytes,
            long_names: self.long_names,
            at: AR_GLOBAL_HEADER.len(),
            last_long: None,
        }
    }
}

/// Zero-allocation iterator over members of a [`VerifiedCoffLib`].
#[derive(Clone, Copy)]
pub struct CoffLibIter<'a> {
    bytes: &'a [u8],
    long_names: Option<&'a [u8]>,
    at: usize,
    last_long: Option<(&'a [u8], &'a [u8])>,
}

impl<'a> Iterator for CoffLibIter<'a> {
    type Item = CoffLibEntry<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        while self.at < self.bytes.len() {
            let cur = self.at;
            let Ok((raw_name, data, next_at)) = read_ar_header(self.bytes, cur) else {
                return None;
            };
            self.at = next_at;
            if raw_name == b"/" || raw_name == b"/SYM64/" || raw_name == b"/<ECSYMBOLS>/" || raw_name == b"//" {
                continue;
            }
            let name = match self.last_long {
                Some((raw, name)) if raw == raw_name => name,
                Some(_) | None => {
                    let name = resolve_lib_member_name_verified(raw_name, self.long_names)?;
                    if raw_name.starts_with(b"/") {
                        self.last_long = Some((raw_name, name));
                    }
                    name
                }
            };
            let member = decode_verified_archive_member(data)?;
            return Some(CoffLibEntry {
                name,
                offset: at32(cur),
                member,
            });
        }
        None
    }
}

// ---- COFF Relocator (AMD64 & ARM64) ----

/// Resolved target address information for [`apply_relocation`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RelocTarget {
    /// Target virtual address (including `image_base`).
    pub va: u64,
    /// Image base virtual address (used for `ADDR32NB` RVA computation).
    pub image_base: u64,
    /// 1-based output PE section index (used for `SECTION`).
    pub section_index: u16,
    /// Byte offset within target's output PE section (used for `SECREL`).
    pub section_offset: u32,
}

/// Applies one COFF relocation in-place to `section_bytes`.
///
/// COFF uses REL semantics: any non-zero in-place addend stored in `section_bytes` at
/// `reloc.virtual_address` is read and folded into the relocation result.
pub fn apply_relocation(
    section_bytes: &mut [u8],
    reloc: CoffReloc,
    place_va: u64,
    target: RelocTarget,
) -> Result<(), CoffError> {
    if reloc.kind == CoffRelocKind::Absolute {
        return Ok(());
    }
    let at_u32 = reloc.virtual_address;
    let at = u32_to_usize(at_u32).ok_or(CoffError::RelocOutOfRange { at: at_u32 })?;
    let out_of_range = CoffError::RelocOutOfRange { at: at_u32 };
    let patch = section_bytes.get_mut(at..).ok_or(out_of_range)?;
    let overflow = CoffError::RelocOverflow { at: at_u32 };
    let effective_va = |addend: i64| target.va.checked_add_signed(addend).ok_or(overflow);
    match reloc.kind {
        CoffRelocKind::Absolute => Ok(()),
        CoffRelocKind::Addr64 => {
            let field = patch_field::<8>(patch).ok_or(out_of_range)?;
            let addend = i64::from_le_bytes(*field);
            let val = effective_va(addend)?;
            *field = val.to_le_bytes();
            Ok(())
        }
        CoffRelocKind::Addr32 | CoffRelocKind::Addr32Nb | CoffRelocKind::SecRel => {
            // The embedded addend is signed even though the result is unsigned.
            let field = patch_field::<4>(patch).ok_or(out_of_range)?;
            let addend = i64::from(i32::from_le_bytes(*field));
            let value = if reloc.kind == CoffRelocKind::SecRel {
                u64::from(target.section_offset).checked_add_signed(addend).ok_or(overflow)?
            } else if reloc.kind == CoffRelocKind::Addr32Nb {
                effective_va(addend)?.checked_sub(target.image_base).ok_or(overflow)?
            } else {
                effective_va(addend)?
            };
            let Ok(val) = u32::try_from(value) else { return Err(overflow) };
            *field = val.to_le_bytes();
            Ok(())
        }
        CoffRelocKind::Rel32
        | CoffRelocKind::Rel32_1
        | CoffRelocKind::Rel32_2
        | CoffRelocKind::Rel32_3
        | CoffRelocKind::Rel32_4
        | CoffRelocKind::Rel32_5 => {
            let extra: u64 = match reloc.kind {
                CoffRelocKind::Rel32 => 0,
                CoffRelocKind::Rel32_1 => 1,
                CoffRelocKind::Rel32_2 => 2,
                CoffRelocKind::Rel32_3 => 3,
                CoffRelocKind::Rel32_4 => 4,
                CoffRelocKind::Rel32_5 => 5,
                CoffRelocKind::Absolute | CoffRelocKind::Addr64 | CoffRelocKind::Addr32 | CoffRelocKind::Addr32Nb
                | CoffRelocKind::SecRel | CoffRelocKind::Section | CoffRelocKind::Arm64Branch26
                | CoffRelocKind::Arm64PageBaseRel21 | CoffRelocKind::Arm64Rel21 | CoffRelocKind::Arm64PageOffset12A
                | CoffRelocKind::Arm64PageOffset12L | CoffRelocKind::Arm64Branch19 | CoffRelocKind::Arm64Branch14 => 0,
            };
            let field = patch_field::<4>(patch).ok_or(out_of_range)?;
            let existing = i32::from_le_bytes(*field);
            let next_ip = place_va
                .checked_add(4u64.strict_add(extra))
                .ok_or(CoffError::RelocOverflow { at: at_u32 })?;
            let delta = i128::from(effective_va(i64::from(existing))?).strict_sub(i128::from(next_ip));
            let Ok(val) = i32::try_from(delta) else { return Err(overflow) };
            *field = val.to_le_bytes();
            Ok(())
        }
        CoffRelocKind::Section => {
            let field = patch_field::<2>(patch).ok_or(out_of_range)?;
            let existing = u16::from_le_bytes(*field);
            let val = existing
                .checked_add(target.section_index)
                .ok_or(CoffError::RelocOverflow { at: at_u32 })?;
            *field = val.to_le_bytes();
            Ok(())
        }
        CoffRelocKind::Arm64Branch26 => {
            let field = patch_field::<4>(patch).ok_or(out_of_range)?;
            if (place_va & 3) != 0 {
                return Err(CoffError::RelocMisaligned { at: at_u32 });
            }
            let insn = u32::from_le_bytes(*field);
            let addend_words = sign_extend_u32(insn & 0x03FF_FFFF, 26);
            let disp = i128::from(effective_va(i64::from(addend_words).strict_mul(4))?).strict_sub(i128::from(place_va));
            if (disp & 3) != 0 {
                return Err(CoffError::RelocMisaligned { at: at_u32 });
            }
            let imm26 = disp >> 2;
            let min_val: i128 = -(1i128 << 25);
            let max_val: i128 = (1i128 << 25) - 1;
            if imm26 < min_val || imm26 > max_val {
                return Err(CoffError::RelocOverflow { at: at_u32 });
            }
            let Ok(imm26_i32) = i32::try_from(imm26) else { return Err(overflow) };
            let encoded = (insn & 0xFC00_0000) | (i32_to_u32_bits(imm26_i32) & 0x03FF_FFFF);
            *field = encoded.to_le_bytes();
            Ok(())
        }
        CoffRelocKind::Arm64Branch19 => {
            let field = patch_field::<4>(patch).ok_or(out_of_range)?;
            if (place_va & 3) != 0 {
                return Err(CoffError::RelocMisaligned { at: at_u32 });
            }
            let insn = u32::from_le_bytes(*field);
            let addend_words = sign_extend_u32((insn >> 5) & 0x0007_FFFF, 19);
            let disp = i128::from(effective_va(i64::from(addend_words).strict_mul(4))?).strict_sub(i128::from(place_va));
            if (disp & 3) != 0 {
                return Err(CoffError::RelocMisaligned { at: at_u32 });
            }
            let imm19 = disp >> 2;
            let min_val: i128 = -(1i128 << 18);
            let max_val: i128 = (1i128 << 18) - 1;
            if imm19 < min_val || imm19 > max_val {
                return Err(CoffError::RelocOverflow { at: at_u32 });
            }
            let Ok(imm19_i32) = i32::try_from(imm19) else { return Err(overflow) };
            let bits = (i32_to_u32_bits(imm19_i32) & 0x0007_FFFF) << 5;
            let encoded = (insn & !(0x0007_FFFF << 5)) | bits;
            *field = encoded.to_le_bytes();
            Ok(())
        }
        CoffRelocKind::Arm64Branch14 => {
            let field = patch_field::<4>(patch).ok_or(out_of_range)?;
            if (place_va & 3) != 0 {
                return Err(CoffError::RelocMisaligned { at: at_u32 });
            }
            let insn = u32::from_le_bytes(*field);
            let addend_words = sign_extend_u32((insn >> 5) & 0x3FFF, 14);
            let disp = i128::from(effective_va(i64::from(addend_words).strict_mul(4))?).strict_sub(i128::from(place_va));
            if (disp & 3) != 0 {
                return Err(CoffError::RelocMisaligned { at: at_u32 });
            }
            let imm14 = disp >> 2;
            let min_val: i128 = -(1i128 << 13);
            let max_val: i128 = (1i128 << 13) - 1;
            if imm14 < min_val || imm14 > max_val {
                return Err(CoffError::RelocOverflow { at: at_u32 });
            }
            let Ok(imm14_i32) = i32::try_from(imm14) else { return Err(overflow) };
            let bits = (i32_to_u32_bits(imm14_i32) & 0x3FFF) << 5;
            let encoded = (insn & !(0x3FFF << 5)) | bits;
            *field = encoded.to_le_bytes();
            Ok(())
        }
        CoffRelocKind::Arm64PageBaseRel21 => {
            let field = patch_field::<4>(patch).ok_or(out_of_range)?;
            if place_va & 3 != 0 {
                return Err(CoffError::RelocMisaligned { at: at_u32 });
            }
            let insn = u32::from_le_bytes(*field);
            let immlo = (insn >> 29) & 0x3;
            let immhi = (insn >> 5) & 0x0007_FFFF;
            let addend = sign_extend_u32((immhi << 2) | immlo, 21);
            let sym_addr = effective_va(i64::from(addend))?;
            let target_page = i128::from(sym_addr) & !0xFFF_i128;
            let place_page = i128::from(place_va) & !0xFFF_i128;
            let page_delta = target_page.strict_sub(place_page) >> 12;
            let min_val: i128 = -(1i128 << 20);
            let max_val: i128 = (1i128 << 20) - 1;
            if page_delta < min_val || page_delta > max_val {
                return Err(CoffError::RelocOverflow { at: at_u32 });
            }
            let Ok(delta_i32) = i32::try_from(page_delta) else { return Err(overflow) };
            let bits = i32_to_u32_bits(delta_i32);
            let new_lo = (bits & 0x3) << 29;
            let new_hi = ((bits >> 2) & 0x0007_FFFF) << 5;
            let encoded = (insn & !((0x3 << 29) | (0x0007_FFFF << 5))) | new_lo | new_hi;
            *field = encoded.to_le_bytes();
            Ok(())
        }
        CoffRelocKind::Arm64Rel21 => {
            let field = patch_field::<4>(patch).ok_or(out_of_range)?;
            if place_va & 3 != 0 {
                return Err(CoffError::RelocMisaligned { at: at_u32 });
            }
            let insn = u32::from_le_bytes(*field);
            let immlo = (insn >> 29) & 0x3;
            let immhi = (insn >> 5) & 0x0007_FFFF;
            let addend = sign_extend_u32((immhi << 2) | immlo, 21);
            let delta = i128::from(effective_va(i64::from(addend))?).strict_sub(i128::from(place_va));
            let min_val: i128 = -(1i128 << 20);
            let max_val: i128 = (1i128 << 20) - 1;
            if delta < min_val || delta > max_val {
                return Err(CoffError::RelocOverflow { at: at_u32 });
            }
            let Ok(delta_i32) = i32::try_from(delta) else { return Err(overflow) };
            let bits = i32_to_u32_bits(delta_i32);
            let new_lo = (bits & 0x3) << 29;
            let new_hi = ((bits >> 2) & 0x0007_FFFF) << 5;
            let encoded = (insn & !((0x3 << 29) | (0x0007_FFFF << 5))) | new_lo | new_hi;
            *field = encoded.to_le_bytes();
            Ok(())
        }
        CoffRelocKind::Arm64PageOffset12A => {
            let field = patch_field::<4>(patch).ok_or(out_of_range)?;
            if place_va & 3 != 0 {
                return Err(CoffError::RelocMisaligned { at: at_u32 });
            }
            let insn = u32::from_le_bytes(*field);
            if insn & (1 << 22) != 0 {
                return Err(CoffError::Malformed { what: "shifted PAGEOFFSET_12A immediate", at: at_u32 });
            }
            let existing_imm = u64::from((insn >> 10) & 0xFFF);
            let page_off = target.va.checked_add(existing_imm).ok_or(overflow)? & 0xFFF;
            let Ok(imm12) = u32::try_from(page_off) else { return Err(overflow) };
            let encoded = (insn & !(0xFFF << 10)) | (imm12 << 10);
            *field = encoded.to_le_bytes();
            Ok(())
        }
        CoffRelocKind::Arm64PageOffset12L => {
            let field = patch_field::<4>(patch).ok_or(out_of_range)?;
            if place_va & 3 != 0 {
                return Err(CoffError::RelocMisaligned { at: at_u32 });
            }
            let insn = u32::from_le_bytes(*field);
            let scale = arm64_ldst_scale(insn);
            let existing_scaled = u64::from((insn >> 10) & 0xFFF);
            let existing_bytes = existing_scaled.strict_shl(scale);
            let page_off = target.va.checked_add(existing_bytes).ok_or(overflow)? & 0xFFF;
            let align_mask = 1u64.strict_shl(scale).strict_sub(1);
            if (page_off & align_mask) != 0 {
                return Err(CoffError::RelocMisaligned { at: at_u32 });
            }
            let Ok(scaled) = u32::try_from(page_off.strict_shr(scale) & 0xFFF) else { return Err(overflow) };
            let encoded = (insn & !(0xFFF << 10)) | (scaled << 10);
            *field = encoded.to_le_bytes();
            Ok(())
        }
    }
}

/// Computes the byte-offset shift (`0..=4`) for an AArch64 unsigned-immediate LDR/STR instruction.
fn arm64_ldst_scale(insn: u32) -> u32 {
    let size = (insn >> 30) & 0x3;
    let is_simd = ((insn >> 26) & 0x1) != 0;
    let opc_hi = (insn >> 23) & 0x1;
    if is_simd && size == 0 && opc_hi != 0 {
        4
    } else {
        size
    }
}

// ---- Internal helpers ----

fn u32_to_usize(value: u32) -> Option<usize> {
    let Ok(offset) = usize::try_from(value) else {
        return None;
    };
    Some(offset)
}

fn at32(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}

fn checked_end(bytes: &[u8], start: usize, len: usize, field_at: u32) -> Result<usize, CoffError> {
    start.checked_add(len).filter(|&end| end <= bytes.len()).ok_or(CoffError::Truncated { at: field_at })
}

fn checked_range(bytes: &[u8], start: usize, len: usize, field_at: u32) -> Result<&[u8], CoffError> {
    let end = checked_end(bytes, start, len, field_at)?;
    bytes.get(start..end).ok_or(CoffError::Truncated { at: field_at })
}

fn read_bytes<const N: usize>(bytes: &[u8], at: usize) -> Option<[u8; N]> {
    let mut field = [0u8; N];
    field.copy_from_slice(bytes.get(at..)?.get(..N)?);
    Some(field)
}

fn patch_field<const N: usize>(patch: &mut [u8]) -> Option<&mut [u8; N]> {
    match patch.get_mut(..N)?.try_into() {
        Ok(field) => Some(field),
        Err(_) => None,
    }
}

fn u16_at(bytes: &[u8], at: usize) -> Result<u16, CoffError> {
    let field = read_bytes(bytes, at).ok_or(CoffError::Truncated { at: at32(at) })?;
    Ok(u16::from_le_bytes(field))
}

fn u32_at(bytes: &[u8], at: usize) -> Result<u32, CoffError> {
    let field = read_bytes(bytes, at).ok_or(CoffError::Truncated { at: at32(at) })?;
    Ok(u32::from_le_bytes(field))
}

fn sign_extend_u32(bits: u32, width: u32) -> i32 {
    let shift = 32u32.strict_sub(width);
    i32::from_le_bytes(bits.strict_shl(shift).to_le_bytes()).strict_shr(shift)
}

fn i32_to_u32_bits(value: i32) -> u32 {
    u32::from_le_bytes(value.to_le_bytes())
}

fn trim_nul(bytes: &[u8]) -> &[u8] {
    bytes.split(|&b| b == 0).next().unwrap_or(bytes)
}

fn trim_end_byte(mut bytes: &[u8], pad: u8) -> &[u8] {
    while let Some((&last, rest)) = bytes.split_last() {
        if last != pad {
            break;
        }
        bytes = rest;
    }
    bytes
}

fn strip_leading_prefix(name: &[u8]) -> &[u8] {
    match name.split_first() {
        Some((&b'?', rest)) | Some((&b'@', rest)) | Some((&b'_', rest)) => rest,
        Some(_) | None => name,
    }
}

fn split_cstr<'a>(bytes: &'a [u8], at: u32) -> Result<(&'a [u8], &'a [u8]), CoffError> {
    let mut fields = bytes.splitn(2, |&b| b == 0);
    let missing = CoffError::Malformed { what: "unterminated C string", at };
    Ok((fields.next().ok_or(missing)?, fields.next().ok_or(missing)?))
}

fn verify_strtab_offset(terminated: usize, offset: u32, field_at: u32) -> Result<(), CoffError> {
    if offset < 4 {
        return Err(CoffError::Malformed { what: "coff string table offset < 4", at: field_at });
    }
    let off = u32_to_usize(offset).ok_or(CoffError::Malformed { what: "coff string table offset out of bounds", at: field_at })?;
    if off >= terminated {
        return Err(CoffError::Malformed { what: "missing or unterminated COFF string", at: field_at });
    }
    Ok(())
}

// The last long name's start and NUL position, local to one table walk.
type NameRange = Option<(usize, usize)>;

fn read_strtab_cstr_verified<'a>(strtab: &'a [u8], offset: u32, names: &mut NameRange) -> Option<&'a [u8]> {
    let off = u32_to_usize(offset)?;
    if let Some((start, end)) = *names {
        if off <= end {
            if off >= start {
                return strtab.get(off..end);
            }
            // A longer spelling might share the cached suffix.
            let prefix = strtab.get(off..start)?;
            let nul = match prefix.iter().position(|&b| b == 0) {
                Some(i) => off.checked_add(i)?,
                None => end,
            };
            *names = Some((off, nul));
            return strtab.get(off..nul);
        }
    }
    let name = trim_nul(strtab.get(off..)?);
    *names = Some((off, off.checked_add(name.len())?));
    Some(name)
}

fn parse_decimal_u32(digits: &[u8]) -> Option<u32> {
    if digits.is_empty() {
        return None;
    }
    let mut val: u32 = 0;
    for &b in digits {
        if !b.is_ascii_digit() {
            return None;
        }
        val = val.checked_mul(10)?.checked_add(u32::from(b.checked_sub(b'0')?))?;
    }
    Some(val)
}

fn parse_decimal_usize(digits: &[u8]) -> Option<usize> {
    if digits.is_empty() {
        return None;
    }
    let mut val: usize = 0;
    for &b in digits {
        if !b.is_ascii_digit() {
            return None;
        }
        val = val.checked_mul(10)?.checked_add(usize::from(b.checked_sub(b'0')?))?;
    }
    Some(val)
}

fn verify_section_name(name_field: &[u8], terminated: usize, field_at: u32) -> Result<(), CoffError> {
    let trimmed = trim_nul(name_field);
    if let Some(rest) = trimmed.strip_prefix(b"/") {
        let digits = trim_end_byte(rest, b' ');
        let offset = parse_decimal_u32(digits).ok_or(CoffError::Malformed {
            what: "section /N name is not a decimal string-table offset",
            at: field_at,
        })?;
        verify_strtab_offset(terminated, offset, field_at)
    } else {
        Ok(())
    }
}

fn resolve_section_name_verified<'a>(name_field: &'a [u8], strtab: &'a [u8], names: &mut NameRange) -> Option<&'a [u8]> {
    let trimmed = trim_nul(name_field);
    if let Some(rest) = trimmed.strip_prefix(b"/") {
        let digits = trim_end_byte(rest, b' ');
        let offset = parse_decimal_u32(digits)?;
        read_strtab_cstr_verified(strtab, offset, names)
    } else {
        Some(trimmed)
    }
}

fn decode_section_number(raw: i16, section_count: u16, field_at: u32) -> Result<CoffSectionNumber, CoffError> {
    match raw {
        IMAGE_SYM_UNDEFINED => Ok(CoffSectionNumber::Undefined),
        IMAGE_SYM_ABSOLUTE => Ok(CoffSectionNumber::Absolute),
        IMAGE_SYM_DEBUG => Ok(CoffSectionNumber::Debug),
        n => {
            // Values with bit 15 set still identify sections through 0xfeff.
            let number = u16::from_le_bytes(n.to_le_bytes());
            if number > section_count {
                return Err(CoffError::Malformed { what: "symbol section number exceeds section count", at: field_at });
            }
            Ok(CoffSectionNumber::Section(number))
        }
    }
}

fn is_primary_symbol_scan(bytes: &[u8], sym_table_offset: usize, mut i: usize, target: usize) -> bool {
    while i < target {
        let Some(at) = i.checked_mul(COFF_SYMBOL_LEN).and_then(|v| sym_table_offset.checked_add(v)) else {
            return false;
        };
        let Some(&aux) = bytes.get(at..).and_then(|tail| tail.get(17)) else {
            return false;
        };
        i = i.strict_add(usize::from(aux).strict_add(1));
    }
    i == target
}

fn read_ar_header<'a>(bytes: &'a [u8], at: usize) -> Result<(&'a [u8], &'a [u8], usize), CoffError> {
    let hdr_end = at.checked_add(AR_HEADER_LEN).ok_or(CoffError::Truncated { at: at32(at) })?;
    let header = bytes.get(at..hdr_end).ok_or(CoffError::Truncated { at: at32(at) })?;
    if !header.ends_with(AR_FMAG) {
        return Err(CoffError::InvalidArchive { what: "ar_fmag is not `\\n", at: at32(at) });
    }
    let size_digits = trim_end_byte(checked_range(header, 48, 10, at32(at))?, b' ');
    let size = parse_decimal_usize(size_digits)
        .ok_or(CoffError::InvalidArchive { what: "ar_size is not a decimal integer", at: at32(at) })?;
    let data_end = hdr_end.checked_add(size).ok_or(CoffError::Truncated { at: at32(at) })?;
    let data = bytes.get(hdr_end..data_end).ok_or(CoffError::Truncated { at: at32(at) })?;
    let next_at = data_end.checked_add(size & 1).ok_or(CoffError::Truncated { at: at32(at) })?;
    if next_at > bytes.len() {
        return Err(CoffError::Truncated { at: at32(data_end) });
    }
    if size & 1 != 0 && bytes.get(data_end) != Some(&b'\n') {
        return Err(CoffError::InvalidArchive { what: "invalid archive padding byte", at: at32(data_end) });
    }
    let raw_name = trim_end_byte(checked_range(header, 0, 16, at32(at))?, b' ');
    Ok((raw_name, data, next_at))
}

// Check termination once, so each /offset needs only a boundary check.
fn verify_long_names(table: &[u8], start: usize) -> Result<(), CoffError> {
    let mut entry = 0;
    for (i, &byte) in table.iter().enumerate() {
        if byte == b'\n' {
            // GNU ar can include a final alignment newline in the table size.
            if entry == i && i.strict_add(1) == table.len() {
                return Ok(());
            }
            if i == entry || table.get(i.strict_sub(1)) != Some(&b'/') {
                return Err(CoffError::InvalidArchive { what: "invalid // name terminator", at: at32(start.strict_add(i)) });
            }
        }
        if byte == 0 || byte == b'\n' {
            entry = i.strict_add(1);
        }
    }
    if entry != table.len() {
        return Err(CoffError::InvalidArchive { what: "unterminated // name", at: at32(start.strict_add(entry)) });
    }
    Ok(())
}

fn verify_lib_member_name(
    raw_name: &[u8],
    long_names: Option<&[u8]>,
    at: u32,
) -> Result<(), CoffError> {
    if raw_name.is_empty() {
        return Err(CoffError::InvalidArchive { what: "empty member name", at });
    }
    if let Some(rest) = raw_name.strip_prefix(b"/") {
        let off = parse_decimal_usize(rest)
            .ok_or(CoffError::InvalidArchive { what: "invalid /<offset> long member name", at })?;
        let table = long_names.ok_or(CoffError::InvalidArchive { what: "long member name without // table", at })?;
        let invalid = CoffError::InvalidArchive { what: "invalid // entry offset", at };
        let tail = table.get(off..).ok_or(invalid)?;
        if tail.is_empty() || (off != 0 && !matches!(table.get(off.strict_sub(1)), Some(&0) | Some(&b'\n'))) {
            return Err(invalid);
        }
        if tail.starts_with(b"\0") || tail.starts_with(b"\n") || tail.starts_with(b"/\n") {
            return Err(CoffError::InvalidArchive { what: "empty // entry", at });
        }
    }
    Ok(())
}

fn resolve_lib_member_name_verified<'a>(raw_name: &'a [u8], long_names: Option<&'a [u8]>) -> Option<&'a [u8]> {
    if let Some(rest) = raw_name.strip_prefix(b"/") {
        let off = parse_decimal_usize(rest)?;
        let slice = long_names?.get(off..)?;
        let end = slice.iter().position(|&b| b == 0 || b == b'\n')?;
        let name = slice.get(..end)?;
        if slice.get(end) == Some(&b'\n') {
            name.strip_suffix(b"/")
        } else {
            Some(name)
        }
    } else {
        Some(raw_name.strip_suffix(b"/").unwrap_or(raw_name))
    }
}

fn decode_verified_archive_member<'a>(bytes: &'a [u8]) -> Option<CoffArchiveMember<'a>> {
    if is_short_import(bytes) {
        let Ok(import) = VerifiedShortImport::verify(bytes) else {
            return None;
        };
        Some(CoffArchiveMember::ShortImport(import))
    } else {
        let raw_machine = u16::from_le_bytes(read_bytes(bytes, 0)?);
        let Ok(machine) = CoffMachine::from_raw(raw_machine) else {
            return None;
        };
        let section_count = u16::from_le_bytes(read_bytes(bytes, 2)?);
        let time_date_stamp = u32::from_le_bytes(read_bytes(bytes, 4)?);
        let sym_ptr = u32::from_le_bytes(read_bytes(bytes, 8)?);
        let sym_count = u32::from_le_bytes(read_bytes(bytes, 12)?);
        let opt_hdr_size = u16::from_le_bytes(read_bytes(bytes, 16)?);
        let characteristics = u16::from_le_bytes(read_bytes(bytes, 18)?);
        let section_table_offset = COFF_HEADER_LEN.checked_add(usize::from(opt_hdr_size))?;
        let sym_table_offset = u32_to_usize(sym_ptr)?;
        let strtab = if sym_ptr == 0 {
            bytes.get(..0)?
        } else {
            let st_off = sym_table_offset.checked_add(u32_to_usize(sym_count)?.checked_mul(COFF_SYMBOL_LEN)?)?;
            let tail = bytes.get(st_off..)?;
            if tail.is_empty() {
                tail
            } else {
                let len = u32_to_usize(u32::from_le_bytes(read_bytes(tail, 0)?))?;
                tail.get(..len)?
            }
        };
        Some(CoffArchiveMember::Object(VerifiedCoff {
            bytes,
            machine,
            time_date_stamp,
            characteristics,
            section_table_offset,
            section_count,
            sym_table_offset,
            sym_count,
            strtab,
        }))
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::cap::Vec;
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{Alloc, DropWith, Erased, LinearGuard};

    use super::*;

    fn push_u16(out: &mut Vec<u8>, v: u16) using alloc: Alloc<'_> {
        out.extend_from_slice(&v.to_le_bytes());
    }

    fn push_u32(out: &mut Vec<u8>, v: u32) using alloc: Alloc<'_> {
        out.extend_from_slice(&v.to_le_bytes());
    }

    fn push_i16(out: &mut Vec<u8>, v: i16) using alloc: Alloc<'_> {
        out.extend_from_slice(&v.to_le_bytes());
    }

    fn push_name8(out: &mut Vec<u8>, s: &[u8]) using alloc: Alloc<'_> {
        let mut buf = [0u8; 8];
        let n = if s.len() < 8 { s.len() } else { 8 };
        buf[..n].copy_from_slice(&s[..n]);
        out.extend_from_slice(&buf);
    }

    fn push_strtab_name(out: &mut Vec<u8>, offset: u32) using alloc: Alloc<'_> {
        push_u32(out, 0);
        push_u32(out, offset);
    }

    fn write_ar_member(out: &mut Vec<u8>, name: &[u8], payload: &[u8]) -> Result<(), &'static str> using alloc: Alloc<'_> {
        let mut hdr = [b' '; 60];
        let n = if name.len() < 16 { name.len() } else { 16 };
        hdr[..n].copy_from_slice(&name[..n]);
        // Decimal size at 48..58
        let mut digits = [b' '; 10];
        let mut len = payload.len();
        let mut idx = 0usize;
        if len == 0 {
            digits[0] = b'0';
        } else {
            let mut rev = [0u8; 10];
            while len > 0 {
                let d = u8::try_from(len % 10).map_err(|_| "fixture field overflow")?;
                *rev.get_mut(idx).ok_or("archive size exceeds ten digits")? = b'0' + d;
                idx += 1;
                len /= 10;
            }
            for i in 0..idx {
                digits[i] = rev[idx - 1 - i];
            }
        }
        hdr[48..58].copy_from_slice(&digits);
        hdr[58] = b'`';
        hdr[59] = b'\n';
        out.extend_from_slice(&hdr);
        out.extend_from_slice(payload);
        if (payload.len() & 1) != 0 {
            out.push(b'\n');
        }
        Ok(())
    }

    fn build_amd64_coff<'a>() -> Result<LinearGuard<Vec<u8>, impl FnOnce(Vec<u8>) + 'a>, &'static str> using alloc: Alloc<'a> {
        // Section 0: long name "/4" -> ".text$very_long_section_name", 64 bytes of code, 10 relocs.
        // Section 1: ".rdata", 16 bytes, 0 relocs.
        // Symbols:
        //   0: short name "main", section 1, EXTERNAL, 0 aux
        //   1: long name (strtab offset 33) -> "very_long_external_symbol_name", section 0 (undef), EXTERNAL, 0 aux
        //   2: ".text" section symbol, section 1, STATIC, 1 aux (SectionDef with COMDAT_SELECT_ANY)
        //   3: aux record for sym 2
        //   4: "weak_sym", section 0, WEAK_EXTERNAL, 1 aux (WeakExternal pointing to sym 1)
        //   5: aux record for sym 4
        let mut strtab = LinearGuard::new(Vec::<u8>::new(), move |bytes| bytes.drop_with(alloc));
        push_u32(&mut strtab, 0); // patched with final length
        let sec_name_off = u32::try_from(strtab.len()).map_err(|_| "fixture field overflow")?;
        strtab.extend_from_slice(b".text$very_long_section_name\0");
        let sym_name_off = u32::try_from(strtab.len()).map_err(|_| "fixture field overflow")?;
        strtab.extend_from_slice(b"very_long_external_symbol_name\0");
        let strtab_len = u32::try_from(strtab.len()).map_err(|_| "fixture field overflow")?;
        strtab[0..4].copy_from_slice(&strtab_len.to_le_bytes());

        let mut text_data = [0u8; 64];
        // Pre-seed in-place addends for REL32 (at 0: +4) and ADDR64 (at 32: +8)
        text_data[0..4].copy_from_slice(&4i32.to_le_bytes());
        text_data[32..40].copy_from_slice(&8u64.to_le_bytes());
        let rdata = [0xAAu8; 16];

        let relocs: [(u32, u32, u16); 10] = [
            (0, 1, IMAGE_REL_AMD64_REL32),
            (4, 1, IMAGE_REL_AMD64_REL32_1),
            (8, 1, IMAGE_REL_AMD64_REL32_2),
            (12, 1, IMAGE_REL_AMD64_REL32_3),
            (16, 1, IMAGE_REL_AMD64_REL32_4),
            (20, 1, IMAGE_REL_AMD64_REL32_5),
            (24, 0, IMAGE_REL_AMD64_ADDR32NB),
            (32, 0, IMAGE_REL_AMD64_ADDR64),
            (40, 0, IMAGE_REL_AMD64_SECREL),
            (44, 0, IMAGE_REL_AMD64_SECTION),
        ];

        let header_and_sections = COFF_HEADER_LEN + 2 * COFF_SECTION_HEADER_LEN;
        let text_off = header_and_sections;
        let rdata_off = text_off + text_data.len();
        let reloc_off = rdata_off + rdata.len();
        let sym_off = reloc_off + relocs.len() * COFF_RELOC_LEN;
        let sym_count: u32 = 6;

        let mut out = LinearGuard::new(Vec::<u8>::new(), move |bytes| bytes.drop_with(alloc));
        // COFF header
        push_u16(&mut out, IMAGE_FILE_MACHINE_AMD64);
        push_u16(&mut out, 2);
        push_u32(&mut out, 0);
        push_u32(&mut out, u32::try_from(sym_off).map_err(|_| "fixture field overflow")?);
        push_u32(&mut out, sym_count);
        push_u16(&mut out, 0);
        push_u16(&mut out, 0);

        // Section 0 header (name = "/4")
        assert!(sec_name_off == 4);
        push_name8(&mut out, b"/4");
        push_u32(&mut out, 0);
        push_u32(&mut out, 0);
        push_u32(&mut out, u32::try_from(text_data.len()).map_err(|_| "fixture field overflow")?);
        push_u32(&mut out, u32::try_from(text_off).map_err(|_| "fixture field overflow")?);
        push_u32(&mut out, u32::try_from(reloc_off).map_err(|_| "fixture field overflow")?);
        push_u32(&mut out, 0);
        push_u16(&mut out, u16::try_from(relocs.len()).map_err(|_| "fixture field overflow")?);
        push_u16(&mut out, 0);
        // align 16 bytes -> nibble 5 (2^(5-1) = 16)
        push_u32(
            &mut out,
            IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE | IMAGE_SCN_MEM_READ | IMAGE_SCN_LNK_COMDAT | (5 << 20),
        );

        // Section 1 header (".rdata")
        push_name8(&mut out, b".rdata");
        push_u32(&mut out, 0);
        push_u32(&mut out, 0);
        push_u32(&mut out, u32::try_from(rdata.len()).map_err(|_| "fixture field overflow")?);
        push_u32(&mut out, u32::try_from(rdata_off).map_err(|_| "fixture field overflow")?);
        push_u32(&mut out, 0);
        push_u32(&mut out, 0);
        push_u16(&mut out, 0);
        push_u16(&mut out, 0);
        push_u32(&mut out, IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | (4 << 20));

        // Raw data
        out.extend_from_slice(&text_data);
        out.extend_from_slice(&rdata);

        // Relocs
        for (va, sym, kind) in relocs {
            push_u32(&mut out, va);
            push_u32(&mut out, sym);
            push_u16(&mut out, kind);
        }

        // Symbol 0: main
        push_name8(&mut out, b"main");
        push_u32(&mut out, 0);
        push_i16(&mut out, 1);
        push_u16(&mut out, 0x20);
        out.push(IMAGE_SYM_CLASS_EXTERNAL);
        out.push(0);

        // Symbol 1: long external symbol
        push_strtab_name(&mut out, sym_name_off);
        push_u32(&mut out, 0);
        push_i16(&mut out, IMAGE_SYM_UNDEFINED);
        push_u16(&mut out, 0);
        out.push(IMAGE_SYM_CLASS_EXTERNAL);
        out.push(0);

        // Symbol 2: section def + 1 aux
        push_name8(&mut out, b".text");
        push_u32(&mut out, 0);
        push_i16(&mut out, 1);
        push_u16(&mut out, 0);
        out.push(IMAGE_SYM_CLASS_STATIC);
        out.push(1);
        // Symbol 3: aux SectionDef
        push_u32(&mut out, 64);
        push_u16(&mut out, 10);
        push_u16(&mut out, 0);
        push_u32(&mut out, 0x1234_5678);
        push_u16(&mut out, 1);
        out.push(IMAGE_COMDAT_SELECT_ANY);
        out.extend_from_slice(&[0u8; 3]);

        // Symbol 4: weak external + 1 aux
        push_name8(&mut out, b"weak_sym");
        push_u32(&mut out, 0);
        push_i16(&mut out, IMAGE_SYM_UNDEFINED);
        push_u16(&mut out, 0);
        out.push(IMAGE_SYM_CLASS_WEAK_EXTERNAL);
        out.push(1);
        // Symbol 5: aux WeakExternal
        push_u32(&mut out, 1);
        push_u32(&mut out, IMAGE_WEAK_EXTERN_SEARCH_ALIAS);
        out.extend_from_slice(&[0u8; 10]);

        // String table
        out.extend_from_slice(&strtab);
        Ok(out)
    }

    fn build_arm64_coff<'a>() -> Result<LinearGuard<Vec<u8>, impl FnOnce(Vec<u8>) + 'a>, &'static str> using alloc: Alloc<'a> {
        // Section 0: ".text", 48 bytes with AArch64 instructions + data slots.
        //   0: BL #0        (0x9400_0000) -> BRANCH26
        //   4: ADRP x0, #0  (0x9000_0000) -> PAGEBASE_REL21
        //   8: ADD x0,x0,#0 (0x9100_0000) -> PAGEOFFSET_12A
        //  12: LDR x1,[x0]  (0xF940_0001) -> PAGEOFFSET_12L (8-byte scaled, shift 3)
        //  16: LDR q0,[x0]  (0x3DC0_0000) -> PAGEOFFSET_12L (16-byte SIMD scaled, shift 4)
        //  24: 8-byte slot                -> ADDR64
        //  32: 4-byte slot                -> ADDR32NB
        //  36: 4-byte slot                -> SECREL
        //  40: 2-byte slot                -> SECTION
        let mut text = [0u8; 48];
        text[0..4].copy_from_slice(&0x9400_0000u32.to_le_bytes());
        text[4..8].copy_from_slice(&0x9000_0000u32.to_le_bytes());
        text[8..12].copy_from_slice(&0x9100_0000u32.to_le_bytes());
        text[12..16].copy_from_slice(&0xF940_0001u32.to_le_bytes());
        text[16..20].copy_from_slice(&0x3DC0_0000u32.to_le_bytes());

        let relocs: [(u32, u32, u16); 9] = [
            (0, 0, IMAGE_REL_ARM64_BRANCH26),
            (4, 0, IMAGE_REL_ARM64_PAGEBASE_REL21),
            (8, 0, IMAGE_REL_ARM64_PAGEOFFSET_12A),
            (12, 0, IMAGE_REL_ARM64_PAGEOFFSET_12L),
            (16, 0, IMAGE_REL_ARM64_PAGEOFFSET_12L),
            (24, 0, IMAGE_REL_ARM64_ADDR64),
            (32, 0, IMAGE_REL_ARM64_ADDR32NB),
            (36, 0, IMAGE_REL_ARM64_SECREL),
            (40, 0, IMAGE_REL_ARM64_SECTION),
        ];

        let text_off = COFF_HEADER_LEN + COFF_SECTION_HEADER_LEN;
        let reloc_off = text_off + text.len();
        let sym_off = reloc_off + relocs.len() * COFF_RELOC_LEN;

        let mut out = LinearGuard::new(Vec::<u8>::new(), move |bytes| bytes.drop_with(alloc));
        push_u16(&mut out, IMAGE_FILE_MACHINE_ARM64);
        push_u16(&mut out, 1);
        push_u32(&mut out, 0);
        push_u32(&mut out, u32::try_from(sym_off).map_err(|_| "fixture field overflow")?);
        push_u32(&mut out, 1);
        push_u16(&mut out, 0);
        push_u16(&mut out, 0);

        push_name8(&mut out, b".text");
        push_u32(&mut out, 0);
        push_u32(&mut out, 0);
        push_u32(&mut out, u32::try_from(text.len()).map_err(|_| "fixture field overflow")?);
        push_u32(&mut out, u32::try_from(text_off).map_err(|_| "fixture field overflow")?);
        push_u32(&mut out, u32::try_from(reloc_off).map_err(|_| "fixture field overflow")?);
        push_u32(&mut out, 0);
        push_u16(&mut out, u16::try_from(relocs.len()).map_err(|_| "fixture field overflow")?);
        push_u16(&mut out, 0);
        push_u32(&mut out, IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE | IMAGE_SCN_MEM_READ | (3 << 20));

        out.extend_from_slice(&text);
        for (va, sym, kind) in relocs {
            push_u32(&mut out, va);
            push_u32(&mut out, sym);
            push_u16(&mut out, kind);
        }

        // Symbol 0: target_fn
        push_name8(&mut out, b"target");
        push_u32(&mut out, 0);
        push_i16(&mut out, 1);
        push_u16(&mut out, 0x20);
        out.push(IMAGE_SYM_CLASS_EXTERNAL);
        out.push(0);

        // Minimal 4-byte empty string table
        push_u32(&mut out, 4);
        Ok(out)
    }

    #[test]
    fn coff_amd64_roundtrip_and_relocations() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let obj = build_amd64_coff()?;
            let coff = VerifiedCoff::verify(&obj).map_err(|_| "valid AMD64 COFF")?;
            assert!(coff.machine() == CoffMachine::Amd64);
            assert!(coff.section_count() == 2);
            assert!(coff.symbol_count() == 6);

            let sec0 = coff.section(0).ok_or("section 0")?;
            assert!(sec0.name == b".text$very_long_section_name");
            assert!(sec0.align_log2 == 4);
            assert!(sec0.is_comdat());
            assert!(sec0.reloc_count == 10);

            let sec1 = coff.section(1).ok_or("section 1")?;
            assert!(sec1.name == b".rdata");
            assert!(sec1.raw_data.len() == 16);

            // Check symbols & aux records.
            let mut primary_count = 0usize;
            for s in coff.symbols() {
                primary_count += 1;
                if s.index == 1 {
                    assert!(s.name == b"very_long_external_symbol_name");
                    assert!(s.section == CoffSectionNumber::Undefined);
                } else if s.index == 2 {
                    let mut aux = coff.aux_records(&s);
                    let a0 = aux.next().ok_or("section def aux")?;
                    assert!(
                        a0 == CoffAuxRecord::SectionDef(CoffAuxSectionDef {
                            length: 64,
                            number_of_relocations: 10,
                            number_of_linenumbers: 0,
                            checksum: 0x1234_5678,
                            number: 1,
                            selection: IMAGE_COMDAT_SELECT_ANY,
                        })
                    );
                    assert!(aux.next().is_none());
                } else if s.index == 4 {
                    let mut aux = coff.aux_records(&s);
                    let a0 = aux.next().ok_or("weak ext aux")?;
                    assert!(
                        a0 == CoffAuxRecord::WeakExternal(CoffAuxWeakExternal {
                            tag_index: 1,
                            characteristics: IMAGE_WEAK_EXTERN_SEARCH_ALIAS,
                        })
                    );
                }
            }
            assert!(primary_count == 4);
            // Aux slots 3 and 5 must return None from `symbol()`.
            assert!(coff.symbol(3).is_none());
            assert!(coff.symbol(5).is_none());

            // Apply all 10 AMD64 relocations to a mutable copy of `.text`.
            let mut buf = [0u8; 64];
            buf.copy_from_slice(sec0.raw_data);
            let image_base: u64 = 0x0000_0001_4000_0000;
            let text_va: u64 = image_base + 0x1000;
            let target = RelocTarget {
                va: image_base + 0x2340,
                image_base,
                section_index: 2,
                section_offset: 0x340,
            };
            for r in coff.section_relocs(0).ok_or("relocs")? {
                let place_va = text_va + u64::from(r.virtual_address);
                apply_relocation(&mut buf, r, place_va, target).map_err(|_| "apply amd64 reloc")?;
            }
            // REL32 at 0 with in-place addend +4: target(0x2340) - (0x1000 + 4) + 4 = 0x1340
            assert!(i32::from_le_bytes([buf[0], buf[1], buf[2], buf[3]]) == 0x1340);
            // REL32_1 at 4: 0x2340 - (0x1004 + 5) = 0x1337
            assert!(i32::from_le_bytes([buf[4], buf[5], buf[6], buf[7]]) == 0x1337);
            // REL32_2 at 8: 0x2340 - (0x1008 + 6) = 0x1332
            assert!(i32::from_le_bytes([buf[8], buf[9], buf[10], buf[11]]) == 0x1332);
            // REL32_3 at 12: 0x2340 - (0x100C + 7) = 0x132D
            assert!(i32::from_le_bytes([buf[12], buf[13], buf[14], buf[15]]) == 0x132D);
            // REL32_4 at 16: 0x2340 - (0x1010 + 8) = 0x1328
            assert!(i32::from_le_bytes([buf[16], buf[17], buf[18], buf[19]]) == 0x1328);
            // REL32_5 at 20: 0x2340 - (0x1014 + 9) = 0x1323
            assert!(i32::from_le_bytes([buf[20], buf[21], buf[22], buf[23]]) == 0x1323);
            // ADDR32NB at 24: RVA = 0x2340
            assert!(u32::from_le_bytes([buf[24], buf[25], buf[26], buf[27]]) == 0x2340);
            // ADDR64 at 32 with in-place addend +8: image_base + 0x2348
            assert!(
                u64::from_le_bytes([buf[32], buf[33], buf[34], buf[35], buf[36], buf[37], buf[38], buf[39]])
                    == image_base + 0x2348
            );
            // SECREL at 40: 0x340
            assert!(u32::from_le_bytes([buf[40], buf[41], buf[42], buf[43]]) == 0x340);
            // SECTION at 44: 2
            assert!(u16::from_le_bytes([buf[44], buf[45]]) == 2);
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn truncated_patch_leaves_bytes_unchanged() {
        let target = RelocTarget { va: 0, image_base: 0, section_index: 0, section_offset: 0 };
        for (kind, at) in [(CoffRelocKind::Section, 7), (CoffRelocKind::Arm64Branch26, 5), (CoffRelocKind::Addr64, 1)] {
            let reloc = CoffReloc { virtual_address: at, symbol_index: 0, kind };
            let mut bytes = [0x55; 8];
            assert!(apply_relocation(&mut bytes, reloc, 0, target) == Err(CoffError::RelocOutOfRange { at }));
            assert!(bytes == [0x55; 8]);
        }
    }

    #[test]
    fn invalid_archive_name_lookup_returns_none() {
        assert!(resolve_lib_member_name_verified(b"/0", None).is_none());
        assert!(resolve_lib_member_name_verified(b"/0", Some(b"unterminated")).is_none());
        assert!(resolve_lib_member_name_verified(b"/0", Some(b"\n")).is_none());
        assert!(resolve_lib_member_name_verified(b"/9", Some(b"x\0")).is_none());
    }

    #[test]
    fn signed_addends_produce_checked_unsigned_offsets() -> Result<(), &'static str> {
        let target = RelocTarget { va: 8, image_base: 4, section_index: 1, section_offset: 6 };
        for (kind, expected) in [
            (CoffRelocKind::Addr32, 4u32),
            (CoffRelocKind::Addr32Nb, 0),
            (CoffRelocKind::SecRel, 2),
        ] {
            let reloc = CoffReloc { virtual_address: 0, symbol_index: 0, kind };
            let mut bytes = (-4i32).to_le_bytes();
            apply_relocation(&mut bytes, reloc, 0, target).map_err(|_| "negative addend")?;
            assert!(u32::from_le_bytes(bytes) == expected);

            let mut underflow = (-9i32).to_le_bytes();
            assert!(apply_relocation(&mut underflow, reloc, 0, target) == Err(CoffError::RelocOverflow { at: 0 }));
            assert!(underflow == (-9i32).to_le_bytes());
        }

        let rva = CoffReloc { virtual_address: 0, symbol_index: 0, kind: CoffRelocKind::Addr32Nb };
        let mut bytes = 1i32.to_le_bytes();
        let below_base = RelocTarget { va: 3, ..target };
        apply_relocation(&mut bytes, rva, 0, below_base).map_err(|_| "addend reaches image base")?;
        assert!(bytes == [0; 4]);
        let above_range = RelocTarget { va: target.image_base + u64::from(u32::MAX), ..target };
        bytes = 1i32.to_le_bytes();
        assert!(apply_relocation(&mut bytes, rva, 0, above_range) == Err(CoffError::RelocOverflow { at: 0 }));
        Ok(())
    }

    #[test]
    fn pc_relative_relocations_require_representable_targets() {
        let target = RelocTarget { va: 0, image_base: 0, section_index: 1, section_offset: 0 };
        // Each instruction encodes -1 in its immediate field. At address
        // zero the displacement would fit, but the destination cannot.
        for (kind, word) in [
            (CoffRelocKind::Rel32, u32::MAX),
            (CoffRelocKind::Arm64Rel21, 0x70FF_FFE0),
            (CoffRelocKind::Arm64Branch26, 0x17FF_FFFF),
            (CoffRelocKind::Arm64Branch19, 0x54FF_FFE0),
            (CoffRelocKind::Arm64Branch14, 0x3607_FFE0),
        ] {
            let reloc = CoffReloc { virtual_address: 0, symbol_index: 0, kind };
            let mut bytes = word.to_le_bytes();
            assert!(apply_relocation(&mut bytes, reloc, 0, target) == Err(CoffError::RelocOverflow { at: 0 }));
            assert!(bytes == word.to_le_bytes());
        }

        let branch = CoffReloc { virtual_address: 0, symbol_index: 0, kind: CoffRelocKind::Arm64Branch26 };
        let mut bytes = 0x1400_0001u32.to_le_bytes();
        let top = RelocTarget { va: u64::MAX - 3, ..target };
        assert!(apply_relocation(&mut bytes, branch, top.va, top) == Err(CoffError::RelocOverflow { at: 0 }));
        assert!(apply_relocation(&mut bytes, branch, 2, target) == Err(CoffError::RelocMisaligned { at: 0 }));
        let unaligned = RelocTarget { va: 2, ..target };
        assert!(apply_relocation(&mut bytes, branch, 0, unaligned) == Err(CoffError::RelocMisaligned { at: 0 }));
        assert!(bytes == 0x1400_0001u32.to_le_bytes());

        // A low 12-bit result of zero must not hide an address-space overflow.
        for (kind, word) in [
            (CoffRelocKind::Arm64PageOffset12A, 0x9100_1000u32), // ADD #4
            (CoffRelocKind::Arm64PageOffset12L, 0xB940_0400u32), // LDR W0, [X0, #4]
        ] {
            let reloc = CoffReloc { virtual_address: 0, symbol_index: 0, kind };
            let mut bytes = word.to_le_bytes();
            assert!(apply_relocation(&mut bytes, reloc, 0, top) == Err(CoffError::RelocOverflow { at: 0 }));
            assert!(bytes == word.to_le_bytes());
        }
    }

    #[test]
    fn coff_arm64_roundtrip_and_relocations() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let obj = build_arm64_coff()?;
            let coff = VerifiedCoff::verify(&obj).map_err(|_| "valid ARM64 COFF")?;
            assert!(coff.machine() == CoffMachine::Arm64);
            assert!(coff.section_count() == 1);

            let sec0 = coff.section(0).ok_or("section 0")?;
            assert!(sec0.name == b".text");
            assert!(sec0.reloc_count == 9);

            let mut buf = [0u8; 48];
            buf.copy_from_slice(sec0.raw_data);
            let image_base: u64 = 0x0000_0001_4000_0000;
            let text_va: u64 = image_base + 0x1000;
            // Target at page +3 (0x4000), page offset 0x180 (aligned to 16 bytes for both 8B and 16B LDR).
            let target = RelocTarget {
                va: image_base + 0x4180,
                image_base,
                section_index: 3,
                section_offset: 0x180,
            };
            for r in coff.section_relocs(0).ok_or("relocs")? {
                let place_va = text_va + u64::from(r.virtual_address);
                apply_relocation(&mut buf, r, place_va, target).map_err(|_| "apply arm64 reloc")?;
            }

            // BRANCH26 at 0: disp = 0x4180 - 0x1000 = 0x3180 -> imm26 = 0x3180 >> 2 = 0xC60
            let bl = u32::from_le_bytes([buf[0], buf[1], buf[2], buf[3]]);
            assert!(bl == (0x9400_0000 | 0xC60));

            // PAGEBASE_REL21 at 4: page_delta = (0x4000 - 0x1000) >> 12 = 3 -> immlo = 3, immhi = 0
            let adrp = u32::from_le_bytes([buf[4], buf[5], buf[6], buf[7]]);
            assert!(((adrp >> 29) & 0x3) == 3);
            assert!(((adrp >> 5) & 0x7_FFFF) == 0);

            // PAGEOFFSET_12A at 8: imm12 = 0x180
            let add = u32::from_le_bytes([buf[8], buf[9], buf[10], buf[11]]);
            assert!(((add >> 10) & 0xFFF) == 0x180);

            // PAGEOFFSET_12L (8-byte LDR) at 12: scaled = 0x180 >> 3 = 0x30
            let ldr8 = u32::from_le_bytes([buf[12], buf[13], buf[14], buf[15]]);
            assert!(((ldr8 >> 10) & 0xFFF) == 0x30);

            // PAGEOFFSET_12L (16-byte SIMD LDR) at 16: scaled = 0x180 >> 4 = 0x18
            let ldr16 = u32::from_le_bytes([buf[16], buf[17], buf[18], buf[19]]);
            assert!(((ldr16 >> 10) & 0xFFF) == 0x18);

            // ADDR64 at 24
            assert!(
                u64::from_le_bytes([buf[24], buf[25], buf[26], buf[27], buf[28], buf[29], buf[30], buf[31]])
                    == target.va
            );
            // ADDR32NB at 32
            assert!(u32::from_le_bytes([buf[32], buf[33], buf[34], buf[35]]) == 0x4180);
            // SECREL at 36
            assert!(u32::from_le_bytes([buf[36], buf[37], buf[38], buf[39]]) == 0x180);
            // SECTION at 40
            assert!(u16::from_le_bytes([buf[40], buf[41]]) == 3);
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn coff_rejects_image_headers_and_unbacked_counts() {
        const END: usize = COFF_HEADER_LEN + COFF_SECTION_HEADER_LEN;
        let mut bytes = [0u8; END + COFF_RELOC_LEN];
        bytes[..2].copy_from_slice(&IMAGE_FILE_MACHINE_AMD64.to_le_bytes());
        bytes[2] = 1;
        assert!(VerifiedCoff::verify(&bytes).is_ok());
        for (field, value) in [(2usize, 0xfeffu16), (16, u16::MAX), (18, 2), (54, 1)] {
            let mut bad = bytes;
            bad[field..field + 2].copy_from_slice(&value.to_le_bytes());
            assert!(VerifiedCoff::verify(&bad).is_err());
        }

        bytes[44..48].copy_from_slice(&at32(END).to_le_bytes());
        bytes[52] = 1;
        assert!(VerifiedCoff::verify(&bytes).is_ok());
        let mut lines = bytes;
        lines[48..52].copy_from_slice(&at32(END).to_le_bytes());
        lines[54] = 1;
        assert!(VerifiedCoff::verify(&lines).is_err());
        lines[52] = 0;
        assert!(VerifiedCoff::verify(&lines).is_ok());
        lines[36] = 1;
        lines[40..44].copy_from_slice(&at32(END + 5).to_le_bytes());
        assert!(VerifiedCoff::verify(&lines).is_err());
        lines[40..44].copy_from_slice(&at32(END + 6).to_le_bytes());
        assert!(VerifiedCoff::verify(&lines).is_ok());
        let mut overlap = bytes;
        overlap[36..40].copy_from_slice(&at32(COFF_RELOC_LEN).to_le_bytes());
        overlap[40..44].copy_from_slice(&at32(END).to_le_bytes());
        assert!(VerifiedCoff::verify(&overlap).is_err());

        bytes[52..54].copy_from_slice(&u16::MAX.to_le_bytes());
        assert!(VerifiedCoff::verify(&bytes).is_err());
        bytes[56..60].copy_from_slice(&IMAGE_SCN_LNK_NRELOC_OVFL.to_le_bytes());
        bytes[END..END + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        for end in END..=bytes.len() {
            assert!(VerifiedCoff::verify(&bytes[..end]).is_err());
        }
    }

    #[test]
    fn coff_rejects_unbacked_symbols_aux_and_strings() {
        const SYM: usize = COFF_HEADER_LEN + COFF_SECTION_HEADER_LEN;
        const STR: usize = SYM + COFF_SYMBOL_LEN;
        let mut bytes = [0u8; STR + 6];
        bytes[..2].copy_from_slice(&IMAGE_FILE_MACHINE_AMD64.to_le_bytes());
        bytes[2] = 1;
        bytes[8..12].copy_from_slice(&at32(SYM).to_le_bytes());
        bytes[12..16].copy_from_slice(&u32::MAX.to_le_bytes());
        bytes[SYM] = b'x';
        bytes[SYM + 16] = IMAGE_SYM_CLASS_EXTERNAL;
        bytes[STR] = 6;
        bytes[STR + 4] = b'y';
        assert!(VerifiedCoff::verify(&bytes).is_err());
        bytes[12..16].copy_from_slice(&1u32.to_le_bytes());
        assert!(VerifiedCoff::verify(&bytes).is_ok());
        let mut lines = bytes;
        lines[48..52].copy_from_slice(&at32(SYM).to_le_bytes());
        lines[54] = 1;
        assert!(VerifiedCoff::verify(&lines).is_err());
        // The first ten symbol bytes also decode as an ABSOLUTE record.
        let mut overlap = bytes;
        overlap[44..48].copy_from_slice(&at32(SYM).to_le_bytes());
        overlap[52] = 1;
        assert!(VerifiedCoff::verify(&overlap).is_err());
        let mut raw = bytes;
        raw[36] = 1;
        raw[40..44].copy_from_slice(&at32(STR + 4).to_le_bytes());
        assert!(VerifiedCoff::verify(&raw).is_err());

        bytes[SYM + 17] = u8::MAX;
        assert!(VerifiedCoff::verify(&bytes).is_err());
        bytes[SYM + 17] = 0;
        bytes[STR + 5] = b'z';
        assert!(VerifiedCoff::verify(&bytes).is_err());
        bytes[STR + 5] = 0;
        for len in [0u32, 3, u32::MAX] {
            bytes[STR..STR + 4].copy_from_slice(&len.to_le_bytes());
            assert!(VerifiedCoff::verify(&bytes).is_err());
        }
        bytes[STR..STR + 4].copy_from_slice(&6u32.to_le_bytes());
        bytes[SYM] = 0;
        for offset in [3u32, 6, u32::MAX] {
            bytes[SYM + 4..SYM + 8].copy_from_slice(&offset.to_le_bytes());
            assert!(VerifiedCoff::verify(&bytes).is_err());
        }
    }

    #[test]
    fn coff_section_number_boundaries() {
        for number in [0x8000u16, 0xfeff] {
            let raw = i16::from_le_bytes(number.to_le_bytes());
            assert!(decode_section_number(raw, number, 0) == Ok(CoffSectionNumber::Section(number)));
            assert!(decode_section_number(raw, number - 1, 0).is_err());
        }
        assert!(decode_section_number(-1, 0xfeff, 0) == Ok(CoffSectionNumber::Absolute));
        assert!(decode_section_number(-2, 0xfeff, 0) == Ok(CoffSectionNumber::Debug));
        assert!(decode_section_number(-3, 0xfeff, 0).is_err());
        let mut header = [0u8; COFF_HEADER_LEN];
        header[..2].copy_from_slice(&IMAGE_FILE_MACHINE_AMD64.to_le_bytes());
        header[2..4].copy_from_slice(&0xff00u16.to_le_bytes());
        assert!(matches!(VerifiedCoff::verify(&header), Err(CoffError::Malformed { at: 2, .. })));
    }

    #[test]
    fn coff_absolute_padding_and_default_alignment() -> Result<(), &'static str> {
        const RELOCS: usize = COFF_HEADER_LEN + COFF_SECTION_HEADER_LEN;
        let mut bytes = [0u8; RELOCS + COFF_RELOC_LEN];
        bytes[..2].copy_from_slice(&IMAGE_FILE_MACHINE_AMD64.to_le_bytes());
        bytes[2] = 1;
        bytes[44..48].copy_from_slice(&at32(RELOCS).to_le_bytes());
        bytes[52] = 1;
        let obj = VerifiedCoff::verify(&bytes).map_err(|_| "ABSOLUTE without symbols")?;
        assert!(obj.section(0).ok_or("section")?.align_log2 == 4);
        bytes[56] = 8;
        let unpadded = VerifiedCoff::verify(&bytes).map_err(|_| "NO_PAD")?;
        assert!(unpadded.section(0).ok_or("section")?.align_log2 == 0);
        bytes[RELOCS + 8..].copy_from_slice(&IMAGE_REL_AMD64_REL32.to_le_bytes());
        assert!(matches!(VerifiedCoff::verify(&bytes), Err(CoffError::Malformed { .. })));
        Ok(())
    }

    #[test]
    fn coff_tables_and_data_cannot_start_in_headers() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            for field in [8usize, COFF_HEADER_LEN + 20, COFF_HEADER_LEN + 24] {
                let mut obj = build_arm64_coff()?;
                obj[field..field + 4].copy_from_slice(&1u32.to_le_bytes());
                assert!(matches!(VerifiedCoff::verify(&obj), Err(CoffError::Malformed { at, .. }) if at == at32(field)));
            }
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn coff_extended_reloc_count_overflow() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut out = LinearGuard::new(Vec::<u8>::new(), move |bytes| bytes.drop_with(alloc));

            let text_off = COFF_HEADER_LEN + COFF_SECTION_HEADER_LEN;
            let text = [0u8; 16];
            let reloc_off = text_off + text.len();
            let total = usize::from(u16::MAX) + 1;
            let sym_off = reloc_off + total * COFF_RELOC_LEN;

            push_u16(&mut out, IMAGE_FILE_MACHINE_AMD64);
            push_u16(&mut out, 1);
            push_u32(&mut out, 0);
            push_u32(&mut out, u32::try_from(sym_off).map_err(|_| "fixture field overflow")?);
            push_u32(&mut out, 1);
            push_u16(&mut out, 0);
            push_u16(&mut out, 0);

            push_name8(&mut out, b".text");
            push_u32(&mut out, 0);
            push_u32(&mut out, 0);
            push_u32(&mut out, 16);
            push_u32(&mut out, u32::try_from(text_off).map_err(|_| "fixture field overflow")?);
            push_u32(&mut out, u32::try_from(reloc_off).map_err(|_| "fixture field overflow")?);
            push_u32(&mut out, 0);
            push_u16(&mut out, 0xFFFF);
            push_u16(&mut out, 0);
            push_u32(
                &mut out,
                IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE | IMAGE_SCN_MEM_READ | IMAGE_SCN_LNK_NRELOC_OVFL,
            );

            out.extend_from_slice(&text);
            // Sentinel + 0xffff entries, the smallest valid extended table.
            push_u32(&mut out, at32(total));
            push_u32(&mut out, 0);
            push_u16(&mut out, 0);
            // Real reloc 0
            push_u32(&mut out, 0);
            push_u32(&mut out, 0);
            push_u16(&mut out, IMAGE_REL_AMD64_REL32);
            // Real reloc 1
            push_u32(&mut out, 8);
            push_u32(&mut out, 0);
            push_u16(&mut out, IMAGE_REL_AMD64_ADDR64);
            for _ in 3..total {
                out.extend_from_slice(&[0u8; COFF_RELOC_LEN]);
            }

            // Symbol 0
            push_name8(&mut out, b"foo");
            push_u32(&mut out, 0);
            push_i16(&mut out, 1);
            push_u16(&mut out, 0);
            out.push(IMAGE_SYM_CLASS_EXTERNAL);
            out.push(0);
            push_u32(&mut out, 4);

            let coff = VerifiedCoff::verify(&out).map_err(|_| "valid extended reloc COFF")?;
            let sec0 = coff.section(0).ok_or("section 0")?;
            assert!(sec0.reloc_count == u32::from(u16::MAX));
            let mut iter = coff.section_relocs(0).ok_or("relocs")?;
            let r0 = iter.next().ok_or("r0")?;
            let r1 = iter.next().ok_or("r1")?;
            assert!(r0.virtual_address == 0 && r0.kind == CoffRelocKind::Rel32);
            assert!(r1.virtual_address == 8 && r1.kind == CoffRelocKind::Addr64);
            assert!(iter.count() == total - 3);

            for field in [reloc_off + 4, reloc_off + 8] {
                out[field] = 1;
                assert!(matches!(VerifiedCoff::verify(&out), Err(CoffError::Malformed { .. })));
                out[field] = 0;
            }
            out[reloc_off..reloc_off + 4].copy_from_slice(&u32::from(u16::MAX).to_le_bytes());
            assert!(matches!(VerifiedCoff::verify(&out), Err(CoffError::Malformed { .. })));
            out[reloc_off..reloc_off + 4].copy_from_slice(&u32::MAX.to_le_bytes());
            assert!(matches!(VerifiedCoff::verify(&out), Err(CoffError::Truncated { .. })));
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn short_import_consumes_exact_names() -> Result<(), &'static str> {
        let mut bytes = [0u8; IMPORT_OBJECT_HDR_LEN + 6];
        bytes[2..4].copy_from_slice(&IMPORT_OBJECT_SIG2.to_le_bytes());
        bytes[6..8].copy_from_slice(&IMAGE_FILE_MACHINE_AMD64.to_le_bytes());
        bytes[12..16].copy_from_slice(&6u32.to_le_bytes());
        bytes[18] = 4 << 2; // NameExportAs
        bytes[IMPORT_OBJECT_HDR_LEN..].copy_from_slice(b"s\0d\0e\0");
        let import = VerifiedShortImport::verify(&bytes).map_err(|_| "explicit alias")?;
        assert!(import.resolved_export_name() == Some(&b"e"[..]));
        bytes[18] = 1 << 2; // Name takes only two strings.
        assert!(VerifiedShortImport::verify(&bytes).is_err());
        bytes[12] = 4;
        assert!(VerifiedShortImport::verify(&bytes).is_err());
        bytes[18] = 4 << 2;
        assert!(VerifiedShortImport::verify(&bytes[..IMPORT_OBJECT_HDR_LEN + 4]).is_err());
        bytes[18] = 2 << 2; // NameNoPrefix cannot strip the entire name.
        bytes[IMPORT_OBJECT_HDR_LEN] = b'_';
        assert!(VerifiedShortImport::verify(&bytes[..IMPORT_OBJECT_HDR_LEN + 4]).is_err());
        Ok(())
    }

    #[test]
    fn archive_long_name_boundaries_and_padding() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut lib = LinearGuard::new(Vec::<u8>::new(), move |bytes| bytes.drop_with(alloc));
            lib.extend_from_slice(AR_GLOBAL_HEADER);
            write_ar_member(&mut lib, b"//", b"a/\nbb/\n")?;
            let member = lib.len();
            let pad = member - 1;
            assert!(VerifiedCoffLib::verify(&lib[..pad]).is_err());
            lib[pad] = 0;
            assert!(matches!(VerifiedCoffLib::verify(&lib), Err(CoffError::InvalidArchive { .. })));
            lib[pad] = b'\n';
            let obj = build_amd64_coff()?;
            write_ar_member(&mut lib, b"/3", &obj)?;
            let archive = VerifiedCoffLib::verify(&lib).map_err(|_| "GNU long names")?;
            assert!(archive.members().next().ok_or("member")?.name == b"bb");
            for digit in [b'4', b'5', b'6', b'7'] {
                lib[member + 1] = digit;
                assert!(matches!(VerifiedCoffLib::verify(&lib), Err(CoffError::InvalidArchive { .. })));
            }
            lib[member + 1] = b'3';
            lib[pad - 2] = b'x';
            assert!(matches!(VerifiedCoffLib::verify(&lib), Err(CoffError::InvalidArchive { .. })));
            lib[pad - 1] = 0;
            lib[pad - 4] = 0;
            assert!(matches!(VerifiedCoffLib::verify(&lib), Err(CoffError::InvalidArchive { .. })));
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn coff_short_import_and_lib_archive() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            // Build short import for kernel32.dll!ExitProcess (AMD64, Code, Name)
            let mut imp1 = LinearGuard::new(Vec::<u8>::new(), move |bytes| bytes.drop_with(alloc));
            let payload1 = b"ExitProcess\0kernel32.dll\0";
            push_u16(&mut imp1, IMPORT_OBJECT_SIG1);
            push_u16(&mut imp1, IMPORT_OBJECT_SIG2);
            push_u16(&mut imp1, IMPORT_OBJECT_VERSION);
            push_u16(&mut imp1, IMAGE_FILE_MACHINE_AMD64);
            push_u32(&mut imp1, 0);
            push_u32(&mut imp1, u32::try_from(payload1.len()).map_err(|_| "fixture field overflow")?);
            push_u16(&mut imp1, 42); // hint
            // type = Code (0), name_type = Name (1) => (1 << 2) | 0 = 4
            push_u16(&mut imp1, 4);
            imp1.extend_from_slice(payload1);

            let parsed1 = VerifiedShortImport::verify(&imp1).map_err(|_| "short import 1")?;
            assert!(parsed1.machine() == CoffMachine::Amd64);
            assert!(parsed1.import_type() == ImportType::Code);
            assert!(parsed1.name_type() == ImportNameType::Name);
            assert!(parsed1.ordinal_or_hint() == 42);
            assert!(parsed1.symbol_name() == b"ExitProcess");
            assert!(parsed1.dll_name() == b"kernel32.dll");
            assert!(parsed1.resolved_export_name() == Some(&b"ExitProcess"[..]));

            // Build short import with NameUndecorate (ARM64, Data, "_foo@8" -> "foo")
            let mut imp2 = LinearGuard::new(Vec::<u8>::new(), move |bytes| bytes.drop_with(alloc));
            let payload2 = b"_foo@8\0ucrtbase.dll\0";
            push_u16(&mut imp2, IMPORT_OBJECT_SIG1);
            push_u16(&mut imp2, IMPORT_OBJECT_SIG2);
            push_u16(&mut imp2, IMPORT_OBJECT_VERSION);
            push_u16(&mut imp2, IMAGE_FILE_MACHINE_ARM64);
            push_u32(&mut imp2, 0);
            push_u32(&mut imp2, u32::try_from(payload2.len()).map_err(|_| "fixture field overflow")?);
            push_u16(&mut imp2, 7);
            // type = Data (1), name_type = NameUndecorate (3) => (3 << 2) | 1 = 13
            push_u16(&mut imp2, 13);
            imp2.extend_from_slice(payload2);

            let parsed2 = VerifiedShortImport::verify(&imp2).map_err(|_| "short import 2")?;
            assert!(parsed2.machine() == CoffMachine::Arm64);
            assert!(parsed2.import_type() == ImportType::Data);
            assert!(parsed2.resolved_export_name() == Some(&b"foo"[..]));

            // Wrap both + an AMD64 COFF object inside a Windows `.lib` archive with dual `/` index + NUL `//` table.
            let obj = build_amd64_coff()?;
            let mut lib = LinearGuard::new(Vec::<u8>::new(), move |bytes| bytes.drop_with(alloc));
            lib.extend_from_slice(AR_GLOBAL_HEADER);
            write_ar_member(&mut lib, b"/", b"\0\0\0\0")?;
            write_ar_member(&mut lib, b"/", b"\0\0\0\0")?;
            write_ar_member(&mut lib, b"//", b"kernel32_exit_process_import.obj\0")?;
            write_ar_member(&mut lib, b"/0", &imp1)?;
            write_ar_member(&mut lib, b"ucrt.obj/", &imp2)?;
            write_ar_member(&mut lib, b"main.obj/", &obj)?;

            let verified_lib = VerifiedCoffLib::verify(&lib).map_err(|_| "valid .lib archive")?;
            assert!(verified_lib.member_count() == 3);
            let mut members = verified_lib.members();
            let e0 = members.next().ok_or("e0")?;
            assert!(e0.name == b"kernel32_exit_process_import.obj");
            assert!(matches!(e0.member, CoffArchiveMember::ShortImport(_)));
            let e1 = members.next().ok_or("e1")?;
            assert!(e1.name == b"ucrt.obj");
            assert!(matches!(e1.member, CoffArchiveMember::ShortImport(_)));
            let e2 = members.next().ok_or("e2")?;
            assert!(e2.name == b"main.obj");
            assert!(matches!(e2.member, CoffArchiveMember::Object(_)));
            assert!(members.next().is_none());
        }
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn coff_malformed_and_truncated_refusals() -> Result<(), &'static str> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            // Truncated header
            assert!(VerifiedCoff::verify(&[0x64, 0x86]).is_err());

            // Unsupported machine
            let mut bad_machine = [0u8; 20];
            bad_machine[0..2].copy_from_slice(&0x014Cu16.to_le_bytes()); // i386
            assert!(VerifiedCoff::verify(&bad_machine) == Err(CoffError::UnsupportedMachine { machine: 0x014C }));

            // Planted-bug control: truncate valid AMD64 COFF at every prefix boundary -> must fail
            let valid = build_amd64_coff()?;
            assert!(VerifiedCoff::verify(&valid).is_ok());
            for end in 0..valid.len() {
                assert!(VerifiedCoff::verify(&valid[..end]).is_err());
            }

            // Planted-bug control: point a relocation to auxiliary symbol slot 3 -> must fail
            let mut bad_reloc_sym = build_amd64_coff()?;
            let reloc_sym_off = COFF_HEADER_LEN + 2 * COFF_SECTION_HEADER_LEN + 64 + 16 + 4;
            bad_reloc_sym[reloc_sym_off..reloc_sym_off + 4].copy_from_slice(&3u32.to_le_bytes());
            assert!(matches!(VerifiedCoff::verify(&bad_reloc_sym), Err(CoffError::Malformed { .. })));

            // Planted-bug control: invalid relocation type code -> UnsupportedReloc
            let mut bad_reloc_type = build_amd64_coff()?;
            let reloc_type_off = COFF_HEADER_LEN + 2 * COFF_SECTION_HEADER_LEN + 64 + 16 + 8;
            bad_reloc_type[reloc_type_off..reloc_type_off + 2].copy_from_slice(&0x00FEu16.to_le_bytes());
            assert!(
                matches!(
                    VerifiedCoff::verify(&bad_reloc_type),
                    Err(CoffError::UnsupportedReloc { machine: CoffMachine::Amd64, kind: 0x00FE, .. })
                )
            );

            // Planted-bug control: misaligned ARM64 8-byte LDR target -> RelocMisaligned
            let mut insn = 0xF940_0001u32.to_le_bytes();
            let bad_target = RelocTarget {
                va: 0x1_4000_2003, // not 8-byte aligned!
                image_base: 0x1_4000_0000,
                section_index: 1,
                section_offset: 3,
            };
            let rel = CoffReloc {
                virtual_address: 0,
                symbol_index: 0,
                kind: CoffRelocKind::Arm64PageOffset12L,
            };
            assert!(
                apply_relocation(&mut insn, rel, 0x1_4000_1000, bad_target)
                    == Err(CoffError::RelocMisaligned { at: 0 })
            );
        }
        counting.assert_empty();
        Ok(())
    }
}
