//! The one object model both readers fill: what a relocatable object holds that a link needs.
//!
//! Indexes are the file's own, so a relocation or symbol read later points the same way the
//! file does: section `i` is Mach-O's section ordinal `i + 1` (`n_sect`, counted over every
//! `LC_SEGMENT_64` in order) or ELF's section header `i` (index 0, the null header, included);
//! symbol `i` is the file's symbol table entry `i`. Sections the image never holds (debug
//! information, the address-significance table, ELF's structural sections) are kept with
//! [`SectionKind::Skip`] so the indexes stay the file's; their relocations are not read.
//!
//! Positions in errors (`at`) are offsets in the file's bytes unless a variant says otherwise.

use core::ops::Range;

use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith};

use crate::Platform;

/// One relocatable object, borrowing its bytes.
#[blaze::linear]
pub struct Object<'a> {
    pub sections: Vec<Section<'a>>,
    pub symbols: Vec<Symbol<'a>>,
    /// Every relocation of every section that is not [`SectionKind::Skip`], sorted by
    /// (section, offset); no two share a place.
    pub relocs: Vec<Reloc>,
    /// Mach-O `__LD,__compact_unwind` rows, in section then row order; empty on ELF.
    pub unwind: Vec<UnwindRow>,
    /// ELF `SHT_GROUP` COMDAT groups, in section header order; empty on Mach-O.
    pub groups: Vec<Group<'a>>,
}

impl<'a> DropWith<Alloc<'a>> for Object<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.sections.drop_with(alloc);
        self.symbols.drop_with(alloc);
        self.relocs.drop_with(alloc);
        self.unwind.drop_with(alloc);
        self.groups.drop_with_alloc_elems(alloc);
    }
}

/// One section. `segment` is Mach-O's segment name (empty on ELF); `bytes` is the section's
/// contents in the file (empty for zero-fill kinds, whose length is `size`); `relocs` is the
/// section's run in [`Object::relocs`].
pub struct Section<'a> {
    pub segment: &'a [u8],
    pub name: &'a [u8],
    pub kind: SectionKind,
    pub align_log2: u8,
    pub bytes: &'a [u8],
    pub size: u64,
    pub relocs: Range<u32>,
}

/// What a section is to a link. `Other` is an allocated ELF section of a name and type the
/// reader does not classify (`.note.gnu.property`, `.preinit_array`, a named section kept for
/// `__start_`/`__stop_` symbols): the layout decides it and refuses it by its name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SectionKind {
    Code,
    ReadOnly,
    CStrings,
    Data,
    ZeroFill,
    ThreadData,
    ThreadZero,
    ThreadVars,
    InitPointers,
    TermPointers,
    EhFrame,
    CompactUnwind,
    ExceptTable,
    Skip,
    Other,
}

/// One symbol table entry. Names are as the file spells them (Mach-O's C names keep their
/// leading `_`). `hidden`: Mach-O `N_PEXT`, ELF `STV_HIDDEN` or `STV_INTERNAL`.
pub struct Symbol<'a> {
    pub name: &'a [u8],
    pub def: Def,
    pub bind: Bind,
    pub hidden: bool,
}

/// Where a symbol's value is. `In`'s offset is from the start of the section.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Def {
    Undefined,
    Common { size: u64, align_log2: u8 },
    Absolute(u64),
    In { section: u32, offset: u64 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bind {
    Local,
    Global,
    Weak,
    WeakUndefined,
}

/// What a relocation refers to: a symbol, or a section's start (Mach-O's non-extern form; an
/// ELF relocation against an `STT_SECTION` symbol is read as its section, so both formats say
/// "this section plus the addend" the same way).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RelocTo {
    Symbol(u32),
    Section(u32),
}

/// The relocation's computation, named by what it writes (AArch64 ELF ABI's, x86-64 System V
/// psABI's, and Mach-O `ARM64_RELOC_*`'s forms merged where they write the same field the same way).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RelocKind {
    Abs64,
    Abs32,
    Rel32,
    Rel64,
    Delta32 { minus: RelocTo },
    Delta64 { minus: RelocTo },
    Branch26,
    CondBranch19,
    TestBranch14,
    Page21,
    PageOff12 { scale_log2: u8 },
    GotPage21,
    GotPageOff12,
    GotRel32,
    TlvPage21,
    TlvPageOff12,
    TlsDescPage21,
    TlsDescLo12,
    TlsDescAdd,
    TlsDescCall,
    TlsIePage21,
    TlsIeLo12,
    TlsLeHi12,
    TlsLeLo12,
    /// x86-64 `R_X86_64_PLT32`: `L + A - P` (direct `S + A - P` for internal code, PLT stub for imports/words).
    Plt32,
    /// x86-64 `R_X86_64_GOTPCREL` / `GOTPCRELX` / `REX_GOTPCRELX`: `G + GOT + A - P` (cell for addend 0).
    GotPcRel32,
    /// x86-64 `R_X86_64_GOTTPOFF`: initial-exec TLS GOT entry (`G + GOT + A - P`, `R_X86_64_TPOFF64`).
    TlsIePcRel32,
    /// x86-64 `R_X86_64_GOTPC32_TLSDESC`: TLSDESC GOT pair (`G + GOT + A - P`, `R_X86_64_TLSDESC`).
    TlsDescPcRel32,
    /// x86-64 `R_X86_64_TPOFF32`: local-exec TLS (refused in shared objects, matching AArch64 `TlsLe*`).
    TlsLe32,
}

/// One relocation: at `offset` in section `section`, write `kind` of `to` plus `addend`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Reloc {
    pub section: u32,
    pub offset: u32,
    pub kind: RelocKind,
    pub to: RelocTo,
    pub addend: i64,
}

/// A place in a section.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Point {
    pub section: u32,
    pub offset: u64,
}

/// One `__LD,__compact_unwind` row (`struct compact_unwind_entry` of libunwind's
/// `compact_unwind_encoding.h`: function address, length, encoding, personality, LSDA), its
/// pointers read through their relocations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnwindRow {
    pub function: Point,
    pub length: u32,
    pub encoding: u32,
    pub personality: Option<RelocTo>,
    pub lsda: Option<Point>,
}

/// One ELF COMDAT group: its signature (the named symbol's name, or the section's name when the
/// symbol is a section symbol) and its member sections.
#[blaze::linear]
pub struct Group<'a> {
    pub signature: &'a [u8],
    pub sections: Vec<u32>,
}

impl<'a> DropWith<Alloc<'a>> for Group<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.sections.drop_with(alloc);
    }
}

/// Why an object was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadError {
    /// The magic is not the platform's object format.
    WrongFormat { want: Platform },
    /// A read at `at` runs past the end (`u32::MAX` when the offset is itself past 4 GiB).
    Truncated { at: u32 },
    /// A form the reader does not handle, named by `what`, with its value.
    Unsupported { what: &'static str, value: u32, at: u32 },
    /// The bytes break the format's rule named by `what`.
    Malformed { what: &'static str, at: u32 },
    /// The caller's allocator refused.
    Alloc,
}

/// Reads one relocatable object for `platform`: the magic must be the platform's format
/// (Mach-O `MH_MAGIC_64` for macOS, `\x7fELF` for Linux), and the format's reader does the rest.
pub fn read<'a>(platform: Platform, bytes: &'a [u8]) -> Result<Object<'a>, ReadError> using alloc: Alloc<'a> {
    match platform {
        Platform::MacosArm64 => {
            if bytes.get(0..4) != Some(&crate::macho::MAGIC_BYTES[..]) {
                return Err(ReadError::WrongFormat { want: platform });
            }
            crate::macho::read(bytes)
        }
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            if bytes.get(0..4) != Some(&crate::elf::MAGIC_BYTES[..]) {
                return Err(ReadError::WrongFormat { want: platform });
            }
            crate::elf::read_for(platform, bytes)
        }
    }
}

// ---- shared reading helpers (both readers) ----

/// `at` as a 32-bit error position: objects are refused at 4 GiB or more ([`fits`]), so an
/// offset inside one fits; `u32::MAX` stands for an offset read from a field that points past.
pub(crate) fn at32(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}

/// Refuses an object of 4 GiB or more: every offset in the model is 32-bit.
pub(crate) fn fits(bytes: &[u8]) -> Result<(), ReadError> {
    if u32::try_from(bytes.len()).is_err() {
        return Err(ReadError::Malformed { what: "an object of 4 GiB or more (offsets are 32-bit)", at: 0 });
    }
    Ok(())
}

/// `len` bytes at `at`, bounds-checked.
pub(crate) fn slice(bytes: &[u8], at: usize, len: usize) -> Result<&[u8], ReadError> {
    let end = at.checked_add(len).ok_or(ReadError::Truncated { at: at32(at) })?;
    bytes.get(at..end).ok_or(ReadError::Truncated { at: at32(at) })
}

pub(crate) fn u8_at(bytes: &[u8], at: usize) -> Result<u8, ReadError> {
    bytes.get(at).copied().ok_or(ReadError::Truncated { at: at32(at) })
}

pub(crate) fn u16_at(bytes: &[u8], at: usize) -> Result<u16, ReadError> {
    let s = slice(bytes, at, 2)?;
    Ok(u16::from_le_bytes([s[0], s[1]]))
}

pub(crate) fn u32_at(bytes: &[u8], at: usize) -> Result<u32, ReadError> {
    let s = slice(bytes, at, 4)?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

pub(crate) fn u64_at(bytes: &[u8], at: usize) -> Result<u64, ReadError> {
    let s = slice(bytes, at, 8)?;
    Ok(u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
}

/// A file offset or size read from a field, as `usize`; `field_at` is where the field is.
pub(crate) fn index(value: u64, field_at: usize) -> Result<usize, ReadError> {
    usize::try_from(value).map_err(|_| ReadError::Truncated { at: at32(field_at) })
}

/// `a + b * c` for offsets computed from fields, refused as truncated at `field_at` on overflow.
pub(crate) fn offset(a: usize, b: usize, c: usize, field_at: usize) -> Result<usize, ReadError> {
    b.checked_mul(c).and_then(|bc| a.checked_add(bc)).ok_or(ReadError::Truncated { at: at32(field_at) })
}

/// Index only long entries. Repeated or suffix references scan at most one cache line
/// before looking up the next long entry's terminator.
#[blaze::linear]
pub(crate) struct Names<'a> {
    table: &'a [u8],
    terminator: u8,
    ends: Vec<usize>,
}

impl<'a> DropWith<Alloc<'a>> for Names<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.ends.drop_with(alloc);
    }
}

impl<'a> Names<'a> {
    const SHORT: usize = 64;

    pub(crate) fn new(table: &'a [u8], terminator: u8) -> Result<Self, ReadError> using alloc: Alloc<'_> {
        let mut ends = blaze_own::LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
        let mut start = 0;
        for (i, &byte) in table.iter().enumerate() {
            if byte == terminator {
                if i - start >= Self::SHORT {
                    push(&mut ends, i)?;
                }
                start = i + 1;
            }
        }
        Ok(Self { table, terminator, ends: blaze_own::LinearGuard::dismiss(ends) })
    }

    pub(crate) fn at(&self, offset: usize, at: usize) -> Result<&'a [u8], ReadError> {
        let rest = self.table.get(offset..).ok_or(ReadError::Malformed { what: "a name's offset is outside its string table", at: at32(at) })?;
        if let Some(len) = rest.iter().take(Self::SHORT).position(|&b| b == self.terminator) {
            return Ok(&rest[..len]);
        }
        let i = self.ends.partition_point(|&end| end < offset);
        let end = *self.ends.get(i).ok_or(ReadError::Malformed { what: "a name runs past the end of its string table", at: at32(at) })?;
        Ok(&self.table[offset..end])
    }
}

pub(crate) fn push<T>(into: &mut Vec<T>, value: T) -> Result<(), ReadError> using alloc: Alloc<'_> {
    into.try_push(value).map_err(|_| ReadError::Alloc)
}

/// Bytes occupied by the field, or the instruction for a TLS call marker.
pub(crate) fn width(kind: RelocKind, platform: Platform) -> usize {
    match kind {
        RelocKind::TlsDescCall if platform.is_x86_64() => 2, // call *(%rax)
        RelocKind::Abs64 | RelocKind::Rel64 | RelocKind::Delta64 { .. } => 8,
        RelocKind::Abs32 | RelocKind::Rel32 | RelocKind::Delta32 { .. }
        | RelocKind::Branch26 | RelocKind::CondBranch19 | RelocKind::TestBranch14
        | RelocKind::Page21 | RelocKind::PageOff12 { .. }
        | RelocKind::GotPage21 | RelocKind::GotPageOff12 | RelocKind::GotRel32
        | RelocKind::TlvPage21 | RelocKind::TlvPageOff12
        | RelocKind::TlsDescPage21 | RelocKind::TlsDescLo12 | RelocKind::TlsDescAdd | RelocKind::TlsDescCall
        | RelocKind::TlsIePage21 | RelocKind::TlsIeLo12 | RelocKind::TlsLeHi12 | RelocKind::TlsLeLo12
        | RelocKind::Plt32 | RelocKind::GotPcRel32 | RelocKind::TlsIePcRel32 | RelocKind::TlsDescPcRel32 | RelocKind::TlsLe32 => 4,
    }
}

/// Sorts the relocations by (section, offset), refuses overlapping writes, and gives each section
/// its run. `Malformed`'s `at` here is the place's offset in its section.
pub(crate) fn finish_relocs(relocs: &mut [Reloc], sections: &mut [Section<'_>], platform: Platform) -> Result<(), ReadError> {
    if u32::try_from(relocs.len()).is_err() {
        return Err(ReadError::Malformed { what: "more than 2^32 relocations", at: 0 });
    }
    relocs.sort_unstable_by_key(|r| (r.section, r.offset));
    for pair in relocs.windows(2) {
        if pair[0].section == pair[1].section && pair[0].offset == pair[1].offset {
            return Err(ReadError::Malformed { what: "two relocations at one place of a section", at: pair[1].offset });
        }
        if pair[0].section == pair[1].section && ((pair[1].offset - pair[0].offset) as usize) < width(pair[0].kind, platform) {
            return Err(ReadError::Malformed { what: "overlapping relocation fields", at: pair[1].offset });
        }
    }
    let mut next = 0usize;
    for (number, section) in sections.iter_mut().enumerate() {
        let start = next;
        while next < relocs.len() && relocs[next].section as usize == number {
            next += 1;
        }
        // Both fit: the count was checked above.
        section.relocs = at32(start)..at32(next);
    }
    if next != relocs.len() {
        return Err(ReadError::Malformed { what: "a relocation names a section past the last", at: relocs[next].offset });
    }
    Ok(())
}

/// Checks a relocation's place lies inside its section.
pub(crate) fn place_fits(offset: u64, kind: RelocKind, size: u64, at: usize, platform: Platform) -> Result<u32, ReadError> {
    let end = offset.checked_add(width(kind, platform) as u64);
    match (u32::try_from(offset), end) {
        (Ok(offset), Some(end)) if end <= size => Ok(offset),
        (Ok(_) | Err(_), Some(_) | None) => Err(ReadError::Malformed { what: "a relocation's place is outside its section", at: at32(at) }),
    }
}
