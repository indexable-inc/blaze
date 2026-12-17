//! Layout and relocation of a resolved [`Plan`] into one [`Image`] at image-relative addresses
//! (NATIVE.md 3.4 and 3.6; M6, M7). Sans-IO: objects in, one image out, in the allocator the
//! caller names; nothing of a map's order reaches the image (every table is sorted by a key of
//! the inputs, or in pull order).
//!
//! The order of the image (see [`crate::image`] for what each region holds): Text (code, then a
//! 12-byte stub per Rust word or import a branch reaches, then far-branch veneers), Const,
//! EhFrame, UnwindInfo, then on a new page Got, Data (the descriptor first), Words, Inits,
//! ThreadVars, ThreadData, ThreadZero, Zero. Sections keep (pull order, section order) within
//! each name group or initializer priority. A weak or common loser keeps its bytes while its
//! name points at the winner (as lld). The sections of a losing COMDAT group are not laid.
//!
//! Every PC-relative relocation inside the image is resolved here, with the ranges of the
//! Arm Architecture Reference Manual (A64 "B", "BL": imm26, +-128 MiB; "B.cond", "CBZ": imm19,
//! +-1 MiB; "TBZ": imm14, +-32 KiB; "ADRP": imm21 pages, +-4 GiB). A `Branch26` out of range
//! goes through a veneer (`adrp x16; add x16; br x16`, one per target, as lld's thunks), any
//! other out-of-range field is refused `OutOfRange`. What only the loader can know (the image's
//! base, an import's address, a Rust word) is a [`Fixup`]; ELF thread-local GOT entries are
//! [`TlsReloc`]s.
//!
//! Supply the plan produced by resolve::plan for these inputs. Layout checks object, input
//! and section indices before using them.

use blaze_code::a64::{BR_X16, B_COND, B_OR_BL, CB, adrp_to, lo12};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, swap_linear};

use crate::Platform;
use crate::descriptor::{Descriptor, MAGIC as DESCRIPTOR_MAGIC, NAME_ROW_LEN, POINTER_ROW_LEN};
use crate::image::{Addr56, DESCRIPTOR_LEN, EhPointer, FixTo, Fixup, Frame, Image, Import, Placed, Region, TlsReloc, descriptor_name};
use crate::object::{Bind, Def, Reloc, RelocKind, RelocTo, SectionKind};
use crate::resolve::{Input, Origin, Plan, Resolution};
use crate::synthetic::NonsharedStub;
use crate::unwind::{self, Row, UnwindInfoError};

/// The version of what `lay` produces for an unchanged plan (region order, stubs, the
/// descriptor, the unwind index's form). The program's native library record (NATIVE.md 3.1,
/// W7) folds it into its key; bump it with any change to an image's bytes. 2: the linker's own
/// names (synthetic.rs) are laid in the image (a pointer to `___dso_handle` was an import).
/// 3: Linux ELF images synthesize DSO-bound glibc `libc_nonshared.a` stubs (`pthread_atfork`,
/// `atexit`, `at_quick_exit`, `__stack_chk_fail_local`) using the image's own `__dso_handle`.
/// 4: ELF `__start_<sec>`/`__stop_<sec>` and Mach-O `section$start$`/`section$end$` section
/// boundary symbols (including 0-element empty synthesis) and contiguous `(segment, name)`
/// section grouping across objects.
/// 5: ELF initializer sections follow numeric priority across objects.
/// 6: invalidate images that accepted misaligned branches or truncated unwind records.
/// 7: invalidate images with overlapping relocations, invalid TLS offsets or split EH fields.
/// 8: invalidate images with wrapped addends or invalid instruction relocations.
/// 9: invalidate images with a second definition of the descriptor export.
/// 10: ELF common precedence, flag-based TLS placement and packed Mach-O TLV descriptors.
pub const LAYOUT_VERSION: u32 = 10;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Layout { pub page: u64, pub header_reserve: u64 } // macOS arm64: 0x4000; Linux arm64: 0x10000; Linux x86-64: 0x1000

impl Layout {
    pub const MACOS_ARM64: Layout = Layout { page: 0x4000, header_reserve: 0x4000 };
    pub const LINUX_ARM64: Layout = Layout { page: 0x1_0000, header_reserve: 0x1_0000 };
    pub const LINUX_X86_64: Layout = Layout { page: 0x1000, header_reserve: 0x1000 };

    /// The platform a layout is for: the pairs NATIVE.md W3 fixes, nothing else.
    pub fn platform(self) -> Option<Platform> {
        if self == Layout::MACOS_ARM64 {
            Some(Platform::MacosArm64)
        } else if self == Layout::LINUX_ARM64 {
            Some(Platform::LinuxArm64)
        } else if self == Layout::LINUX_X86_64 {
            Some(Platform::LinuxX86_64)
        } else {
            None
        }
    }
}

/// Why `lay` refused. Beyond NATIVE.md W3's list (kept verbatim): `Unplaced` (a reference to
/// a name the plan does not resolve, a local symbol with no place, or a section the layout did
/// not lay: a dropped COMDAT section, a skipped one), and `UnknownLayout` (a `Layout` that is
/// neither platform's pair, since `lay` takes the platform from it).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LayoutError<'a> {
    /// An alignment, image extent or table field exceeds its representation.
    Overflow,
    /// A layout field cannot be represented in its destination integer type.
    Integer { what: &'static str, cause: core::num::TryFromIntError },
    Section { from: Origin<'a>, segment: &'a [u8], name: &'a [u8] },     // SectionKind::Other
    TermFunctions { from: Origin<'a> }, TlsLocalExec { from: Origin<'a> },
    RustDirectAddress { name: &'a [u8], from: Origin<'a> },
    /// A field that cannot hold its target, every part named ([`Far`]).
    OutOfRange(Far<'a>),
    /// A name the linker defines (synthetic.rs) that has no address in this image ([`Unmade`]).
    Linker(Unmade<'a>),
    Unwind { from: Origin<'a>, why: &'static str },
    Alloc(AllocFailure),
    Unplaced { name: &'a [u8], from: Origin<'a> },
    UnknownLayout { page: u64, header_reserve: u64 },
    /// The descriptor reserved `counted` pointer rows (the relocations whose target is a Rust
    /// word) and relocation made `found` `FixTo::Word` fixups: the count's test and `apply`'s
    /// disagree (BNL2, descriptor.rs).
    PointerRows { counted: u32, found: u32 },
    /// The second pass wrote `what` at `written` bytes where the first pass measured `measured`
    /// and placed what follows by it (the unwind index: `unwind_len` from stand-in rows, then
    /// `unwind_info` from the real ones): a bug of this file's, refused in every build.
    Remeasured { what: &'static str, measured: u64, written: u64 },
}

/// A relocation whose field cannot hold its target (rule 19): its kind, the member and section
/// it is in, its offset there, the name it targets as its object spells it, and why the field
/// cannot reach it ([`Reach`]). A field the layout writes itself (a stub, a veneer, a thread
/// local's GOT entry) has no member: `member` and `section` are the layout's words for it.
/// Its `Debug` is its words: the image's caller prints the refusal's chain by `Debug`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Far<'a> {
    pub kind: RelocKind,
    pub from: Origin<'a>,
    pub member: &'a [u8],
    pub segment: &'a [u8],
    pub section: &'a [u8],
    pub offset: u32,
    /// The targeted symbol's name, a section's name for a section-relative relocation; empty
    /// when the relocation is the layout's own.
    pub symbol: &'a [u8],
    pub reach: Reach,
}

/// Why a field cannot hold its target.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reach {
    /// Both ends are image-relative addresses, too far apart for the field (or, for a branch,
    /// not 4-byte aligned).
    Distance { place: u64, to: u64 },
    /// The ADRP encoder rejected the instruction or its displacement.
    Adrp(blaze_code::a64::OutOfReach),
    /// An add or load's low 12 bits of `to` are not a multiple of its access size.
    Misaligned { to: u64, scale_log2: u8 },
    /// The name is defined by no object of the image, so it is an import, whose address only
    /// the loader knows: only a GOT load or a branch through a stub reaches one, never a
    /// direct page, offset or 32-bit reference, nor a branch with an addend. A direct one
    /// means its object was compiled for a definition inside the same image (a hidden name):
    /// the member or archive that defines it is not in the link.
    Import,
    /// The name is an absolute symbol of this value: not a place of the image.
    Absolute(u64),
    /// The target is a place the layout did not lay (a dropped piece, a section not laid).
    NotLaid,
    /// A branch to a place that is not code.
    NotCode,
    /// The stub, veneer or GOT cell the layout counted for it was not made: the layout's own
    /// counting and its relocation disagree (a bug of this file's).
    NoCell,
    /// A 32-bit absolute field: it cannot hold a position-independent image's addresses.
    Abs32,
    /// A thread-local whose definition is outside the image: its GOT entry holds an offset in
    /// this image's template, which has none for it.
    ThreadLocalOutside,
    /// A 64-bit pointer's target `to` (the name's image address plus `addend`, the relocation's
    /// in-place value as read, wrapped) is no place a rebase names: below its top byte (a tag
    /// the rebase carries in `high8`, as non-unique RTTI's bit 63; never in a GOT entry) it is
    /// past the image's end `end`, so the addend is unexplained, and refused (rule 3).
    Rebase { to: u64, addend: i64, end: u64 },
}

impl core::fmt::Display for Reach {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Reach::Distance { place, to } => write!(f, "the place {place:#x} and its target {to:#x} are too far apart for the field (or misaligned)"),
            Reach::Adrp(error) => core::fmt::Display::fmt(error, f),
            Reach::Misaligned { to, scale_log2 } => write!(f, "the target {to:#x}'s low 12 bits cannot encode an access of size 2^{scale_log2}"),
            Reach::Import => f.write_str(
                "no object of the image defines the name, so it is an import, which only a GOT load or a branch through a stub reaches; this direct reference was compiled for a definition inside the image (a hidden name): the member or archive defining it is not in the link",
            ),
            Reach::Absolute(value) => write!(f, "the name is an absolute symbol ({value:#x}), not a place of the image"),
            Reach::NotLaid => f.write_str("the target is a place the layout did not lay (a dropped piece or section)"),
            Reach::NotCode => f.write_str("the branch's target is not code"),
            Reach::NoCell => f.write_str("the stub, veneer or GOT cell the layout counted for it was not made (blaze-native layout.rs's own bug)"),
            Reach::Abs32 => f.write_str("a 32-bit absolute field cannot hold a position-independent image's address"),
            Reach::ThreadLocalOutside => f.write_str("a thread-local defined outside the image: its GOT entry has no offset in this image's template"),
            Reach::Rebase { to, addend, end } => write!(
                f,
                "the pointer's target {to:#x} (its in-place addend {addend:#x}) is, below its top byte (the only tag a rebase carries), past the image's end {end:#x}: no place a rebase names"
            ),
        }
    }
}

/// A linker-defined name (synthetic.rs) a relocation of `from` reaches, which this image cannot
/// give an address (rule 19: the name, the input, and why). Its `Debug` is its words.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Unmade<'a> {
    pub name: &'a [u8],
    pub from: Origin<'a>,
    pub why: NoAddress<'a>,
}

/// Why a linker-defined name has no address here.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NoAddress<'a> {
    /// The header of an image of another kind (`kind`: "an executable", "a bundle"): this image
    /// is a dylib, whose header is `__mh_dylib_header` (and `___dso_handle`).
    OtherKind { kind: &'static str },
    /// No laid section of the image is `segment,section` (lld would make an empty one; a
    /// boundary of nothing is refused here, rule 3).
    NoSection,
    /// The image's sections named `segment,section` are not one run: the section `other_segment,
    /// other_section` lies between them, so no `[start, end)` holds exactly them.
    Split { other_segment: &'a [u8], other_section: &'a [u8] },
    /// The written dylib has no such segment (native_dylib.rs: `__TEXT`, `__DATA_CONST` when
    /// the GOT is not empty, `__DATA`).
    NoSegment,
    /// The table names a linker name of another platform's images.
    Platform,
}

impl core::fmt::Display for Unmade<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "`{}`, a name the linker defines, referenced by `{}` of `{}`: ", Text(self.name), self.from.file, self.from.package)?;
        match self.why {
            NoAddress::OtherKind { kind } => write!(f, "it is the header of {kind}, and this image is a dylib (its header is `__mh_dylib_header`)")?,
            NoAddress::NoSection => f.write_str("no section of that name is laid in the image")?,
            NoAddress::Split { other_segment, other_section } => {
                write!(f, "the image's sections of that name are not one run: `{},{}` lies between them", Text(other_segment), Text(other_section))?
            }
            NoAddress::NoSegment => f.write_str("the written dylib has no such segment (its segments: `__TEXT`, `__DATA_CONST` when it has a GOT, `__DATA`)")?,
            NoAddress::Platform => f.write_str("it is not a linker name of this image's platform")?,
        }
        f.write_str(" (blaze-native layout.rs `linker_at`, synthetic.rs, rule 19)")
    }
}

impl core::fmt::Debug for Unmade<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(self, f)
    }
}

/// Bytes as text where they are UTF-8, else as a byte list.
struct Text<'b>(&'b [u8]);

impl core::fmt::Display for Text<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match core::str::from_utf8(self.0) {
            Ok(text) => f.write_str(text),
            Err(_) => write!(f, "{:?}", self.0),
        }
    }
}

impl core::fmt::Display for Far<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "the {:?} relocation at offset {} of section {},{} of `{}` (`{}` of `{}`), to `{}`: {} (blaze-native layout.rs `lay`, rule 19)",
            self.kind,
            self.offset,
            Text(self.segment),
            Text(self.section),
            Text(self.member),
            self.from.file,
            self.from.package,
            Text(self.symbol),
            self.reach,
        )
    }
}

impl core::fmt::Debug for Far<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(self, f)
    }
}

/// An allocation the caller's allocator refused.
impl From<AllocFailure> for LayoutError<'_> {
    fn from(error: AllocFailure) -> Self {
        LayoutError::Alloc(error)
    }
}

fn push<T>(v: &mut Vec<T>, value: T) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    v.try_push(value).map_err(|e| e.why)
}

#[blaze::pure]
fn index32<'a>(i: usize) -> Result<u32, LayoutError<'a>> {
    u32::try_from(i).map_err(|cause| LayoutError::Integer { what: "32-bit index", cause })
}

#[blaze::pure]
fn slot<'a>(i: u32) -> Result<usize, LayoutError<'a>> {
    usize::try_from(i).map_err(|cause| LayoutError::Integer { what: "host slot index", cause })
}

#[blaze::pure]
fn index64<'a>(i: usize) -> Result<u64, LayoutError<'a>> {
    u64::try_from(i).map_err(|cause| LayoutError::Integer { what: "64-bit index", cause })
}

#[blaze::pure]
fn row_at<'a>(base: u64, stride: u64, index: usize) -> Result<u64, LayoutError<'a>> {
    let offset = stride.checked_mul(index64(index)?).ok_or(LayoutError::Overflow)?;
    base.checked_add(offset).ok_or(LayoutError::Overflow)
}

fn sort_unique<T: Copy + Ord>(values: &mut Vec<T>) {
    values.sort_unstable();
    values.dedup();
}

const REGIONS: [Region; 12] = [
    Region::Text, Region::Const, Region::EhFrame, Region::UnwindInfo, Region::Got, Region::Data,
    Region::Words, Region::Inits, Region::ThreadVars, Region::ThreadData, Region::ThreadZero, Region::Zero,
];

fn ri(region: Region) -> usize {
    match region {
        Region::Text => 0,
        Region::Const => 1,
        Region::EhFrame => 2,
        Region::UnwindInfo => 3,
        Region::Got => 4,
        Region::Data => 5,
        Region::Words => 6,
        Region::Inits => 7,
        Region::ThreadVars => 8,
        Region::ThreadData => 9,
        Region::ThreadZero => 10,
        Region::Zero => 11,
    }
}

/// ELF `.init_array.<N>` priorities are unsigned decimal integers in `0..=65535`.
/// Mach-O identifies initializers by section type (`S_MOD_INIT_FUNC_POINTERS`) and preserves
/// strict link order regardless of section name.
fn elf_init_array_priority(platform: Platform, name: &[u8]) -> Option<u32> {
    let digits = match platform {
        Platform::LinuxArm64 | Platform::LinuxX86_64 => name.strip_prefix(b".init_array.")?,
        Platform::MacosArm64 => return None,
    };
    if digits.is_empty() {
        return None;
    }
    let mut priority = 0u16;
    for &digit in digits {
        if !digit.is_ascii_digit() {
            return None;
        }
        priority = priority.checked_mul(10)?.checked_add(u16::from(digit - b'0'))?;
    }
    Some(u32::from(priority))
}

#[blaze::pure]
fn align<'a>(at: u64, log2: u8) -> Result<u64, LayoutError<'a>> {
    let mask = 1u64.checked_shl(u32::from(log2)).ok_or(LayoutError::Overflow)? - 1;
    Ok(at.checked_add(mask).ok_or(LayoutError::Overflow)? & !mask)
}

/// What becomes of one section.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Class { Lay(Region), EhFrame, Skip, Dropped }

const NOT_PLACED: u64 = u64::MAX;

#[derive(Clone, Copy)]
struct Sec { class: Class, at: u64 }

/// A reference's target, before any address is known: an ordered key, so GOT cells and stubs
/// are numbered by the inputs, not by the order something met them.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum Target {
    Place { object: u32, section: u32, offset: i64 },
    Common { entry: u32, offset: i64 },
    Absolute(u64),
    Rust { word: u32 },
    Import { index: u32, addend: i64 },
    /// A name the linker defines (synthetic.rs), by its entry in `Plan::names`: its address is
    /// read from the laid image ([`Lay::linker_at`]).
    Linker { entry: u32, offset: i64 },
    /// A Linux glibc `libc_nonshared.a` stub synthesized into `Region::Text`.
    Nonshared { stub: NonsharedStub, offset: i64 },
}

/// A GOT entry: a pointer cell, an ELF TLS descriptor pair, an ELF initial-exec offset cell,
/// or this image's `__dso_handle` pointer cell (rebased to address 0).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Cell { Plain(Target), TlsDesc(Target), TlsIe(Target), DsoHandle }

impl Cell {
    fn len(self) -> u64 {
        match self {
            Cell::TlsDesc(_) => 16,
            Cell::Plain(_) | Cell::TlsIe(_) | Cell::DsoHandle => 8,
        }
    }
}

/// One record of an `__eh_frame`/`.eh_frame` section in the merged region: `out` is its
/// offset in the region (a duplicate CIE's is its kept twin's; a dropped FDE's is `DROPPED`).
#[derive(Clone, Copy)]
struct Piece { object: u32, section: u32, start: u32, len: u32, out: u32, primary: bool, cie: bool }

const DROPPED: u32 = u32::MAX;

/// An FDE's function, where the FDE went, and the length it covers.
#[derive(Clone, Copy)]
struct Fde { function: Target, out: u32, range: u32 }

const STUB_LEN: u64 = 12;
const UNWIND_ARM64_MODE_MASK: u32 = 0x0F00_0000;
const UNWIND_ARM64_MODE_DWARF: u32 = 0x0300_0000;
const DWARF_OFFSET_MASK: u32 = 0x00FF_FFFF;
/// dyld's TLV thunk every Mach-O `__thread_vars` descriptor starts with.
const TLV_BOOTSTRAP: &[u8] = b"__tlv_bootstrap";
/// A Mach-O `__thread_vars` descriptor: thunk, key, offset (`struct TLVDescriptor`).
const TLV_DESCRIPTOR_LEN: u32 = 24;

const X16_ADRP: u32 = 0x9000_0010; // adrp x16, 0
const X16_LDR: u32 = 0xF940_0210; // ldr x16, [x16, #0]
const X16_ADD: u32 = 0x9100_0210; // add x16, x16, #0
const ADRP_X1: u32 = 0x9000_0001; // adrp x1, 0
const ADRP_X2: u32 = 0x9000_0002; // adrp x2, 0
const ADRP_X3: u32 = 0x9000_0003; // adrp x3, 0
const LDR_X1: u32 = 0xF940_0021; // ldr x1, [x1, #0]
const LDR_X2: u32 = 0xF940_0042; // ldr x2, [x2, #0]
const LDR_X3: u32 = 0xF940_0063; // ldr x3, [x3, #0]
const MOVZ_X1_0: u32 = 0xD280_0001; // mov x1, #0

/// The page (ADRP) or low-12 (ADD, LDR/STR) field of a `kind` relocation at `place` reaching
/// `to`, written into `insn`, or why it cannot hold it. A kind with no such field is never
/// asked (`apply` matches each to its own arm): it is refused as the layout's own bug.
fn page_field(kind: RelocKind, insn: u32, place: u64, to: u64) -> Result<u32, Reach> {
    if place & 3 != 0 {
        return Err(Reach::Distance { place, to });
    }
    let scale_log2 = match kind {
        RelocKind::Page21 | RelocKind::GotPage21 | RelocKind::TlvPage21 | RelocKind::TlsDescPage21 | RelocKind::TlsIePage21 => {
            return adrp_to(insn, place, to).map_err(Reach::Adrp);
        }
        RelocKind::PageOff12 { scale_log2 } => scale_log2,
        RelocKind::GotPageOff12 | RelocKind::TlvPageOff12 | RelocKind::TlsDescLo12 | RelocKind::TlsIeLo12 => 3,
        RelocKind::TlsDescAdd => 0,
        RelocKind::Abs64
        | RelocKind::Abs32
        | RelocKind::Rel32
        | RelocKind::Rel64
        | RelocKind::Delta32 { .. }
        | RelocKind::Delta64 { .. }
        | RelocKind::Branch26
        | RelocKind::CondBranch19
        | RelocKind::TestBranch14
        | RelocKind::GotRel32
        | RelocKind::TlsDescCall
        | RelocKind::TlsLeHi12
        | RelocKind::TlsLeLo12
        | RelocKind::Plt32
        | RelocKind::GotPcRel32
        | RelocKind::TlsIePcRel32
        | RelocKind::TlsDescPcRel32
        | RelocKind::TlsLe32 => return Err(Reach::NoCell),
    };
    if scale_log2 > 4 {
        return Err(Reach::Misaligned { to, scale_log2 });
    }
    lo12(insn, to, scale_log2).ok_or(Reach::Misaligned { to, scale_log2 })
}

/// Why a target with no image address cannot be reached by a direct field.
fn unreached(t: Target) -> Reach {
    match t {
        Target::Import { .. } => Reach::Import,
        Target::Absolute(value) => Reach::Absolute(value),
        Target::Rust { .. } => Reach::NoCell,
        // A linker name's refusal is its own (`Lay::reached` gives `linker_at`'s).
        Target::Place { .. } | Target::Common { .. } | Target::Linker { .. } | Target::Nonshared { .. } => Reach::NotLaid,
    }
}


/// Computes `to + addend - place` as a signed 32-bit PC-relative displacement (`u32` bits).
fn pc_rel32(place: u64, to: u64, addend: i64) -> Option<u32> {
    let delta = i128::from(to) + i128::from(addend) - i128::from(place);
    i32::try_from(delta).ok().map(|value| u32::from_ne_bytes(value.to_ne_bytes()))
}

/// A branch's word offset into a field of `bits` at bit `shift`.
fn branch(insn: u32, place: u64, to: u64, bits: u32, shift: u32) -> Option<u32> {
    if bits == 0 || bits.checked_add(shift)? > 32 {
        return None;
    }
    let d = i128::from(to) - i128::from(place);
    let reach = 1i128.checked_shl(bits.checked_add(1)?)?;
    if d & 3 != 0 || !(-reach..reach).contains(&d) {
        return None;
    }
    let mask = 1u32.checked_shl(bits)? - 1;
    let words = u32::from_ne_bytes(i32::try_from(d >> 2).ok()?.to_ne_bytes());
    Some((insn & !mask.checked_shl(shift)?) | (words & mask).checked_shl(shift)?)
}

fn write_bytes(bytes: &mut [u8], at: usize, data: &[u8]) -> Option<()> {
    let dst = bytes.get_mut(at..at.checked_add(data.len())?)?;
    for (byte, &source) in dst.iter_mut().zip(data) {
        *byte = source;
    }
    Some(())
}

fn rd32(b: &[u8], at: usize) -> Option<u32> {
    let s = b.get(at..at.checked_add(4)?)?;
    Some(u32::from_le_bytes(s.try_into().ok()?))
}

fn rd64(b: &[u8], at: usize) -> Option<u64> {
    let s = b.get(at..at.checked_add(8)?)?;
    Some(u64::from_le_bytes(s.try_into().ok()?))
}

fn unwind_why(e: UnwindInfoError) -> &'static str {
    match e {
        UnwindInfoError::TooManyPersonalities { .. } => "more than three personality functions (UNWIND_PERSONALITY_MASK holds a 2-bit index)",
        UnwindInfoError::Unsorted { .. } => "two unwind rows overlap or start at one address, or an address is past 4 GiB",
        UnwindInfoError::BadFde { .. } => "a record of the merged .eh_frame the .eh_frame_hdr writer cannot read",
    }
}

struct SectionRun<'a> {
    key: (&'a [u8], &'a [u8]),
    lo: u64,
    hi: u64,
    split: Option<NoAddress<'a>>,
}

#[blaze::linear]
struct Lay<'p, 'a> {
    plan: &'p Plan<'a>,
    inputs: &'p [Input<'a>],
    image: &'p mut Image<'a>,
    first: Vec<u32>,
    secs: Vec<Sec>,
    eh: Vec<u8>,
    pieces: Vec<Piece>,
    fdes: Vec<Fde>,
    stubs: Vec<Target>,
    nonshared: Vec<(NonsharedStub, Target)>,
    cells: Vec<Cell>,
    cell_at: Vec<u64>,
    veneers: Vec<u64>,
    commons: Vec<(u32, u64)>,
    section_runs: Vec<SectionRun<'a>>,
    /// (at, len, align_log2) per region, in `REGIONS` order.
    regions: [(u64, u64, u8); 12],
    stubs_at: u64,
    nonshared_at: u64,
    veneers_at: u64,
    words_at: u64,
    tls_start: u64,
}

impl<'a> DropWith<Alloc<'a>> for Lay<'_, '_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.first.drop_with(alloc);
        self.secs.drop_with(alloc);
        self.eh.drop_with(alloc);
        self.pieces.drop_with(alloc);
        self.fdes.drop_with(alloc);
        self.stubs.drop_with(alloc);
        self.nonshared.drop_with(alloc);
        self.cells.drop_with(alloc);
        self.cell_at.drop_with(alloc);
        self.veneers.drop_with(alloc);
        self.commons.drop_with(alloc);
        self.section_runs.drop_with(alloc);
    }
}

const NONSHARED_ORIGIN: Origin<'static> = Origin { package: "libc_nonshared", file: "libc_nonshared.a" };

impl<'p, 'a> Lay<'p, 'a> {
    fn origin(&self, o: u32) -> Result<Origin<'a>, LayoutError<'a>> {
        // A synthetic libc_nonshared stub can be the only code in an image.
        // classify verifies every real object's input before later passes run.
        if self.plan.objects.is_empty() {
            return Ok(NONSHARED_ORIGIN);
        }
        let pulled = self.plan.objects.get(slot(o)?).ok_or(LayoutError::Overflow)?;
        Ok(self.inputs.get(slot(pulled.input)?).ok_or(LayoutError::Overflow)?.from)
    }

    fn far_nonshared(&self, what: &'static [u8], reach: Reach) -> LayoutError<'a> {
        LayoutError::OutOfRange(Far { kind: RelocKind::Page21, from: NONSHARED_ORIGIN, member: what, segment: b"", section: b"", offset: 0, symbol: b"", reach })
    }

    fn nonshared_addr(&self, stub: NonsharedStub) -> Option<u64> {
        let mut off = 0u64;
        for &(s, _) in self.nonshared.iter() {
            if s == stub {
                return self.nonshared_at.checked_add(off);
            }
            off = off.checked_add(s.len_for(self.image.platform))?;
        }
        None
    }

    /// Resolves a synthesized `NonsharedStub`'s backing symbol (`__register_atfork`, `__cxa_atexit`,
    /// `__cxa_at_quick_exit`, `__stack_chk_fail`) from `Plan::names`, honoring pulled C object
    /// definitions, Rust `#[no_mangle]` exports (`Plan::words`), and dynamic imports alike.
    fn nonshared_backing(&self, stub: NonsharedStub) -> Result<Target, LayoutError<'a>> {
        let backing = stub.backing();
        let unplaced = || LayoutError::Unplaced { name: backing, from: NONSHARED_ORIGIN };
        let Ok(k) = self.plan.names.binary_search_by(|(n, _)| n.cmp(&backing)) else {
            return Err(unplaced());
        };
        let entry = index32(k)?;
        let Some(&(_, res)) = self.plan.names.get(k) else {
            return Err(unplaced());
        };
        match res {
            Resolution::Defined { object, symbol } => {
                let pulled = self.plan.objects.get(slot(object)?).ok_or_else(unplaced)?;
                let def = pulled.object.symbols.get(slot(symbol)?).ok_or_else(unplaced)?.def;
                Self::def_target(object, def, 0)?.ok_or_else(unplaced)
            }
            Resolution::Common { .. } => Ok(Target::Common { entry, offset: 0 }),
            Resolution::Rust { word } => Ok(Target::Rust { word }),
            Resolution::Import { index, .. } => Ok(Target::Import { index, addend: 0 }),
            Resolution::Linker => Ok(Target::Linker { entry, offset: 0 }),
            Resolution::Nonshared { stub: inner } => Ok(Target::Nonshared { stub: inner, offset: 0 }),
        }
    }

    /// The refusal of relocation `r` of section (o, s): its member, section and target named.
    fn far(&self, o: u32, s: u32, r: &Reloc, reach: Reach) -> LayoutError<'a> {
        let (Ok(object), Ok(section_index), Ok(from)) = (slot(o), slot(s), self.origin(o)) else {
            return LayoutError::Overflow;
        };
        let Some(pulled) = self.plan.objects.get(object) else { return LayoutError::Overflow };
        let obj = &pulled.object;
        let none: &'a [u8] = &[];
        let (segment, section) = obj.sections.get(section_index).map_or((none, none), |x| (x.segment, x.name));
        let symbol = match r.to {
            RelocTo::Symbol(i) => usize::try_from(i).ok().and_then(|i| obj.symbols.get(i)).map_or(none, |x| x.name),
            RelocTo::Section(t) => usize::try_from(t).ok().and_then(|t| obj.sections.get(t)).map_or(none, |x| x.name),
        };
        LayoutError::OutOfRange(Far { kind: r.kind, from, member: pulled.name, segment, section, offset: r.offset, symbol, reach })
    }

    /// The refusal of a field the layout writes itself (`what`: a stub, a veneer, a GOT entry).
    fn far_own(&self, kind: RelocKind, what: &'static [u8], reach: Reach) -> LayoutError<'a> {
        let Ok(from) = self.origin(0) else { return LayoutError::Overflow };
        LayoutError::OutOfRange(Far { kind, from, member: what, segment: b"", section: b"", offset: 0, symbol: b"", reach })
    }

    fn sec_index(&self, o: u32, s: u32) -> Option<usize> {
        let object = usize::try_from(o).ok()?;
        let i = usize::try_from(self.first.get(object)?.checked_add(s)?).ok()?;
        if let Some(&end) = self.first.get(object.checked_add(1)?) {
            if i >= usize::try_from(end).ok()? {
                return None;
            }
        }
        Some(i)
    }

    fn sec(&self, o: u32, s: u32) -> Option<Sec> {
        self.secs.get(self.sec_index(o, s)?).copied()
    }

    fn sec_mut(&mut self, o: u32, s: u32) -> Result<&mut Sec, LayoutError<'a>> {
        let i = self.sec_index(o, s).ok_or(LayoutError::Overflow)?;
        self.secs.get_mut(i).ok_or(LayoutError::Overflow)
    }

    /// Each section's class (NATIVE.md W3's region order; `Other` and term functions refused).
    fn classify(&mut self) -> Result<(), LayoutError<'a>> using alloc: Alloc<'_> {
        use blaze_hash::{FixedState, Map, MapOpts};

        let plan = self.plan;
        // Bound object, section and flattened indices before subsequent passes narrow them.
        index32(plan.objects.len())?;
        let mut end = 0u32;
        for (o, pulled) in plan.objects.iter().enumerate() {
            if self.inputs.get(slot(pulled.input)?).is_none() {
                return Err(LayoutError::Overflow);
            }
            let obj = &pulled.object;
            let count = index32(obj.sections.len())?;
            let first = end;
            end = first.checked_add(count).ok_or(LayoutError::Overflow)?;
            push(&mut self.first, first)?;
            // Public plans can bypass the object reader. The section check below
            // makes the runs disjoint, so their lengths must cover every patch.
            let mut remaining = obj.relocs.len();
            for (s, sec) in obj.sections.iter().enumerate() {
                let relocs = obj.relocs.get(slot(sec.relocs.start)?..slot(sec.relocs.end)?).ok_or(LayoutError::Overflow)?;
                if sec.kind == SectionKind::ThreadVars {
                    // dyld owns the middle word. Every descriptor needs exactly one
                    // bootstrap bind and one template offset, in relocation order.
                    let stride = u64::from(TLV_DESCRIPTOR_LEN);
                    if sec.size % stride != 0 || index64(relocs.len())? != 2 * (sec.size / stride)
                        || relocs.iter().any(|r| r.kind != RelocKind::Abs64 || !matches!(r.offset % TLV_DESCRIPTOR_LEN, 0 | 16))
                    {
                        return Err(LayoutError::Section { from: self.origin(index32(o)?)?, segment: sec.segment, name: sec.name });
                    }
                }
                let mut next = 0;
                let mut absolute = false;
                for r in relocs {
                    let start = u64::from(r.offset);
                    let end = start + index64(crate::object::width(r.kind, self.image.platform))?;
                    if slot(r.section)? != s || start < next || end > sec.size {
                        return Err(LayoutError::Section { from: self.origin(index32(o)?)?, segment: sec.segment, name: sec.name });
                    }
                    next = end;
                    absolute |= r.kind == RelocKind::Abs64;
                }
                remaining = remaining.checked_sub(relocs.len()).ok_or(LayoutError::Overflow)?;
                let class = match sec.kind {
                    SectionKind::Code => Class::Lay(Region::Text),
                    // Read-only data with an absolute pointer needs a fixup: a writable region
                    // (ld64's `__DATA_CONST`; no relro here).
                    SectionKind::ReadOnly | SectionKind::ExceptTable if absolute => Class::Lay(Region::Data),
                    SectionKind::ReadOnly | SectionKind::ExceptTable | SectionKind::CStrings => Class::Lay(Region::Const),
                    SectionKind::Data => Class::Lay(Region::Data),
                    SectionKind::ZeroFill => Class::Lay(Region::Zero),
                    SectionKind::ThreadData => Class::Lay(Region::ThreadData),
                    SectionKind::ThreadZero => Class::Lay(Region::ThreadZero),
                    SectionKind::ThreadVars => Class::Lay(Region::ThreadVars),
                    SectionKind::InitPointers => Class::Lay(Region::Inits),
                    SectionKind::TermPointers if sec.size == 0 => Class::Skip,
                    SectionKind::TermPointers => return Err(LayoutError::TermFunctions { from: self.origin(index32(o)?)? }),
                    SectionKind::EhFrame => Class::EhFrame,
                    // Its rows are read from `Object::unwind`.
                    SectionKind::CompactUnwind | SectionKind::Skip => Class::Skip,
                    SectionKind::Other => {
                        return Err(LayoutError::Section { from: self.origin(index32(o)?)?, segment: sec.segment, name: sec.name });
                    }
                };
                // Initializer pointers are 8-byte cells laid back to back (Image::inits counts
                // them): a size or alignment that breaks that is refused by the section's name.
                if class == Class::Lay(Region::Inits) && (sec.size % 8 != 0 || sec.align_log2 > 3) {
                    return Err(LayoutError::Section { from: self.origin(index32(o)?)?, segment: sec.segment, name: sec.name });
                }
                if !matches!(class, Class::Lay(Region::Zero | Region::ThreadZero) | Class::Skip)
                    && index64(sec.bytes.len())? != sec.size
                {
                    return Err(LayoutError::Section { from: self.origin(index32(o)?)?, segment: sec.segment, name: sec.name });
                }
                push(&mut self.secs, Sec { class, at: NOT_PLACED })?;
            }
            if remaining != 0 {
                return Err(LayoutError::Overflow);
            }
        }
        for &(o, s) in plan.dropped.iter() {
            self.sec_mut(o, s)?.class = Class::Dropped;
        }
        // If a named `(segment, name)` section appears in both `Region::Const` (e.g. a 0-byte
        // `linkme` sentinel with no relocations) and `Region::Data` (e.g. sibling elements with
        // `Abs64` function-pointer relocations), promote its `Const` pieces to `Data` so the
        // entire named section stays one contiguous run for `__start_`/`__stop_` and
        // `section$start$`/`section$end$`.
        let mut data_names = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        for (o, pulled) in plan.objects.iter().enumerate() {
            for (s, sec) in pulled.object.sections.iter().enumerate() {
                if self.sec(index32(o)?, index32(s)?).map(|x| x.class) == Some(Class::Lay(Region::Data)) {
                    let key = (sec.segment, sec.name);
                    data_names.try_get_or_insert_with(&key, |k| (*k, ()))?;
                }
            }
        }
        if !data_names.is_empty() {
            for (o, pulled) in plan.objects.iter().enumerate() {
                for (s, sec) in pulled.object.sections.iter().enumerate() {
                    let x = self.sec_mut(index32(o)?, index32(s)?)?;
                    if x.class == Class::Lay(Region::Const) && data_names.contains_key(&(sec.segment, sec.name)) {
                        x.class = Class::Lay(Region::Data);
                    }
                }
            }
        }
        Ok(())
    }

    fn laid(&self, t: Target) -> bool {
        match t {
            Target::Place { object, section, .. } => {
                matches!(self.sec(object, section), Some(Sec { class: Class::Lay(_) | Class::EhFrame, .. }))
            }
            Target::Common { .. } | Target::Absolute(_) | Target::Rust { .. }
            | Target::Import { .. } | Target::Linker { .. } | Target::Nonshared { .. } => true,
        }
    }

    // Section offsets are unsigned, but the resulting relative offset is signed.
    fn def_target(o: u32, def: Def, addend: i64) -> Result<Option<Target>, LayoutError<'a>> {
        Ok(match def {
            Def::In { section, offset } => Some(Target::Place {
                object: o, section, offset: addend.checked_add_unsigned(offset).ok_or(LayoutError::Overflow)?,
            }),
            Def::Absolute(v) => Some(Target::Absolute(v.checked_add_signed(addend).ok_or(LayoutError::Overflow)?)),
            Def::Undefined | Def::Common { .. } => None,
        })
    }

    /// The target `to + addend` of object `o`, and the name it goes by (for errors); a local
    /// symbol by its own definition, a global one by the plan's resolution of its name.
    fn target_raw(&self, o: u32, to: RelocTo, addend: i64) -> Result<(Target, &'a [u8]), LayoutError<'a>> {
        let plan = self.plan;
        let obj = &plan.objects.get(slot(o)?).ok_or(LayoutError::Overflow)?.object;
        let from = self.origin(o)?;
        match to {
            RelocTo::Section(s) => {
                let name = obj.sections.get(slot(s)?).ok_or(LayoutError::Unplaced { name: b"", from })?.name;
                Ok((Target::Place { object: o, section: s, offset: addend }, name))
            }
            RelocTo::Symbol(i) => {
                let Some(sym) = obj.symbols.get(slot(i)?) else {
                    return Err(LayoutError::Unplaced { name: b"", from });
                };
                let name = sym.name;
                if sym.bind == Bind::Local {
                    return Self::def_target(o, sym.def, addend)?.map(|t| (t, name)).ok_or(LayoutError::Unplaced { name, from });
                }
                let Ok(k) = plan.names.binary_search_by(|(n, _)| n.cmp(&name)) else {
                    return Err(LayoutError::Unplaced { name, from });
                };
                let t = match plan.names.get(k).ok_or(LayoutError::Overflow)?.1 {
                    Resolution::Defined { object, symbol } => {
                        let symbol = slot(symbol)?;
                        let def = plan.objects.get(slot(object)?).and_then(|p| p.object.symbols.get(symbol)).map(|s| s.def);
                        let def = def.ok_or(LayoutError::Unplaced { name, from })?;
                        Self::def_target(object, def, addend)?.ok_or(LayoutError::Unplaced { name, from })?
                    }
                    Resolution::Common { .. } => Target::Common { entry: index32(k)?, offset: addend },
                    Resolution::Rust { word } if addend == 0 => Target::Rust { word },
                    Resolution::Rust { .. } => return Err(LayoutError::RustDirectAddress { name, from }),
                    Resolution::Import { index, .. } => Target::Import { index, addend },
                    Resolution::Linker => Target::Linker { entry: index32(k)?, offset: addend },
                    Resolution::Nonshared { stub, .. } => Target::Nonshared { stub, offset: addend },
                };
                Ok((t, name))
            }
        }
    }

    /// The pointer rows BNL2 reserves: every 64-bit absolute relocation whose target is a Rust
    /// word (the case `apply` records as a `FixTo::Word` fixup), counted before any address is
    /// known, so the rows sit right after the descriptor; [`LayoutError::PointerRows`] if
    /// relocation finds another number.
    fn count_word_pointers(&self) -> Result<u32, LayoutError<'a>> {
        let mut n: u32 = 0;
        self.each_reloc(|me, o, _s, _index, r| {
            if matches!(r.kind, RelocKind::Abs64) && matches!(me.target_raw(o, r.to, r.addend)?.0, Target::Rust { .. }) {
                n = n.checked_add(1).ok_or(LayoutError::Overflow)?;
            }
            Ok(())
        })?;
        Ok(n)
    }

    /// `target_raw`, refusing a place the layout did not lay.
    fn target(&self, o: u32, to: RelocTo, addend: i64) -> Result<(Target, &'a [u8]), LayoutError<'a>> {
        let (t, name) = self.target_raw(o, to, addend)?;
        if !self.laid(t) {
            return Err(LayoutError::Unplaced { name, from: self.origin(o)? });
        }
        Ok((t, name))
    }

    /// A `Delta` whose subtracted symbol is in the same `__eh_frame` section as the place: the
    /// assembler's form of a pc-relative pointer there (`ltmpN` at the section's start, plus
    /// the place's distance from it in the stored addend). As ld64's `CFISection::cfiParse`
    /// and lld's `EhRelocator`, it is read as `target + addend + (place - minus) - P`, which
    /// stays true when the records move. None for any other `Delta`.
    fn eh_delta(&self, o: u32, r: &Reloc) -> Result<Option<(Target, &'a [u8])>, LayoutError<'a>> {
        let (RelocKind::Delta32 { minus } | RelocKind::Delta64 { minus }) = r.kind else {
            return Ok(None);
        };
        let obj = &self.plan.objects.get(slot(o)?).ok_or(LayoutError::Overflow)?.object;
        let (section, from) = match minus {
            RelocTo::Section(s) => (s, 0u64),
            RelocTo::Symbol(i) => {
                let Some((Bind::Local, Def::In { section, offset })) = obj.symbols.get(slot(i)?).map(|s| (s.bind, s.def)) else {
                    return Ok(None);
                };
                (section, offset)
            }
        };
        if section != r.section || !matches!(self.sec(o, section), Some(Sec { class: Class::EhFrame, .. })) {
            return Ok(None);
        }
        let origin = self.origin(o)?;
        let Ok(shift) = i64::try_from(i128::from(r.offset) - i128::from(from)) else {
            return Err(LayoutError::Unwind {
                from: origin,
                why: "an eh_frame delta whose place minus symbol exceeds a signed 64-bit offset",
            });
        };
        let addend = r.addend.checked_add(shift).ok_or_else(|| LayoutError::Unwind {
            from: origin,
            why: "an eh_frame delta whose adjusted addend exceeds a signed 64-bit offset",
        })?;
        self.target_raw(o, r.to, addend).map(Some)
    }

    /// Merges every laid `__eh_frame`/`.eh_frame` by record: CIEs deduplicated, FDEs whose
    /// function is in a dropped section left out, each FDE's CIE pointer rewritten.
    fn merge_eh(&mut self) -> Result<(), LayoutError<'a>> using alloc: Alloc<'_> {
        use blaze_hash::{FixedState, Map, MapOpts};

        // Intern ordered relocation prefixes, with zero for the empty sequence. The final
        // prefix and the original bytes identify a CIE exactly, even on hash collisions.
        let mut prefixes = Map::new(MapOpts { hasher: FixedState, alloc: alloc, capacity: None });
        let mut cies = Map::new(MapOpts { hasher: FixedState, alloc: alloc, capacity: None });
        let plan = self.plan;
        for (o, pulled) in plan.objects.iter().enumerate() {
            let o = index32(o)?;
            for (s, sec) in pulled.object.sections.iter().enumerate() {
                let s = index32(s)?;
                if !matches!(self.sec(o, s), Some(Sec { class: Class::EhFrame, .. })) {
                    continue;
                }
                let from = self.origin(o)?;
                let fail = |why: &'static str| LayoutError::Unwind { from, why };
                let b = sec.bytes;
                let relocs = pulled.object.relocs.get(slot(sec.relocs.start)?..slot(sec.relocs.end)?).ok_or(LayoutError::Overflow)?;
                let mut at = 0u32;
                while slot(at)? < b.len() {
                    let truncated = fail("an eh_frame record runs past its section");
                    let length = rd32(b, slot(at)?).ok_or(truncated)?;
                    if length == 0 {
                        if relocs.last().map_or(false, |r| r.offset >= at) {
                            return Err(fail("a relocation at or after an eh_frame terminator"));
                        }
                        if b.get(slot(at)?..).ok_or(truncated)?.iter().any(|&x| x != 0) {
                            return Err(fail("bytes after an eh_frame terminator"));
                        }
                        break;
                    }
                    if length == u32::MAX {
                        return Err(fail("a 64-bit DWARF eh_frame record"));
                    }
                    let too_large = fail("an eh_frame record extends beyond the 32-bit section offset limit");
                    let len = length.checked_add(4).ok_or(too_large)?;
                    let end = at.checked_add(len).ok_or(too_large)?;
                    let record = b.get(slot(at)?..slot(end)?).ok_or(truncated)?;
                    let id = rd32(record, 4).ok_or(truncated)?;
                    let lo = relocs.partition_point(|r| r.offset < at);
                    let hi = relocs.partition_point(|r| r.offset < end);
                    let mine = relocs.get(lo..hi).ok_or(truncated)?;
                    // Records move independently. A write spanning two input records
                    // could otherwise overwrite unrelated bytes after CIE folding.
                    for r in mine {
                        let width = index32(crate::object::width(r.kind, self.image.platform))?;
                        if r.offset < at + 8 || r.offset.checked_add(width).map_or(true, |past| past > end) {
                            return Err(fail("an eh_frame relocation is outside its record payload"));
                        }
                    }
                    let piece = |out: u32, primary: bool, cie: bool| Piece { object: o, section: s, start: at, len, out, primary, cie };
                    let merged_full = fail("merged eh_frame exceeds the 32-bit section offset limit");
                    let Ok(next) = u32::try_from(self.eh.len()) else { return Err(merged_full) };
                    if id == 0 {
                        let out = if mine.iter().any(|r| matches!(r.kind, RelocKind::Delta32 { .. } | RelocKind::Delta64 { .. })) {
                            // A position-dependent pair cannot be shared.
                            next
                        } else {
                            let mut prefix = 0usize;
                            for r in mine {
                                let target = self.target_raw(o, r.to, r.addend)?.0;
                                let key = (prefix, r.offset - at, r.kind, target);
                                let fresh = prefixes.len().checked_add(1).ok_or(LayoutError::Overflow)?;
                                prefix = *prefixes.try_get_or_insert_with(&key, |k| (*k, fresh))?;
                            }
                            *cies.try_get_or_insert_with(&(record, prefix), |k| (*k, next))?
                        };
                        // Every record is nonempty, so earlier outputs are strictly below next.
                        if out == next {
                            next.checked_add(len).ok_or(merged_full)?;
                            self.eh.try_extend_from_slice(record)?;
                        }
                        push(&mut self.pieces, piece(out, out == next, true))?;
                    } else {
                        // Reading the id proved that both header words fit before the checked end.
                        let cie_in = (at + 4).checked_sub(id).ok_or(fail("an FDE's CIE pointer reaches before its section"))?;
                        let k = self.pieces.partition_point(|p| (p.object, p.section, p.start) < (o, s, cie_in));
                        let cie = self
                            .pieces
                            .get(k)
                            .filter(|p| p.object == o && p.section == s && p.start == cie_in && p.cie)
                            .map(|p| p.out)
                            .ok_or(fail("an FDE's CIE pointer names no CIE of its section"))?;
                        let r = mine.iter().find(|r| r.offset == at + 8).ok_or(fail("an FDE's pc_begin has no relocation"))?;
                        let (function, _) = match self.eh_delta(o, r)? {
                            Some(t) => t,
                            None => self.target_raw(o, r.to, r.addend)?,
                        };
                        if !self.laid(function) {
                            push(&mut self.pieces, piece(DROPPED, false, false))?;
                            at = end;
                            continue;
                        }
                        let range = if matches!(r.kind, RelocKind::Delta32 { .. } | RelocKind::Rel32) {
                            rd32(record, 12).map(u64::from)
                        } else if matches!(r.kind, RelocKind::Delta64 { .. } | RelocKind::Rel64 | RelocKind::Abs64) {
                            rd64(record, 16)
                        } else {
                            return Err(fail("an FDE's pc_begin relocation is not a 32- or 64-bit pointer"));
                        };
                        let Ok(range) = u32::try_from(range.ok_or(fail("an FDE's pc_range is past its record"))?) else {
                            return Err(fail("an FDE's pc_range exceeds the 32-bit limit"));
                        };
                        let out = next;
                        out.checked_add(len).ok_or(merged_full)?;
                        let pointer = (out + 4).checked_sub(cie).ok_or(fail("an FDE's merged CIE is after its pointer"))?.to_le_bytes();
                        self.eh.try_extend_from_slice(record)?;
                        write_bytes(&mut self.eh, slot(out + 4)?, &pointer).ok_or(merged_full)?;
                        push(&mut self.pieces, piece(out, true, false))?;
                        push(&mut self.fdes, Fde { function, out, range })?;
                    }
                    at = end;
                }
            }
        }
        self.fdes.sort_unstable_by_key(|f| (f.function, f.out));
        Ok(())
    }

    /// The piece of eh section (o, s) holding `offset`, and the offset inside it.
    fn piece(&self, o: u32, s: u32, offset: i64) -> Option<(Piece, u64)> {
        let offset = u32::try_from(offset).ok()?;
        let after = self.pieces.partition_point(|p| (p.object, p.section, p.start) <= (o, s, offset));
        let p = *self.pieces.get(after.checked_sub(1)?)?;
        let inside = offset.checked_sub(p.start)?;
        (p.object == o && p.section == s && inside < p.len && p.out != DROPPED).then_some((p, u64::from(inside)))
    }

    /// Every laid relocation, `f(object, section, reloc)`; the relocations of a duplicate CIE
    /// or a dropped FDE are not laid.
    fn each_reloc(&self, mut f: impl FnMut(&Self, u32, u32, u32, &'p Reloc) -> Result<(), LayoutError<'a>>) -> Result<(), LayoutError<'a>> {
        let plan = self.plan;
        for (o, pulled) in plan.objects.iter().enumerate() {
            let o = index32(o)?;
            for (s, sec) in pulled.object.sections.iter().enumerate() {
                let s = index32(s)?;
                let class = self.sec(o, s).map(|x| x.class);
                if !matches!(class, Some(Class::Lay(_) | Class::EhFrame)) {
                    continue;
                }
                for index in sec.relocs.clone() {
                    let r = pulled.object.relocs.get(slot(index)?).ok_or(LayoutError::Overflow)?;
                    if class == Some(Class::EhFrame) && !self.piece(o, s, i64::from(r.offset)).map_or(false, |(p, _)| p.primary) {
                        continue;
                    }
                    f(self, o, s, index, r)?;
                }
            }
        }
        Ok(())
    }

    /// The GOT cells and stubs the relocations need (sorted, deduplicated).
    fn collect(&mut self) -> Result<(), LayoutError<'a>> using alloc: Alloc<'_> {
        let mut stubs = LinearGuard::new(Vec::<Target>::new(), |v| v.drop_with(alloc));
        let mut cells = LinearGuard::new(Vec::<Cell>::new(), |v| v.drop_with(alloc));
        self.each_reloc(|me, o, s, _, r| {
            match r.kind {
                RelocKind::Branch26 | RelocKind::CondBranch19 | RelocKind::TestBranch14 => {
                    let (t, _) = me.target(o, r.to, r.addend)?;
                    match t {
                        Target::Rust { .. } => push(&mut stubs, t)?,
                        Target::Import { addend: 0, .. } => {
                            push(&mut stubs, t)?;
                            push(&mut cells, Cell::Plain(t))?;
                        }
                        Target::Import { .. } | Target::Absolute(_) => return Err(me.far(o, s, r, unreached(t))),
                        // A linker name is no code: `branch_dest` refuses it by name.
                        Target::Place { .. } | Target::Common { .. } | Target::Linker { .. } | Target::Nonshared { .. } => {}
                    }
                }
                RelocKind::Plt32 => {
                    let (t, _) = me.target(o, r.to, 0)?;
                    match t {
                        Target::Rust { .. } => push(&mut stubs, t)?,
                        Target::Import { addend: 0, .. } => {
                            push(&mut stubs, t)?;
                            push(&mut cells, Cell::Plain(t))?;
                        }
                        Target::Import { .. } | Target::Absolute(_) => return Err(me.far(o, s, r, unreached(t))),
                        Target::Place { .. } | Target::Common { .. } | Target::Linker { .. } | Target::Nonshared { .. } => {}
                    }
                }
                RelocKind::GotPage21 | RelocKind::GotPageOff12 | RelocKind::GotRel32 | RelocKind::TlvPage21 | RelocKind::TlvPageOff12 => {
                    let (t, _) = me.target(o, r.to, r.addend)?;
                    if !matches!(t, Target::Rust { .. }) {
                        push(&mut cells, Cell::Plain(t))?;
                    }
                }
                RelocKind::GotPcRel32 => {
                    let (t, _) = me.target(o, r.to, 0)?;
                    if !matches!(t, Target::Rust { .. }) {
                        push(&mut cells, Cell::Plain(t))?;
                    }
                }
                RelocKind::TlsDescPage21 | RelocKind::TlsDescLo12 | RelocKind::TlsDescAdd => {
                    let (t, _) = me.target(o, r.to, r.addend)?;
                    push(&mut cells, Cell::TlsDesc(t))?;
                }
                RelocKind::TlsDescPcRel32 => {
                    let (t, _) = me.target(o, r.to, 0)?;
                    push(&mut cells, Cell::TlsDesc(t))?;
                }
                RelocKind::TlsIePage21 | RelocKind::TlsIeLo12 => {
                    let (t, _) = me.target(o, r.to, r.addend)?;
                    push(&mut cells, Cell::TlsIe(t))?;
                }
                RelocKind::TlsIePcRel32 => {
                    let (t, _) = me.target(o, r.to, 0)?;
                    push(&mut cells, Cell::TlsIe(t))?;
                }
                RelocKind::TlsLeHi12 | RelocKind::TlsLeLo12 | RelocKind::TlsLe32 => return Err(LayoutError::TlsLocalExec { from: me.origin(o)? }),
                RelocKind::Abs64 | RelocKind::Abs32 | RelocKind::Rel32 | RelocKind::Rel64
                | RelocKind::Delta32 { .. } | RelocKind::Delta64 { .. } | RelocKind::Page21
                | RelocKind::PageOff12 { .. } | RelocKind::TlsDescCall => {}
            }
            Ok(())
        })?;
        // A compact unwind row's personality is read through a pointer cell.
        let plan = self.plan;
        for (o, pulled) in plan.objects.iter().enumerate() {
            let o = index32(o)?;
            for row in pulled.object.unwind.iter() {
                if let Some(p) = row.personality {
                    let (t, _) = self.target(o, p, 0)?;
                    if !matches!(t, Target::Rust { .. }) {
                        push(&mut cells, Cell::Plain(t))?;
                    }
                }
            }
        }
        let mut nonshared = LinearGuard::new(Vec::<(NonsharedStub, Target)>::new(), |v| v.drop_with(alloc));
        for &(_, res) in plan.names.iter() {
            if let Resolution::Nonshared { stub } = res {
                let backing = self.nonshared_backing(stub)?;
                push(&mut nonshared, (stub, backing))?;
                if !matches!(backing, Target::Rust { .. }) {
                    push(&mut cells, Cell::Plain(backing))?;
                }
                if stub.needs_dso_handle() {
                    push(&mut cells, Cell::DsoHandle)?;
                }
            }
        }
        sort_unique(&mut nonshared);
        sort_unique(&mut stubs);
        sort_unique(&mut cells);
        swap_linear(&mut self.stubs, &mut *stubs);
        swap_linear(&mut self.nonshared, &mut *nonshared);
        swap_linear(&mut self.cells, &mut *cells);
        Ok(())
    }

    fn region_align(&self, region: Region) -> Result<u8, LayoutError<'a>> {
        let plan = self.plan;
        let mut most = match region {
            Region::Text | Region::UnwindInfo => 2,
            Region::Got | Region::Data | Region::Words | Region::Inits | Region::ThreadVars => 3,
            Region::Const | Region::EhFrame | Region::ThreadData | Region::ThreadZero | Region::Zero => 0,
        };
        for (o, pulled) in plan.objects.iter().enumerate() {
            let o = index32(o)?;
            for (s, sec) in pulled.object.sections.iter().enumerate() {
                let s = index32(s)?;
                if self.sec(o, s).map(|x| x.class) == Some(Class::Lay(region)) {
                    most = most.max(sec.align_log2);
                }
            }
        }
        if region == Region::Zero {
            for (_, res) in plan.names.iter() {
                if let Resolution::Common { align_log2, .. } = res {
                    most = most.max(*align_log2);
                }
            }
        }
        Ok(most)
    }

    /// Places region `region`'s sections from `at` (aligned to the region); returns its end.
    ///
    /// `Region::Inits` orders ELF `.init_array.<N>` by ascending numeric priority, with
    /// unnumbered sections last. Ties preserve `(object, section)` order, including on Mach-O.
    /// Elsewhere, sections with the same `(segment, name)` are grouped contiguously in first-seen
    /// `(object, section)` order and aligned to the group's max alignment so section boundary
    /// symbols (`__start_<sec>`/`__stop_<sec>`, `section$start$`/`section$end$`) bracket one
    /// exact, contiguous element array across all pulled objects.
    fn place(&mut self, region: Region, at: u64) -> Result<u64, LayoutError<'a>> using alloc: Alloc<'_> {
        let log2 = self.region(region)?.2.max(self.region_align(region)?);
        let start = align(at, log2)?;
        let mut at = start;
        let plan = self.plan;
        if region == Region::Inits {
            match self.image.platform {
                Platform::LinuxArm64 | Platform::LinuxX86_64 => {
                    let mut order = LinearGuard::new(Vec::<(u32, u32, u32)>::new(), |v| v.drop_with(alloc));
                    for (o, pulled) in plan.objects.iter().enumerate() {
                        let o = index32(o)?;
                        for (s, sec) in pulled.object.sections.iter().enumerate() {
                            let s = index32(s)?;
                            if self.sec(o, s).map(|x| x.class) == Some(Class::Lay(region)) {
                                let priority = elf_init_array_priority(self.image.platform, sec.name).unwrap_or(u32::MAX);
                                push(&mut order, (priority, o, s))?;
                            }
                        }
                    }
                    order.sort_unstable();
                    for &(_, o, s) in order.iter() {
                        at = self.place_section(o, s, at)?;
                    }
                }
                Platform::MacosArm64 => {
                    for (o, pulled) in plan.objects.iter().enumerate() {
                        let o = index32(o)?;
                        for (s, sec) in pulled.object.sections.iter().enumerate() {
                            let s = index32(s)?;
                            let x = self.sec_mut(o, s)?;
                            if x.class == Class::Lay(region) {
                                at = align(at, sec.align_log2)?;
                                x.at = at;
                                at = at.checked_add(sec.size).ok_or(LayoutError::Overflow)?;
                            }
                        }
                    }
                }
            }
        } else {
            use blaze_hash::{FixedState, Map, MapOpts};

            struct Group {
                first: usize,
                last: usize,
                align_log2: u8,
            }

            // Only look up indices by hash. The vector and each chain keep encounter order.
            let mut index = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
            let mut groups = LinearGuard::new(Vec::<Group>::new(), |v| v.drop_with(alloc));
            let mut members = LinearGuard::new(Vec::<(u32, u32, Option<usize>)>::new(), |v| v.drop_with(alloc));
            for (o, pulled) in plan.objects.iter().enumerate() {
                let o = index32(o)?;
                for (s, sec) in pulled.object.sections.iter().enumerate() {
                    let s = index32(s)?;
                    if self.sec(o, s).map(|x| x.class) == Some(Class::Lay(region)) {
                        let key = (sec.segment, sec.name);
                        let id = *index.try_get_or_insert_with(&key, |k| (*k, groups.len()))?;
                        let i = members.len();
                        push(&mut members, (o, s, None))?;
                        if id == groups.len() {
                            push(&mut groups, Group { first: i, last: i, align_log2: sec.align_log2 })?;
                        } else {
                            let group = groups.get_mut(id).ok_or(LayoutError::Overflow)?;
                            members.get_mut(group.last).ok_or(LayoutError::Overflow)?.2 = Some(i);
                            group.last = i;
                            group.align_log2 = group.align_log2.max(sec.align_log2);
                        }
                    }
                }
            }
            for group in groups.iter() {
                // ThreadVars is one packed array across all groups.
                if region != Region::ThreadVars {
                    at = align(at, group.align_log2)?;
                }
                let mut next = Some(group.first);
                while let Some(i) = next {
                    let (o, s, following) = *members.get(i).ok_or(LayoutError::Overflow)?;
                    at = self.place_section(o, s, at)?;
                    next = following;
                }
            }
        }
        self.set_region(region, start, at.checked_sub(start).ok_or(LayoutError::Overflow)?, log2)
    }

    fn place_section(&mut self, o: u32, s: u32, at: u64) -> Result<u64, LayoutError<'a>> {
        let object = &self.plan.objects.get(slot(o)?).ok_or(LayoutError::Overflow)?.object;
        let sec = object.sections.get(slot(s)?).ok_or(LayoutError::Overflow)?;
        let start = align(at, sec.align_log2)?;
        if sec.kind == SectionKind::ThreadVars && start != at {
            return Err(LayoutError::Section { from: self.origin(o)?, segment: sec.segment, name: sec.name });
        }
        let end = start.checked_add(sec.size).ok_or(LayoutError::Overflow)?;
        self.sec_mut(o, s)?.at = start;
        Ok(end)
    }

    fn set_region(&mut self, region: Region, start: u64, len: u64, log2: u8) -> Result<u64, LayoutError<'a>> {
        let end = start.checked_add(len).ok_or(LayoutError::Overflow)?;
        *self.regions.get_mut(ri(region)).ok_or(LayoutError::Overflow)? = (start, len, log2);
        Ok(end)
    }

    fn region(&self, region: Region) -> Result<(u64, u64, u8), LayoutError<'a>> {
        self.regions.get(ri(region)).copied().ok_or(LayoutError::Overflow)
    }

    /// The image address of a target that has one (a place or a common).
    fn address(&self, t: Target, o: u32, name: &'a [u8]) -> Result<u64, LayoutError<'a>> {
        self.address_with(t, o, name, u64::checked_add_signed)
    }

    fn address_with(&self, t: Target, o: u32, name: &'a [u8], add: impl Fn(u64, i64) -> Option<u64>) -> Result<u64, LayoutError<'a>> {
        let from = self.origin(o)?;
        let none = || LayoutError::Unplaced { name, from };
        match t {
            Target::Place { object, section, offset } => {
                let sec = self.sec(object, section).ok_or_else(none)?;
                match sec.class {
                    Class::EhFrame => {
                        let (p, inside) = self.piece(object, section, offset).ok_or_else(none)?;
                        self.region(Region::EhFrame)?.0.checked_add(u64::from(p.out))
                            .and_then(|at| at.checked_add(inside)).ok_or(LayoutError::Overflow)
                    }
                    Class::Lay(_) if sec.at != NOT_PLACED => add(sec.at, offset).ok_or(LayoutError::Overflow),
                    Class::Lay(_) | Class::Skip | Class::Dropped => Err(none()),
                }
            }
            Target::Common { entry, offset } => {
                let Ok(k) = self.commons.binary_search_by_key(&entry, |c| c.0) else { return Err(none()) };
                add(self.commons.get(k).ok_or_else(none)?.1, offset).ok_or(LayoutError::Overflow)
            }
            Target::Linker { entry, offset } => add(self.linker_at(entry, o)?, offset).ok_or(LayoutError::Overflow),
            Target::Nonshared { stub, offset } => {
                let at = self.nonshared_addr(stub).ok_or(LayoutError::Unplaced { name, from: NONSHARED_ORIGIN })?;
                add(at, offset).ok_or(LayoutError::Overflow)
            }
            Target::Absolute(_) | Target::Rust { .. } | Target::Import { .. } => Err(none()),
        }
    }

    /// The image address of linker-defined name `entry` of `Plan::names` (synthetic.rs), read
    /// from the laid image; asked only once every region is placed (`apply`, `fill_got`). `o`
    /// names the input in a refusal.
    ///
    /// - The header names: address 0, where the writer's Mach-O header is (image.rs: the first
    ///   `header_reserve` bytes are the writer's); a fixup rebases a pointer to it to the base
    ///   dyld mapped the image at, which is the header's address in the process.
    /// - A section boundary: the first byte of, and the byte past, the laid sections of that
    ///   segment and name; they must be one run (no other laid bytes between them).
    /// - A segment boundary: the written dylib's segments (native_dylib.rs): `__TEXT` from the
    ///   header to the writable page, `__DATA_CONST` the GOT, `__DATA` from the data to the end
    ///   of zero-fill.
    fn linker_at(&self, entry: u32, o: u32) -> Result<u64, LayoutError<'a>> {
        use crate::synthetic::{self, Synthetic};
        let name = self.plan.names.get(slot(entry)?).ok_or(LayoutError::Overflow)?.0;
        let from = self.origin(o)?;
        let refuse = |why| LayoutError::Linker(Unmade { name, from, why });
        match synthetic::of(self.image.platform, name).ok_or_else(|| refuse(NoAddress::Platform))? {
            Synthetic::DsoHandle | Synthetic::DylibHeader => Ok(0),
            Synthetic::OtherHeader { kind } => Err(refuse(NoAddress::OtherKind { kind })),
            Synthetic::Section { segment, section, end } => {
                let Ok(i) = self.section_runs.binary_search_by_key(&(segment, section), |run| run.key) else {
                    // Empty distributed slice: both boundaries name the aligned start of Data.
                    return Ok(self.region(Region::Data)?.0);
                };
                let run = self.section_runs.get(i).ok_or(LayoutError::Overflow)?;
                if let Some(why) = run.split {
                    return Err(refuse(why));
                }
                Ok(if end { run.hi } else { run.lo })
            }
            Synthetic::Segment { segment, end } => {
                let got = self.region(Region::Got)?;
                let zero = self.region(Region::Zero)?;
                let (lo, hi) = match segment {
                    b"__TEXT" => (0, got.0),
                    b"__DATA_CONST" if got.1 > 0 => (got.0, got.0 + got.1),
                    b"__DATA" => (self.region(Region::Data)?.0, zero.0 + zero.1),
                    _ => return Err(refuse(NoAddress::NoSegment)),
                };
                Ok(if end { hi } else { lo })
            }
        }
    }

    fn is_dso_handle(&self, t: Target) -> bool {
        let Target::Linker { entry, offset: 0 } = t else {
            return false;
        };
        let Some((name, _)) = usize::try_from(entry).ok().and_then(|i| self.plan.names.get(i)) else {
            return false;
        };
        crate::synthetic::of(self.image.platform, name) == Some(crate::synthetic::Synthetic::DsoHandle)
    }

    /// Index section boundaries once for all references and exports. Placed sections never
    /// overlap. Between consecutive occurrences of a name, a split exists exactly when the
    /// last nonempty section belongs to another name and ends past the preceding occurrence.
    fn index_section_runs(&mut self) -> Result<(), LayoutError<'a>> using alloc: Alloc<'_> {
        if !self.plan.names.iter().any(|&(name, res)| {
            matches!(res, Resolution::Linker)
                && matches!(crate::synthetic::of(self.image.platform, name), Some(crate::synthetic::Synthetic::Section { .. }))
        }) {
            return Ok(());
        }
        let mut placed = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
        for (o, pulled) in self.plan.objects.iter().enumerate() {
            let o = index32(o)?;
            for (s, sec) in pulled.object.sections.iter().enumerate() {
                let s = index32(s)?;
                if let Some(Sec { class: Class::Lay(_), at }) = self.sec(o, s) {
                    if at != NOT_PLACED {
                        let hi = at.checked_add(sec.size).ok_or(LayoutError::Overflow)?;
                        push(&mut placed, (at, hi, (sec.segment, sec.name)))?;
                    }
                }
            }
        }
        // At a shared address a zero-sized endpoint precedes any bytes starting there.
        placed.sort_unstable();
        let mut index = blaze_hash::Map::new(blaze_hash::MapOpts { hasher: blaze_hash::FixedState, alloc, capacity: None });
        let mut previous = None;
        for &(lo, hi, key) in placed.iter() {
            let i = *index.try_get_or_insert_with(&key, |k| (*k, self.section_runs.len()))?;
            if i == self.section_runs.len() {
                push(&mut self.section_runs, SectionRun { key, lo, hi, split: None })?;
            } else {
                let run = self.section_runs.get_mut(i).ok_or(LayoutError::Overflow)?;
                if let Some((end, (other_segment, other_section))) = previous {
                    if end > run.hi && run.split.is_none() {
                        run.split = Some(NoAddress::Split { other_segment, other_section });
                    }
                }
                run.hi = hi;
            }
            if lo < hi {
                previous = Some((hi, key));
            }
        }
        self.section_runs.sort_unstable_by_key(|run| run.key);
        Ok(())
    }

    /// The address a direct field of relocation `r` of section (o, s) reaches for `t`: a
    /// linker name's, refused by its own words ([`Unmade`]); any other target with no address
    /// refused naming the relocation and why ([`unreached`]).
    fn reached(&self, t: Target, o: u32, s: u32, r: &Reloc, name: &'a [u8]) -> Result<u64, LayoutError<'a>> {
        match t {
            Target::Linker { .. } => self.address(t, o, name),
            Target::Place { .. } | Target::Common { .. } | Target::Absolute(_)
            | Target::Rust { .. } | Target::Import { .. } | Target::Nonshared { .. } => {
                match self.address(t, o, name) {
                    Err(LayoutError::Unplaced { .. }) => Err(self.far(o, s, r, unreached(t))),
                    result => result,
                }
            }
        }
    }

    fn stub(&self, t: Target) -> Result<Option<u64>, LayoutError<'a>> {
        let Ok(i) = self.stubs.binary_search(&t) else { return Ok(None) };
        row_at(self.stubs_at, STUB_LEN, i).map(Some)
    }

    /// Rust words serve as their own pointer cells.
    fn plain_cell(&self, t: Target) -> Option<u64> {
        match t {
            Target::Rust { word } => self.words_at.checked_add(8 * u64::from(word)),
            Target::Place { .. } | Target::Common { .. } | Target::Absolute(_)
            | Target::Import { .. } | Target::Linker { .. } | Target::Nonshared { .. } => self.cell(Cell::Plain(t)),
        }
    }

    fn cell(&self, c: Cell) -> Option<u64> {
        self.cell_at.get(self.cells.binary_search(&c).ok()?).copied()
    }

    /// Where a branch to `t` lands before any veneer: a stub for a word or an import, else
    /// the place (code only: a branch into data is refused).
    fn branch_dest(&self, o: u32, s: u32, r: &Reloc, place: u64) -> Result<u64, LayoutError<'a>> {
        let (t, name) = self.target(o, r.to, r.addend)?;
        let to = match t {
            Target::Rust { .. } | Target::Import { .. } => self.stub(t)?.ok_or_else(|| self.far(o, s, r, Reach::NoCell)),
            Target::Place { object, section, .. } if self.sec(object, section).map(|x| x.class) == Some(Class::Lay(Region::Text)) => {
                self.address(t, o, name)
            }
            Target::Nonshared { .. } => self.address(t, o, name),
            Target::Absolute(value) => Err(self.far(o, s, r, Reach::Absolute(value))),
            Target::Place { .. } | Target::Common { .. } | Target::Linker { .. } => Err(self.far(o, s, r, Reach::NotCode)),
        }?;
        // A veneer extends reach, but its final BR still requires an aligned address.
        if (place | to) & 3 != 0 {
            return Err(self.far(o, s, r, Reach::Distance { place, to }));
        }
        Ok(to)
    }

    fn site(&self, o: u32, s: u32, r: &Reloc) -> Result<u64, LayoutError<'a>> {
        self.address(Target::Place { object: o, section: s, offset: i64::from(r.offset) }, o, b"")
    }

    /// Text: code, stubs, glibc `libc_nonshared.a` stubs, then a veneer per far `Branch26` target.
    fn place_text(&mut self, at: u64) -> Result<u64, LayoutError<'a>> using alloc: Alloc<'_> {
        let code_end = self.place(Region::Text, at)?;
        self.stubs_at = align(code_end, 2)?;
        self.nonshared_at = row_at(self.stubs_at, STUB_LEN, self.stubs.len())?;
        self.veneers_at = self.nonshared.iter()
            .try_fold(self.nonshared_at, |at, &(stub, _)| at.checked_add(stub.len_for(self.image.platform)))
            .ok_or(LayoutError::Overflow)?;
        let mut far = LinearGuard::new(Vec::<u64>::new(), |v| v.drop_with(alloc));
        self.each_reloc(|me, o, s, _, r| {
            if r.kind == RelocKind::Branch26 {
                let place = me.site(o, s, r)?;
                let dest = me.branch_dest(o, s, r, place)?;
                if branch(0x9400_0000, place, dest, 26, 0).is_none() {
                    push(&mut far, dest)?;
                }
            }
            Ok(())
        })?;
        sort_unique(&mut far);
        let end = row_at(self.veneers_at, STUB_LEN, far.len())?;
        swap_linear(&mut self.veneers, &mut *far);
        let (start, _, log2) = self.region(Region::Text)?;
        self.set_region(Region::Text, start, end - start, log2)
    }

    /// The unwind rows of a Mach-O image: each member's compact unwind rows (a DWARF-mode row
    /// given its FDE's offset in the merged `__eh_frame`), and a DWARF-mode row for each FDE no
    /// compact row covers (as ld64 and lld make for assembly with only CFI). With `real`
    /// false, personalities and LSDAs are stand-ins of the same count (the size is all that is
    /// asked before the GOT and data are placed).
    fn rows(&self, real: bool, rows: &mut Vec<(Row, u32)>) -> Result<(), LayoutError<'a>> using alloc: Alloc<'_> {
        let plan = self.plan;
        let mut covered = LinearGuard::new(Vec::<Target>::new(), |v| v.drop_with(alloc));
        for (o, pulled) in plan.objects.iter().enumerate() {
            let o = index32(o)?;
            let from = self.origin(o)?;
            for row in pulled.object.unwind.iter() {
                let function = Target::Place {
                    object: o,
                    section: row.function.section,
                    offset: i64::try_from(row.function.offset).map_err(|cause| LayoutError::Integer { what: "unwind function offset", cause })?,
                };
                let start = self.address(function, o, b"")?;
                push(&mut covered, function)?;
                let mut encoding = row.encoding;
                if encoding & UNWIND_ARM64_MODE_MASK == UNWIND_ARM64_MODE_DWARF {
                    let k = self.fdes.partition_point(|f| f.function < function);
                    let fde = self.fdes.get(k).filter(|f| f.function == function).ok_or(LayoutError::Unwind {
                        from,
                        why: "a DWARF-mode compact unwind row whose function has no FDE",
                    })?;
                    if fde.out > DWARF_OFFSET_MASK {
                        return Err(LayoutError::Unwind { from, why: "an FDE past 16 MiB of __eh_frame (a DWARF-mode row holds 24 bits)" });
                    }
                    encoding = (encoding & !DWARF_OFFSET_MASK) | fde.out;
                }
                let personality = match row.personality {
                    None => None,
                    Some(p) => {
                        let (t, _) = self.target(o, p, 0)?;
                        let no_cell = LayoutError::Unwind { from, why: "a personality with no GOT cell" };
                        // Stand-ins: distinct per cell and under 4 GiB, as the real cells are.
                        let cell = if real {
                            self.plain_cell(t).ok_or(no_cell)?
                        } else if let Target::Rust { word } = t {
                            (1u64 << 31) + u64::from(word)
                        } else {
                            let Ok(k) = self.cells.binary_search(&Cell::Plain(t)) else { return Err(no_cell) };
                            index64(k)?
                        };
                        Some(cell)
                    }
                };
                let lsda = match row.lsda {
                    None => None,
                    Some(l) if real => {
                        let offset = i64::try_from(l.offset).map_err(|cause| LayoutError::Integer { what: "LSDA offset", cause })?;
                        Some(self.address(Target::Place { object: o, section: l.section, offset }, o, b"")?)
                    }
                    Some(_) => Some(0),
                };
                push(rows, (Row { start, length: row.length, encoding, personality, lsda }, o))?;
            }
        }
        covered.sort_unstable();
        for fde in self.fdes.iter() {
            if covered.binary_search(&fde.function).is_ok() {
                continue;
            }
            let Target::Place { object, .. } = fde.function else {
                return Err(LayoutError::Unwind { from: self.origin(0)?, why: "an FDE whose pc_begin names no place of the image" });
            };
            let start = self.address(fde.function, object, b"")?;
            if fde.out > DWARF_OFFSET_MASK {
                return Err(LayoutError::Unwind { from: self.origin(object)?, why: "an FDE past 16 MiB of __eh_frame (a DWARF-mode row holds 24 bits)" });
            }
            let row = Row { start, length: fde.range, encoding: UNWIND_ARM64_MODE_DWARF | fde.out, personality: None, lsda: None };
            push(rows, (row, object))?;
        }
        rows.sort_unstable_by_key(|(r, o)| (r.start, r.length, *o));
        Ok(())
    }

    fn unwind_error(&self, rows: &[(Row, u32)], e: UnwindInfoError) -> LayoutError<'a> {
        let at = match e {
            UnwindInfoError::Unsorted { at } | UnwindInfoError::BadFde { at } => at,
            UnwindInfoError::TooManyPersonalities { .. } => 0,
        };
        let o = rows.iter().find(|(r, _)| r.start == at).map_or(0, |(_, o)| *o);
        let Ok(from) = self.origin(o) else { return LayoutError::Overflow };
        LayoutError::Unwind { from, why: unwind_why(e) }
    }

    /// The size of the unwind index: `__unwind_info` from stand-in rows on Mach-O,
    /// `.eh_frame_hdr` from the merged records' count on ELF.
    fn unwind_len(&self) -> Result<u64, LayoutError<'a>> using alloc: Alloc<'_> {
        match self.image.platform {
            Platform::MacosArm64 => {
                let mut rows = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
                self.rows(false, &mut rows)?;
                if rows.is_empty() {
                    return Ok(0);
                }
                let mut list = LinearGuard::new(Vec::try_with_capacity(rows.len())?, |v| v.drop_with(alloc));
                for (row, _) in rows.iter() {
                    push(&mut list, *row)?;
                }
                let len = unwind::unwind_info_len(&list).map_err(|e| self.unwind_error(&rows, e))?;
                index64(len)
            }
            Platform::LinuxArm64 | Platform::LinuxX86_64 => {
                if self.eh.is_empty() {
                    return Ok(0);
                }
                // The merge already counted the retained FDEs. Their pc_begin fields
                // still contain unrelocated addends, not image-relative addresses.
                let count = index32(self.fdes.len())?;
                Ok(unwind::header_size(count))
            }
        }
    }

    fn put32(&mut self, at: u64, value: u32) -> Option<()> {
        self.put_bytes(at, &value.to_le_bytes())
    }

    fn put64(&mut self, at: u64, value: u64) -> Option<()> {
        self.put_bytes(at, &value.to_le_bytes())
    }

    fn get32(&self, at: u64) -> Result<u32, LayoutError<'a>> {
        let offset = at.checked_sub(self.image.file_start).ok_or(LayoutError::Overflow)?;
        let i = usize::try_from(offset).map_err(|cause| LayoutError::Integer { what: "file offset", cause })?;
        rd32(&self.image.bytes, i).ok_or(LayoutError::Overflow)
    }

    /// Writes one 12-byte `adrp x16; <second> x16; br x16` at `at` reaching `to`.
    fn write_x16(&mut self, at: u64, second: u32, to: u64, scale: u8) -> Option<()> {
        let a = adrp_to(X16_ADRP, at, to).ok()?;
        let b = lo12(second, to, scale)?;
        self.put32(at, a)?;
        self.put32(at.checked_add(4)?, b)?;
        self.put32(at.checked_add(8)?, BR_X16)?;
        Some(())
    }

    /// Writes an 8-byte `adrp xN, cell@PAGE; ldr xN, [xN, cell@PAGEOFF]` at `at`.
    fn write_got_load(&mut self, at: u64, adrp: u32, ldr: u32, cell: u64) -> Option<()> {
        let a = adrp_to(adrp, at, cell).ok()?;
        let b = lo12(ldr, cell, 3)?;
        self.put32(at, a)?;
        self.put32(at.checked_add(4)?, b)?;
        Some(())
    }

    fn put_bytes(&mut self, at: u64, data: &[u8]) -> Option<()> {
        let i = usize::try_from(at.checked_sub(self.image.file_start)?).ok()?;
        write_bytes(&mut self.image.bytes, i, data)
    }

    /// Writes an x86-64 6-byte `jmp qword ptr [rip + disp32]` at `at` targeting GOT cell `cell`.
    fn write_x64_jmp_got(&mut self, at: u64, cell: u64) -> Option<()> {
        let disp = pc_rel32(at.checked_add(6)?, cell, 0)?;
        let [d0, d1, d2, d3] = disp.to_le_bytes();
        self.put_bytes(at, &[0xFF, 0x25, d0, d1, d2, d3])
    }

    /// Writes a 12-byte x86-64 PLT stub (`jmp qword ptr [rip + disp32]; int3 * 6`) at `at`.
    fn write_x64_stub(&mut self, at: u64, cell: u64) -> Option<()> {
        self.write_x64_jmp_got(at, cell)?;
        self.put_bytes(at.checked_add(6)?, &[0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC])
    }

    /// Writes a 7-byte x86-64 `mov r64, qword ptr [rip + disp32]` at `at` loading GOT cell `cell`.
    fn write_x64_mov_rip(&mut self, at: u64, rex: u8, modrm: u8, cell: u64) -> Option<()> {
        let disp = pc_rel32(at.checked_add(7)?, cell, 0)?;
        let [d0, d1, d2, d3] = disp.to_le_bytes();
        self.put_bytes(at, &[rex, 0x8B, modrm, d0, d1, d2, d3])
    }

    /// A local TLS reference must name the template, including its zero-size endpoint.
    fn tls_offset(&self, t: Target) -> Option<u64> {
        let Target::Place { object, section, offset } = t else { return None };
        let sec = self.sec(object, section)?;
        if !matches!(sec.class, Class::Lay(Region::ThreadData | Region::ThreadZero)) {
            return None;
        }
        let address = sec.at.checked_add_signed(offset)?;
        let &(zero, len, _) = self.regions.get(ri(Region::ThreadZero))?;
        if address > zero.checked_add(len)? {
            return None;
        }
        address.checked_sub(self.tls_start)
    }

    /// Applies relocation `r` of section (o, s) to the bytes, or records its fixup.
    fn apply(&mut self, o: u32, s: u32, r: &Reloc) -> Result<(), LayoutError<'a>> using alloc: Alloc<'_> {
        let from = self.origin(o)?;
        // The refusal naming this relocation's member, section and target (rule 19).
        let far = |me: &Self, reach: Reach| me.far(o, s, r, reach);
        let place = self.site(o, s, r)?;
        let sec = self.sec(o, s).ok_or_else(|| far(self, Reach::NotLaid))?;
        let plan = self.plan;
        let obj = &plan.objects.get(slot(o)?).ok_or(LayoutError::Overflow)?.object;
        let section = obj.sections.get(slot(s)?).ok_or(LayoutError::Overflow)?;
        let refuse_section = LayoutError::Section { from, segment: section.segment, name: section.name };
        if matches!(sec.class, Class::Lay(Region::ThreadZero | Region::Zero)) {
            return Err(refuse_section);
        }
        let insn = |me: &Self| me.get32(place);
        match r.kind {
            RelocKind::Abs64 => {
                if !matches!(sec.class, Class::Lay(Region::Data | Region::Inits | Region::ThreadVars | Region::ThreadData)) {
                    return Err(refuse_section);
                }
                let (t, name) = self.target(o, r.to, r.addend)?;
                if section.kind == SectionKind::ThreadVars && r.offset % TLV_DESCRIPTOR_LEN == 16 {
                    // The descriptor's offset word: the variable's offset in the TLV template.
                    let v = self.tls_offset(t).ok_or_else(|| far(self, Reach::ThreadLocalOutside))?;
                    self.put64(place, v).ok_or(LayoutError::Overflow)?;
                    return Ok(());
                }
                if section.kind == SectionKind::ThreadVars && r.offset % TLV_DESCRIPTOR_LEN == 0 {
                    let bootstrap = matches!(t, Target::Import { index, addend: 0 }
                        if plan.imports.get(slot(index)?).map_or(false, |n| *n == TLV_BOOTSTRAP));
                    if !bootstrap {
                        return Err(refuse_section);
                    }
                }
                match t {
                    // A linker name's pointer is an image address too: `___dso_handle` / `__dso_handle`
                    // (at offset 0) is the enclosing image's header (`FixTo::DsoHandle`).
                    Target::Place { .. } | Target::Common { .. } | Target::Linker { .. } | Target::Nonshared { .. } => {
                        // Only an absolute pointer can carry a tag in the sign bit.
                        let v = self.address_with(t, o, name, |base, offset| Some(base.wrapping_add_signed(offset)))?;
                        // The top byte is a tag the program keeps in the pointer: the one known
                        // producer is Apple arm64's non-unique RTTI, where clang writes a
                        // typeinfo's name field as `.quad __ZTS… + 0x8000000000000000` (libc++
                        // `_LIBCPP_TYPEINFO_COMPARISON_IMPLEMENTATION == 3`: bit 63 says "compare
                        // names by string"). ld64's general rule carries the whole top byte in
                        // `dyld_chained_ptr_64_rebase.high8` (dyld: header + (high8 << 56 |
                        // target)); lld's encoder was not read here, so its agreement is
                        // unverified. The part below the tag must be an image place: anything
                        // else (bits 36..55, an addend that left the image) is refused here,
                        // where the relocation's input, section and name are known (rule 19).
                        let to = if self.is_dso_handle(t) {
                            FixTo::DsoHandle
                        } else {
                            let to = FixTo::rebase(v);
                            if matches!(to, FixTo::Rebase { address, .. } if address.get() > self.image.end) {
                                return Err(far(self, Reach::Rebase { to: v, addend: r.addend, end: self.image.end }));
                            }
                            to
                        };
                        self.put64(place, v).ok_or(LayoutError::Overflow)?;
                        push(&mut self.image.fixups, Fixup { at: place, to })?;
                    }
                    Target::Absolute(v) => self.put64(place, v).ok_or(LayoutError::Overflow)?,
                    Target::Import { index, addend } => {
                        self.put64(place, 0).ok_or(LayoutError::Overflow)?;
                        push(&mut self.image.fixups, Fixup { at: place, to: FixTo::Import { index, addend } })?;
                    }
                    Target::Rust { word } => {
                        self.put64(place, 0).ok_or(LayoutError::Overflow)?;
                        push(&mut self.image.fixups, Fixup { at: place, to: FixTo::Word { index: word } })?;
                    }
                }
            }
            // A 32-bit absolute address cannot hold a position-independent image's addresses.
            RelocKind::Abs32 => return Err(far(self, Reach::Abs32)),
            // Keep the signed PC bias in the displacement calculation. For example,
            // __dso_handle - 4 - P is valid even though __dso_handle is image address 0.
            RelocKind::Rel32 if self.image.platform.is_x86_64() && sec.class != Class::EhFrame => {
                let (t, name) = self.target(o, r.to, 0)?;
                if let Target::Rust { .. } = t {
                    return Err(LayoutError::RustDirectAddress { name, from });
                }
                let to = self.reached(t, o, s, r, name)?;
                let value = pc_rel32(place, to, r.addend).ok_or_else(|| far(self, Reach::Distance { place, to }))?;
                self.put32(place, value).ok_or(LayoutError::Overflow)?;
            }
            RelocKind::Rel32 | RelocKind::Rel64 | RelocKind::Delta32 { .. } | RelocKind::Delta64 { .. } => {
                let in_eh = matches!(sec.class, Class::EhFrame);
                let (to, minus) = match self.eh_delta(o, r)? {
                    Some((t, name)) => {
                        if !self.laid(t) {
                            return Err(LayoutError::Unplaced { name, from });
                        }
                        (self.address(t, o, name)?, place)
                    }
                    None => {
                        let (t, name) = self.target(o, r.to, r.addend)?;
                        if let Target::Rust { .. } = t {
                            return Err(LayoutError::RustDirectAddress { name, from });
                        }
                        let to = self.reached(t, o, s, r, name)?;
                        let minus = if let RelocKind::Delta32 { minus } | RelocKind::Delta64 { minus } = r.kind {
                            let (m, mname) = self.target(o, minus, 0)?;
                            self.reached(m, o, s, r, mname)?
                        } else {
                            place
                        };
                        (to, minus)
                    }
                };
                let width: u8 = if matches!(r.kind, RelocKind::Rel32 | RelocKind::Delta32 { .. }) {
                    let v = pc_rel32(minus, to, 0).ok_or_else(|| far(self, Reach::Distance { place: minus, to }))?;
                    self.put32(place, v).ok_or(LayoutError::Overflow)?;
                    4
                } else {
                    let Ok(delta) = i64::try_from(i128::from(to) - i128::from(minus)) else {
                        return Err(far(self, Reach::Distance { place: minus, to }));
                    };
                    self.put64(place, u64::from_ne_bytes(delta.to_ne_bytes())).ok_or(LayoutError::Overflow)?;
                    8
                };
                // Kept as data (Image::eh_pointers): an executable writer that moves the
                // eh_frame's bytes re-encodes the field from these two addresses (W9).
                if in_eh {
                    push(&mut self.image.eh_pointers, EhPointer { at: place, width, to, minus })?;
                }
            }
            RelocKind::Branch26 | RelocKind::CondBranch19 | RelocKind::TestBranch14 => {
                let dest = self.branch_dest(o, s, r, place)?;
                let i = insn(self)?;
                let (bits, shift) = if r.kind == RelocKind::Branch26 {
                    if i & B_OR_BL.0 != B_OR_BL.1 {
                        return Err(refuse_section);
                    }
                    (26, 0)
                } else if r.kind == RelocKind::CondBranch19 {
                    // Bit 4 distinguishes B.cond and BC.cond, both use imm19.
                    if i & (B_COND.0 & !0x10) != B_COND.1 && i & CB.0 != CB.1 {
                        return Err(refuse_section);
                    }
                    (19, 5)
                } else {
                    if i & 0x7e00_0000 != 0x3600_0000 { // TBZ or TBNZ
                        return Err(refuse_section);
                    }
                    (14, 5)
                };
                let patched = match branch(i, place, dest, bits, shift) {
                    Some(p) => p,
                    None if r.kind == RelocKind::Branch26 => {
                        let Ok(k) = self.veneers.binary_search(&dest) else { return Err(far(self, Reach::NoCell)) };
                        let veneer = row_at(self.veneers_at, STUB_LEN, k)?;
                        branch(i, place, veneer, bits, shift).ok_or_else(|| far(self, Reach::Distance { place, to: veneer }))?
                    }
                    None => return Err(far(self, Reach::Distance { place, to: dest })),
                };
                self.put32(place, patched).ok_or(LayoutError::Overflow)?;
            }
            RelocKind::Page21 | RelocKind::PageOff12 { .. } => {
                let (t, name) = self.target(o, r.to, r.addend)?;
                if let Target::Rust { .. } = t {
                    return Err(LayoutError::RustDirectAddress { name, from });
                }
                // An import's or an absolute symbol's address is not a place of this image; a
                // linker name's is (`___dso_handle`: the header, address 0).
                let to = self.reached(t, o, s, r, name)?;
                let i = insn(self)?;
                let patched = page_field(r.kind, i, place, to).map_err(|reach| far(self, reach))?;
                self.put32(place, patched).ok_or(LayoutError::Overflow)?;
            }
            RelocKind::GotPage21 | RelocKind::GotPageOff12 | RelocKind::GotRel32 | RelocKind::TlvPage21 | RelocKind::TlvPageOff12 => {
                let (t, _) = self.target(o, r.to, r.addend)?;
                let cell = self.plain_cell(t).ok_or_else(|| far(self, Reach::NoCell))?;
                let i = insn(self)?;
                let patched = if r.kind == RelocKind::GotRel32 {
                    pc_rel32(place, cell, 0).ok_or(Reach::Distance { place, to: cell })
                } else {
                    page_field(r.kind, i, place, cell)
                };
                let patched = patched.map_err(|reach| far(self, reach))?;
                self.put32(place, patched).ok_or(LayoutError::Overflow)?;
            }
            RelocKind::TlsDescPage21 | RelocKind::TlsDescLo12 | RelocKind::TlsDescAdd => {
                let (t, _) = self.target(o, r.to, r.addend)?;
                let pair = self.cell(Cell::TlsDesc(t)).ok_or_else(|| far(self, Reach::NoCell))?;
                let i = insn(self)?;
                let patched = page_field(r.kind, i, place, pair).map_err(|reach| far(self, reach))?;
                self.put32(place, patched).ok_or(LayoutError::Overflow)?;
            }
            // The `blr` of a TLS descriptor sequence: nothing to patch (no relaxation).
            RelocKind::TlsDescCall => {
                if !self.image.platform.is_x86_64() && place & 3 != 0 {
                    return Err(far(self, Reach::Misaligned { to: place, scale_log2: 2 }));
                }
            }
            RelocKind::TlsIePage21 | RelocKind::TlsIeLo12 => {
                let (t, _) = self.target(o, r.to, r.addend)?;
                let cell = self.cell(Cell::TlsIe(t)).ok_or_else(|| far(self, Reach::NoCell))?;
                let i = insn(self)?;
                let patched = page_field(r.kind, i, place, cell).map_err(|reach| far(self, reach))?;
                self.put32(place, patched).ok_or(LayoutError::Overflow)?;
            }
            RelocKind::TlsLeHi12 | RelocKind::TlsLeLo12 | RelocKind::TlsLe32 => return Err(LayoutError::TlsLocalExec { from }),
            RelocKind::Plt32 => {
                let (t, name) = self.target(o, r.to, 0)?;
                let dest = match t {
                    Target::Rust { .. } | Target::Import { .. } => self.stub(t)?.ok_or_else(|| far(self, Reach::NoCell))?,
                    Target::Place { object, section, .. } if self.sec(object, section).map(|x| x.class) == Some(Class::Lay(Region::Text)) => {
                        self.address(t, o, name)?
                    }
                    Target::Nonshared { .. } => self.address(t, o, name)?,
                    Target::Absolute(value) => return Err(far(self, Reach::Absolute(value))),
                    Target::Place { .. } | Target::Common { .. } | Target::Linker { .. } => return Err(far(self, Reach::NotCode)),
                };
                let patched = pc_rel32(place, dest, r.addend).ok_or_else(|| far(self, Reach::Distance { place, to: dest }))?;
                self.put32(place, patched).ok_or(LayoutError::Overflow)?;
            }
            RelocKind::GotPcRel32 => {
                let (t, _) = self.target(o, r.to, 0)?;
                let cell = self.plain_cell(t).ok_or_else(|| far(self, Reach::NoCell))?;
                let patched = pc_rel32(place, cell, r.addend).ok_or_else(|| far(self, Reach::Distance { place, to: cell }))?;
                self.put32(place, patched).ok_or(LayoutError::Overflow)?;
            }
            RelocKind::TlsIePcRel32 => {
                let (t, _) = self.target(o, r.to, 0)?;
                let cell = self.cell(Cell::TlsIe(t)).ok_or_else(|| far(self, Reach::NoCell))?;
                let patched = pc_rel32(place, cell, r.addend).ok_or_else(|| far(self, Reach::Distance { place, to: cell }))?;
                self.put32(place, patched).ok_or(LayoutError::Overflow)?;
            }
            RelocKind::TlsDescPcRel32 => {
                let (t, _) = self.target(o, r.to, 0)?;
                let pair = self.cell(Cell::TlsDesc(t)).ok_or_else(|| far(self, Reach::NoCell))?;
                let patched = pc_rel32(place, pair, r.addend).ok_or_else(|| far(self, Reach::Distance { place, to: pair }))?;
                self.put32(place, patched).ok_or(LayoutError::Overflow)?;
            }
        }
        Ok(())
    }

    /// Fills the GOT: a cell's value or fixup, an ELF TLS pair's or cell's dynamic relocation.
    fn fill_got(&mut self) -> Result<(), LayoutError<'a>> using alloc: Alloc<'_> {
        let mut k = 0;
        while k < self.cells.len() {
            let (c, at) = (*self.cells.get(k).ok_or(LayoutError::Overflow)?, *self.cell_at.get(k).ok_or(LayoutError::Overflow)?);
            k += 1;
            match c {
                Cell::Plain(t) => match t {
                    Target::Place { object, offset, .. } => {
                        let v = self.address(t, object, b"")?;
                        // A GOT entry is an address, untagged: an image place or refused.
                        let Some(address) = Addr56::new(v).filter(|a| a.get() <= self.image.end) else {
                            return Err(self.far_own(RelocKind::GotPage21, b"(a GOT entry)", Reach::Rebase { to: v, addend: offset, end: self.image.end }));
                        };
                        self.put64(at, v).ok_or(LayoutError::Overflow)?;
                        push(&mut self.image.fixups, Fixup { at, to: FixTo::Rebase { address, high8: 0 } })?;
                    }
                    Target::Common { offset, .. } | Target::Linker { offset, .. } | Target::Nonshared { offset, .. } => {
                        let v = self.address(t, 0, b"")?;
                        let to = if self.is_dso_handle(t) {
                            FixTo::DsoHandle
                        } else {
                            let Some(address) = Addr56::new(v).filter(|a| a.get() <= self.image.end) else {
                                return Err(self.far_own(RelocKind::GotPage21, b"(a GOT entry)", Reach::Rebase { to: v, addend: offset, end: self.image.end }));
                            };
                            FixTo::Rebase { address, high8: 0 }
                        };
                        self.put64(at, v).ok_or(LayoutError::Overflow)?;
                        push(&mut self.image.fixups, Fixup { at, to })?;
                    }
                    Target::Absolute(v) => self.put64(at, v).ok_or(LayoutError::Overflow)?,
                    Target::Import { index, addend } => push(&mut self.image.fixups, Fixup { at, to: FixTo::Import { index, addend } })?,
                    // Rust names use their word as the cell; `collect` never makes one.
                    Target::Rust { .. } => {}
                },
                Cell::TlsDesc(t) | Cell::TlsIe(t) => {
                    let outside = || {
                        let kind = if let Cell::TlsDesc(_) = c { RelocKind::TlsDescPage21 } else { RelocKind::TlsIePage21 };
                        self.far_own(kind, b"(a thread-local's GOT entry)", Reach::ThreadLocalOutside)
                    };
                    let offset = self.tls_offset(t).ok_or_else(outside)?;
                    let tls = if let Cell::TlsDesc(_) = c {
                        TlsReloc::Desc { got_at: at, offset }
                    } else {
                        TlsReloc::TpRel { got_at: at, offset }
                    };
                    push(&mut self.image.tls, tls)?;
                }
                Cell::DsoHandle => {
                    // Image header at address 0: rebased to `so_base` in standalone `.so`, or
                    // kept at `exe_base + 0` when merged into an executable (`native_merge`).
                    self.put64(at, 0).ok_or(LayoutError::Overflow)?;
                    push(&mut self.image.fixups, Fixup { at, to: FixTo::DsoHandle })?;
                }
            }
        }
        Ok(())
    }
}

pub fn lay<'a>(plan: &Plan<'a>, inputs: &[Input<'a>], layout: Layout, alloc: Alloc<'a>) -> Result<Image<'a>, LayoutError<'a>> {
    with alloc = alloc { lay_image(plan, inputs, layout) }
}

fn lay_image<'a>(plan: &Plan<'a>, inputs: &[Input<'a>], layout: Layout) -> Result<Image<'a>, LayoutError<'a>> using alloc: Alloc<'a> {
    let platform = layout.platform().ok_or(LayoutError::UnknownLayout { page: layout.page, header_reserve: layout.header_reserve })?;
    index32(plan.names.len())?;
    let words = index32(plan.words.len())?;
    // Build directly into the externally owned Image. Only scratch storage belongs to Lay.
    let image = Image {
        platform,
        regions: Vec::new(),
        bytes: Vec::new(),
        file_start: layout.header_reserve,
        end: 0,
        fixups: Vec::new(),
        tls: Vec::new(),
        imports: Vec::new(),
        exports: Vec::new(),
        words: Vec::new(),
        inits: 0,
        descriptor_at: 0,
        libraries: Vec::new(),
        unwind: Vec::new(),
        frames: Vec::new(),
        eh_pointers: Vec::new(),
    };
    let mut image = LinearGuard::new(image, |image| image.drop_with(alloc));
    let state = Lay {
        plan,
        inputs,
        image: &mut image,
        first: Vec::new(),
        secs: Vec::new(),
        eh: Vec::new(),
        pieces: Vec::new(),
        fdes: Vec::new(),
        stubs: Vec::new(),
        nonshared: Vec::new(),
        cells: Vec::new(),
        cell_at: Vec::new(),
        veneers: Vec::new(),
        commons: Vec::new(),
        section_runs: Vec::new(),
        regions: [(0, 0, 0); 12],
        stubs_at: 0,
        nonshared_at: 0,
        veneers_at: 0,
        words_at: 0,
        tls_start: 0,
    };
    let mut guard = LinearGuard::new(state, |state| state.drop_with(alloc));
    let me = &mut *guard;
    me.classify()?;
    me.merge_eh()?;
    me.collect()?;

    // The read-only segment.
    let mut at = me.place_text(layout.header_reserve)?;
    at = me.place(Region::Const, at)?;
    let eh_at = align(at, 3)?;
    at = me.set_region(Region::EhFrame, eh_at, index64(me.eh.len())?, 3)?;
    // The unwind index's size needs only the code's addresses and the counts; its contents
    // are written once the GOT and the data are placed.
    let unwind_len = me.unwind_len()?;
    at = me.set_region(Region::UnwindInfo, align(at, 2)?, unwind_len, 2)?;

    // The writable segment, on a new page.
    // Layout::platform admitted only the three known power-of-two page sizes.
    let page_log2 = u8::try_from(layout.page.trailing_zeros()).map_err(|cause| LayoutError::Integer { what: "page alignment", cause })?;
    let got_at = align(at, page_log2)?;
    let mut cell = got_at;
    let mut k = 0;
    while k < me.cells.len() {
        let c = *me.cells.get(k).ok_or(LayoutError::Overflow)?;
        let a = if let Cell::TlsDesc(_) = c { 4 } else { 3 };
        cell = align(cell, a)?;
        push(&mut me.cell_at, cell)?;
        cell = cell.checked_add(c.len()).ok_or(LayoutError::Overflow)?;
        k += 1;
    }
    let got_log2 = if me.cells.iter().any(|c| matches!(c, Cell::TlsDesc(_))) { 4 } else { 3 };
    at = me.set_region(Region::Got, got_at, cell - got_at, got_log2)?;
    // Data: on a new page after a non-empty Got (so a writer maps the Got alone, read-only once
    // bound: W4's `__DATA_CONST`, W5's `PT_GNU_RELRO`), the descriptor first, then the members'
    // data. An empty Got leaves `at` on its page already.
    let data_log2 = me.region_align(Region::Data)?;
    let data_page = align(at, page_log2)?;
    let descriptor_at = align(data_page, data_log2.max(3))?;
    me.regions.get_mut(ri(Region::Data)).ok_or(LayoutError::Overflow)?.2 = data_log2.max(3);
    // BNL2 (descriptor.rs): the descriptor, its names table (word order: rows, then the
    // bytes), its pointer rows (8-aligned), then the members' data.
    // BNL2 stores both the name offsets and lengths in 32 bits.
    let name_rows = NAME_ROW_LEN * u64::from(words);
    let mut names_len = name_rows;
    for w in plan.words.iter() {
        let offset = u32::try_from(names_len).map_err(|cause| LayoutError::Integer { what: "name table offset", cause })?;
        let len = index32(w.len())?;
        names_len = u64::from(offset) + u64::from(len);
    }
    let pointers = me.count_word_pointers()?;
    let name_at = descriptor_at.checked_add(DESCRIPTOR_LEN).ok_or(LayoutError::Overflow)?;
    let names_end = name_at.checked_add(names_len).ok_or(LayoutError::Overflow)?;
    let pointer_at = align(names_end, 3)?;
    let pointer_end = pointer_at.checked_add(POINTER_ROW_LEN * u64::from(pointers)).ok_or(LayoutError::Overflow)?;
    at = me.place(Region::Data, pointer_end)?;
    let data_end = at;
    me.set_region(Region::Data, descriptor_at, data_end.checked_sub(descriptor_at).ok_or(LayoutError::Overflow)?, data_log2.max(3))?;
    me.words_at = align(at, 3)?;
    at = me.set_region(Region::Words, me.words_at, 8 * u64::from(words), 3)?;
    at = me.place(Region::Inits, at)?;
    let (inits_at, init_bytes, _) = me.region(Region::Inits)?;
    let inits = u32::try_from(init_bytes / 8).map_err(|cause| LayoutError::Integer { what: "initializer count", cause })?;
    at = me.place(Region::ThreadVars, at)?;
    // The TLV template is ThreadData then ThreadZero: aligned to the larger of the two.
    let tls_log2 = me.region_align(Region::ThreadData)?.max(me.region_align(Region::ThreadZero)?);
    me.regions.get_mut(ri(Region::ThreadData)).ok_or(LayoutError::Overflow)?.2 = tls_log2;
    at = me.place(Region::ThreadData, at)?;
    let init_end = at;
    at = me.place(Region::ThreadZero, at)?;
    let (tls_at, tls_len, _) = me.region(Region::ThreadData)?;
    me.tls_start = if tls_len > 0 { tls_at } else { me.region(Region::ThreadZero)?.0 };
    at = me.place(Region::Zero, at)?;
    let zero_start = me.region(Region::Zero)?.0;
    // The winning commons, in name order, after the zero-fill sections.
    for (entry, (_, res)) in plan.names.iter().enumerate() {
        if let Resolution::Common { size, align_log2, .. } = *res {
            at = align(at, align_log2)?;
            push(&mut me.commons, (index32(entry)?, at))?;
            at = at.checked_add(size).ok_or(LayoutError::Overflow)?;
        }
    }
    let zero_log2 = me.region(Region::Zero)?.2;
    let end = me.set_region(Region::Zero, zero_start, at - zero_start, zero_log2)?;
    me.image.end = end;
    me.index_section_runs()?;

    // The file bytes, from the end of the header to the end of initialized data.
    let file_len = init_end.checked_sub(layout.header_reserve).ok_or(LayoutError::Overflow)?;
    let file_len = usize::try_from(file_len).map_err(|cause| LayoutError::Integer { what: "file length", cause })?;
    // Even a tiny object can demand gigabytes of padding through sh_addralign.
    // Budget for page gaps and generated tables, then grow with actual input bytes.
    // Virtual zero-fill is deliberately outside this initialized-file budget.
    // A budget above usize::MAX admits every representable length. The separate
    // isize check still bounds the allocation on narrower hosts.
    let budget = inputs.iter().fold(16usize << 20, |limit, input| {
        limit.saturating_add(input.bytes.len().saturating_mul(4))
    });
    if file_len > budget || isize::try_from(file_len).is_err() {
        return Err(LayoutError::Overflow);
    }
    me.image.bytes.try_reserve_exact(file_len)?;
    me.image.bytes.try_resize(file_len, 0)?;
    for (o, pulled) in plan.objects.iter().enumerate() {
        for (s, sec) in pulled.object.sections.iter().enumerate() {
            // Every section has a row (classify made one per section).
            let o = index32(o)?;
            let s = index32(s)?;
            let x = me.sec(o, s).ok_or(LayoutError::Overflow)?;
            if matches!(x.class, Class::Lay(region) if !matches!(region, Region::ThreadZero | Region::Zero)) {
                me.put_bytes(x.at, sec.bytes).ok_or(LayoutError::Overflow)?;
            }
        }
    }
    let eh_offset = eh_at.checked_sub(layout.header_reserve).ok_or(LayoutError::Overflow)?;
    let eh_start = usize::try_from(eh_offset).map_err(|cause| LayoutError::Integer { what: "eh_frame offset", cause })?;
    let eh_end = eh_start.checked_add(me.eh.len()).ok_or(LayoutError::Overflow)?;
    write_bytes(&mut me.image.bytes, eh_start, &me.eh).ok_or(LayoutError::Overflow)?;
    // Stubs: a word's stub loads its word; an import's loads its GOT cell.
    let mut k = 0;
    while k < me.stubs.len() {
        let t = *me.stubs.get(k).ok_or(LayoutError::Overflow)?;
        let stub_at = row_at(me.stubs_at, STUB_LEN, k)?;
        k += 1;
        // `collect` made a cell for every import a stub loads.
        let Some(cell) = me.plain_cell(t) else {
            return Err(LayoutError::Unplaced { name: b"", from: me.origin(0)? });
        };
        let wrote = if platform.is_x86_64() {
            me.write_x64_stub(stub_at, cell)
        } else {
            me.write_x16(stub_at, X16_LDR, cell, 3)
        };
        if wrote.is_none() {
            let kind = if platform.is_x86_64() { RelocKind::GotPcRel32 } else { RelocKind::Page21 };
            return Err(me.far_own(kind, b"(a stub)", Reach::Distance { place: stub_at, to: cell }));
        }
    }
    // Linux glibc `libc_nonshared.a` stubs: load this image's `__dso_handle` from its rebased
    // GOT cell (`Cell::DsoHandle`, invariant under `native_merge::merge_elf` shifts) and tail-call
    // the resolved backing symbol (pulled object -> Rust word -> `libc.so.6` import).
    let mut nonshared_cur = me.nonshared_at;
    let mut k = 0;
    while k < me.nonshared.len() {
        let &(stub, backing) = me.nonshared.get(k).ok_or(LayoutError::Overflow)?;
        k += 1;
        let cell = me.plain_cell(backing).ok_or(LayoutError::Unplaced { name: stub.backing(), from: NONSHARED_ORIGIN })?;
        if platform.is_x86_64() {
            let tail_at = if stub.needs_dso_handle() {
                let dso_cell = me
                    .cell(Cell::DsoHandle)
                    .ok_or(LayoutError::Unplaced { name: b"__dso_handle", from: NONSHARED_ORIGIN })?;
                match stub {
                    // mov rcx, [rip + dso_got] (arg4); jmp [rip + __register_atfork_got]; int3 * 3
                    NonsharedStub::PthreadAtfork => {
                        if me.write_x64_mov_rip(nonshared_cur, 0x48, 0x0D, dso_cell).is_none() {
                            return Err(me.far_nonshared(b"(nonshared __dso_handle)", Reach::Distance { place: nonshared_cur, to: dso_cell }));
                        }
                        nonshared_cur + 7
                    }
                    // xor esi, esi (arg2 = NULL); mov rdx, [rip + dso_got] (arg3); jmp [rip + __cxa_atexit_got]; int3
                    NonsharedStub::Atexit => {
                        me.put_bytes(nonshared_cur, &[0x31, 0xF6]).ok_or(LayoutError::Overflow)?;
                        if me.write_x64_mov_rip(nonshared_cur + 2, 0x48, 0x15, dso_cell).is_none() {
                            return Err(me.far_nonshared(b"(nonshared __dso_handle)", Reach::Distance { place: nonshared_cur + 2, to: dso_cell }));
                        }
                        nonshared_cur + 9
                    }
                    // mov rsi, [rip + dso_got] (arg2); jmp [rip + __cxa_at_quick_exit_got]; int3 * 3
                    NonsharedStub::AtQuickExit => {
                        if me.write_x64_mov_rip(nonshared_cur, 0x48, 0x35, dso_cell).is_none() {
                            return Err(me.far_nonshared(b"(nonshared __dso_handle)", Reach::Distance { place: nonshared_cur, to: dso_cell }));
                        }
                        nonshared_cur + 7
                    }
                    NonsharedStub::StackChkFailLocal => nonshared_cur,
                }
            } else {
                nonshared_cur
            };
            if me.write_x64_jmp_got(tail_at, cell).is_none() {
                return Err(me.far_nonshared(b"(a nonshared stub)", Reach::Distance { place: tail_at, to: cell }));
            }
            let end_at = nonshared_cur + stub.len_for(platform);
            let mut pad_at = tail_at + 6;
            while pad_at < end_at {
                me.put_bytes(pad_at, &[0xCC]).ok_or(LayoutError::Overflow)?;
                pad_at += 1;
            }
            nonshared_cur = end_at;
        } else {
            let tail_at = if stub.needs_dso_handle() {
                let dso_cell = me
                    .cell(Cell::DsoHandle)
                    .ok_or(LayoutError::Unplaced { name: b"__dso_handle", from: NONSHARED_ORIGIN })?;
                let (load_at, adrp, ldr, next_at) = match stub {
                    NonsharedStub::PthreadAtfork => (nonshared_cur, ADRP_X3, LDR_X3, nonshared_cur + 8),
                    NonsharedStub::Atexit => {
                        me.put32(nonshared_cur, MOVZ_X1_0).ok_or(LayoutError::Overflow)?;
                        (nonshared_cur + 4, ADRP_X2, LDR_X2, nonshared_cur + 12)
                    }
                    NonsharedStub::AtQuickExit => (nonshared_cur, ADRP_X1, LDR_X1, nonshared_cur + 8),
                    NonsharedStub::StackChkFailLocal => (nonshared_cur, ADRP_X1, LDR_X1, nonshared_cur),
                };
                if me.write_got_load(load_at, adrp, ldr, dso_cell).is_none() {
                    return Err(me.far_nonshared(b"(nonshared __dso_handle)", Reach::Distance { place: load_at, to: dso_cell }));
                }
                next_at
            } else {
                nonshared_cur
            };
            if me.write_x16(tail_at, X16_LDR, cell, 3).is_none() {
                return Err(me.far_nonshared(b"(a nonshared stub)", Reach::Distance { place: tail_at, to: cell }));
            }
            nonshared_cur += stub.len_for(platform);
        }
    }
    let mut k = 0;
    while k < me.veneers.len() {
        let dest = *me.veneers.get(k).ok_or(LayoutError::Overflow)?;
        let veneer_at = row_at(me.veneers_at, STUB_LEN, k)?;
        k += 1;
        if me.write_x16(veneer_at, X16_ADD, dest, 0).is_none() {
            return Err(me.far_own(RelocKind::Page21, b"(a veneer)", Reach::Distance { place: veneer_at, to: dest }));
        }
    }
    // The descriptor (BNL2, descriptor.rs): image-relative numbers, so it needs no fixup.
    let descriptor = Descriptor {
        magic: DESCRIPTOR_MAGIC,
        words,
        inits,
        pointers,
        word_at: me.words_at,
        init_at: inits_at,
        pointer_at,
        name_at,
    };
    let d = descriptor.to_bytes();
    me.put_bytes(descriptor_at, &d).ok_or(LayoutError::Overflow)?;
    // The names table: row k is (offset from `name_at`, length) of word k's name.
    // The sizing pass checked each offset and length against its BNL2 field.
    let mut text = name_rows;
    for (k, w) in plan.words.iter().enumerate() {
        let row = row_at(name_at, NAME_ROW_LEN, k)?;
        let offset = u32::try_from(text).map_err(|cause| LayoutError::Integer { what: "name text offset", cause })?;
        let len = index32(w.len())?;
        me.put32(row, offset).ok_or(LayoutError::Overflow)?;
        me.put32(row + 4, len).ok_or(LayoutError::Overflow)?;
        me.put_bytes(name_at.checked_add(text).ok_or(LayoutError::Overflow)?, w).ok_or(LayoutError::Overflow)?;
        text += u64::from(len);
    }

    // Every relocation, then the GOT.
    let mut sites = LinearGuard::new(Vec::<(u32, u32, u32)>::new(), |v| v.drop_with(alloc));
    me.each_reloc(|_, o, s, index, _| push(&mut sites, (o, s, index)).map_err(LayoutError::from))?;
    for &(o, s, index) in sites.iter() {
        let obj = &plan.objects.get(slot(o)?).ok_or(LayoutError::Overflow)?.object;
        let r = obj.relocs.get(slot(index)?)
            .ok_or(LayoutError::Overflow)?;
        me.apply(o, s, r)?;
    }
    me.fill_got()?;
    // BNL2's pointer rows: each `FixTo::Word` cell (C data holding a Rust function's address),
    // sorted by cell; the launcher writes each with its word's slot thunk (one address per
    // function).
    let mut rows = LinearGuard::new(Vec::<(u64, u32)>::new(), |v| v.drop_with(alloc));
    for f in me.image.fixups.iter() {
        if let FixTo::Word { index } = f.to {
            push(&mut rows, (f.at, index))?;
        }
    }
    let found = index32(rows.len())?;
    if found != pointers {
        return Err(LayoutError::PointerRows { counted: pointers, found });
    }
    rows.sort_unstable();
    for (k, &(cell, word)) in rows.iter().enumerate() {
        let row = row_at(pointer_at, POINTER_ROW_LEN, k)?;
        me.put64(row, cell).ok_or(LayoutError::Overflow)?;
        me.put32(row + 8, word).ok_or(LayoutError::Overflow)?;
        me.put32(row + 12, 0).ok_or(LayoutError::Overflow)?;
    }

    // The unwind index, now that every address is known; its rows are also kept as data
    // (Image::unwind) for an executable writer's one `__unwind_info` (W9).
    let unwind_at = me.region(Region::UnwindInfo)?.0;
    if unwind_len > 0 {
        let mut out = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(alloc));
        let capacity = usize::try_from(unwind_len).map_err(|cause| LayoutError::Integer { what: "unwind index length", cause })?;
        if capacity > file_len {
            return Err(LayoutError::Overflow);
        }
        out.try_reserve_exact(capacity)?;
        let written = match platform {
            Platform::MacosArm64 => {
                let mut rows = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
                me.rows(true, &mut rows)?;
                me.image.unwind.try_reserve_exact(rows.len())?;
                for (row, _) in rows.iter() {
                    push(&mut me.image.unwind, *row)?;
                }
                out.try_resize(capacity, 0)?;
                let mut cursor = Some(0usize);
                unwind::write_unwind_info(&me.image.unwind, |word| {
                    cursor = cursor.and_then(|at| {
                        let bytes = word.to_le_bytes();
                        let end = at.checked_add(bytes.len())?;
                        if end <= capacity {
                            write_bytes(&mut out, at, &bytes)?;
                        }
                        Some(end)
                    });
                }).map_err(|e| me.unwind_error(&rows, e))?;
                index64(cursor.ok_or(LayoutError::Overflow)?)?
            }
            Platform::LinuxArm64 | Platform::LinuxX86_64 => {
                let eh = me.image.bytes.get(eh_start..eh_end).ok_or(LayoutError::Overflow)?;
                unwind::eh_frame_hdr(eh, eh_at, unwind_at, &mut out).map_err(|e| me.unwind_error(&[], e))?;
                index64(out.len())?
            }
        };
        if written != unwind_len {
            return Err(LayoutError::Remeasured { what: "the unwind index", measured: unwind_len, written });
        }
        me.put_bytes(unwind_at, &out).ok_or(LayoutError::Overflow)?;
    }

    // What the writers bind and export.
    for name in plan.imports.iter() {
        push(&mut me.image.imports, Import { name: *name, weak: false })?;
    }
    for (_, res) in plan.names.iter() {
        if let Resolution::Import { index, weak } = *res {
            me.image.imports.get_mut(slot(index)?).ok_or(LayoutError::Overflow)?.weak = weak;
        }
    }
    for (entry, (name, res)) in plan.names.iter().enumerate() {
        let t = match *res {
            Resolution::Defined { object, symbol } => {
                let obj = &plan.objects.get(slot(object)?).ok_or(LayoutError::Overflow)?.object;
                let def = obj.symbols.get(slot(symbol)?)
                    .ok_or(LayoutError::Overflow)?.def;
                let Some(t @ Target::Place { .. }) = Lay::def_target(object, def, 0)? else {
                    continue;
                };
                t
            }
            Resolution::Common { .. } => Target::Common { entry: index32(entry)?, offset: 0 },
            // Export section boundary symbols (`__start_<sec>`/`__stop_<sec>`, `section$start$`/`section$end$`)
            // so Rust callers / `native_merge` / `dlsym` can observe native custom section bounds.
            // Header/DSO/segment linker names stay image-internal (`___dso_handle` is private extern).
            Resolution::Linker if matches!(crate::synthetic::of(platform, *name), Some(crate::synthetic::Synthetic::Section { .. })) => {
                Target::Linker { entry: index32(entry)?, offset: 0 }
            }
            // Synthesized `libc_nonshared.a` stubs are exported below under every non-overridden
            // alias in `stub.export_names()`.
            Resolution::Nonshared { .. } | Resolution::Rust { .. } | Resolution::Import { .. } | Resolution::Linker => continue,
        };
        let o = if let Target::Place { object, .. } = t { object } else { 0 };
        let at = me.address(t, o, *name)?;
        push(&mut me.image.exports, (*name, at))?;
    }
    for &(stub, _) in me.nonshared.iter() {
        let at = me.nonshared_addr(stub).ok_or(LayoutError::Overflow)?;
        for &alias in stub.export_names() {
            let overridden = plan
                .names
                .binary_search_by_key(&alias, |&(n, _)| n)
                .ok()
                .and_then(|i| plan.names.get(i))
                .map_or(false, |&(_, r)| !matches!(r, Resolution::Nonshared { .. }));
            if !overridden {
                push(&mut me.image.exports, (alias, at))?;
            }
        }
    }
    push(&mut me.image.exports, (descriptor_name(platform), descriptor_at))?;
    me.image.exports.sort_unstable_by(|a, b| a.0.cmp(b.0));
    me.image.words.try_extend_from_slice(&plan.words)?;
    me.image.libraries.try_extend_from_slice(&plan.libraries)?;
    for region in REGIONS {
        let (at, len, align_log2) = me.region(region)?;
        push(&mut me.image.regions, Placed { region, at, len, align_log2 })?;
    }
    // The FDEs as data (Image::frames): record range in the EhFrame region, code range.
    for k in 0..me.fdes.len() {
        let fde = *me.fdes.get(k).ok_or(LayoutError::Overflow)?;
        let Target::Place { object, section, .. } = fde.function else {
            return Err(LayoutError::Unwind { from: me.origin(0)?, why: "an FDE whose pc_begin names no place of the image" });
        };
        let start = me.address(fde.function, object, b"")?;
        let (text, text_len, _) = me.region(Region::Text)?;
        let end = start.checked_add(u64::from(fde.range)).ok_or(LayoutError::Overflow)?;
        if me.sec(object, section).map(|s| s.class) != Some(Class::Lay(Region::Text)) || start < text || end > text.checked_add(text_len).ok_or(LayoutError::Overflow)? {
            return Err(LayoutError::Unwind { from: me.origin(object)?, why: "an FDE's function range lies outside the text region" });
        }
        let at = eh_at.checked_add(u64::from(fde.out)).ok_or(LayoutError::Overflow)?;
        let len = me.get32(at)?.checked_add(4).ok_or(LayoutError::Overflow)?;
        push(&mut me.image.frames, Frame { at, len, start, range: fde.range })?;
    }
    me.image.frames.sort_unstable_by_key(|f| f.at);
    me.image.eh_pointers.sort_unstable_by_key(|p| p.at);
    me.image.fixups.sort_unstable_by_key(|f| f.at);
    me.image.tls.sort_unstable_by_key(|t| match *t {
        TlsReloc::Desc { got_at, .. } | TlsReloc::TpRel { got_at, .. } => got_at,
    });
    me.image.inits = inits;
    me.image.descriptor_at = descriptor_at;
    drop(guard);
    Ok(LinearGuard::dismiss(image))
}

#[cfg(test)]
mod x86_64_tests {
    use super::*;
    use crate::object::{self, ReadError};
    use crate::resolve::{Input, InputKind, Origin, plan};
    use blaze_hash::FixedState;

    const EM_X86_64: u16 = 62;
    const EM_AARCH64: u16 = 183;
    const R_X86_64_64: u32 = 1;
    const R_X86_64_PC32: u32 = 2;
    const R_X86_64_PLT32: u32 = 4;
    const R_X86_64_GOTPCREL: u32 = 9;
    const R_X86_64_GOTTPOFF: u32 = 22;
    const R_X86_64_TPOFF32: u32 = 23;

    type Buffer<T> = LinearGuard<Vec<T>, fn(Vec<T>)>;

    fn buffer<T>() -> Buffer<T> {
        Buffer::new(Vec::new(), |v| v.drop_with(blaze_own::testing::heap().alloc()))
    }

    struct ElfObjBuilder {
        machine: u16,
        text: Buffer<u8>,
        rodata: Buffer<u8>,
        data: Buffer<u8>,
        tdata: Buffer<u8>,
        syms: Buffer<(&'static str, u8, u16, u64, u64)>,
        text_relas: Buffer<(u64, u32, u32, i64)>,
        data_relas: Buffer<(u64, u32, u32, i64)>,
        // Each x86-64 initializer section holds one pointer to a symbol.
        init_arrays: Buffer<(&'static str, u32)>,
    }

    impl ElfObjBuilder {
        fn new(machine: u16) -> Self {
            Self {
                machine,
                text: buffer(),
                rodata: buffer(),
                data: buffer(),
                tdata: buffer(),
                syms: buffer(),
                text_relas: buffer(),
                data_relas: buffer(),
                init_arrays: buffer(),
            }
        }

        fn sym(&mut self, name: &'static str, bind: u8, typ: u8, shndx: u16, value: u64, size: u64) -> u32 using alloc: Alloc<'_> {
            self.syms.push((name, (bind << 4) | typ, shndx, value, size));
            u32::try_from(self.syms.len()).expect("sym idx")
        }

        fn build(&self) -> Buffer<u8> using alloc: Alloc<'_> {
            // Sections:
            // 0: NULL, 1: .text, 2: .rodata, 3: .data, 4: .tdata,
            // 5: .rela.text, 6: .rela.data, 7: .symtab, 8: .strtab, 9: .shstrtab
            // 10 onward: pairs of initializer and relocation sections.
            let mut shstrtab = buffer();
            shstrtab.extend_from_slice(b"\0.text\0.rodata\0.data\0.tdata\0.rela.text\0.rela.data\0.symtab\0.strtab\0.shstrtab\0");
            let mut strtab = buffer();
            strtab.push(0);
            let mut symtab = buffer();
            symtab.extend_from_slice(&[0u8; 24]); // null sym
            for (name, info, shndx, value, size) in self.syms.iter() {
                let name_off = u32::try_from(strtab.len()).expect("strtab off");
                strtab.extend_from_slice(name.as_bytes());
                strtab.push(0);
                symtab.extend_from_slice(&name_off.to_le_bytes());
                symtab.push(*info);
                symtab.push(0);
                symtab.extend_from_slice(&shndx.to_le_bytes());
                symtab.extend_from_slice(&value.to_le_bytes());
                symtab.extend_from_slice(&size.to_le_bytes());
            }
            let encode_relas = |relas: &[(u64, u32, u32, i64)]| -> Buffer<u8> {
                let mut buf = buffer();
                for &(off, sym, kind, addend) in relas {
                    buf.extend_from_slice(&off.to_le_bytes());
                    let info = (u64::from(sym) << 32) | u64::from(kind);
                    buf.extend_from_slice(&info.to_le_bytes());
                    buf.extend_from_slice(&addend.to_le_bytes());
                }
                buf
            };
            let rela_text = encode_relas(&self.text_relas);
            let rela_data = encode_relas(&self.data_relas);

            let mut out = buffer();
            out.extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
            out.extend_from_slice(&1u16.to_le_bytes()); // ET_REL
            out.extend_from_slice(&self.machine.to_le_bytes());
            out.extend_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
            out.extend_from_slice(&0u64.to_le_bytes()); // e_entry
            out.extend_from_slice(&0u64.to_le_bytes()); // e_phoff
            let shoff_at = out.len();
            out.extend_from_slice(&0u64.to_le_bytes()); // e_shoff placeholder
            out.extend_from_slice(&0u32.to_le_bytes()); // e_flags
            out.extend_from_slice(&64u16.to_le_bytes()); // e_ehsize
            out.extend_from_slice(&0u16.to_le_bytes()); // e_phentsize
            out.extend_from_slice(&0u16.to_le_bytes()); // e_phnum
            out.extend_from_slice(&64u16.to_le_bytes()); // e_shentsize
            let shnum = u16::try_from(10 + 2 * self.init_arrays.len()).expect("section count");
            out.extend_from_slice(&shnum.to_le_bytes()); // e_shnum
            out.extend_from_slice(&9u16.to_le_bytes()); // e_shstrndx

            let append = |out: &mut Vec<u8>, data: &[u8], align: usize| -> (u64, u64) {
                while out.len() % align != 0 {
                    out.push(0);
                }
                let off = u64::try_from(out.len()).expect("off");
                out.extend_from_slice(data);
                (off, u64::try_from(data.len()).expect("len"))
            };

            let (text_off, text_len) = append(&mut out, &self.text, 16);
            let (ro_off, ro_len) = append(&mut out, &self.rodata, 8);
            let (data_off, data_len) = append(&mut out, &self.data, 8);
            let (tdata_off, tdata_len) = append(&mut out, &self.tdata, 8);
            let (rt_off, rt_len) = append(&mut out, &rela_text, 8);
            let (rd_off, rd_len) = append(&mut out, &rela_data, 8);
            let (sym_off, sym_len) = append(&mut out, &symtab, 8);
            let (str_off, str_len) = append(&mut out, &strtab, 1);
            let mut init_headers = buffer();
            for &(name, sym) in self.init_arrays.iter() {
                let rela_name = u32::try_from(shstrtab.len()).expect("section name");
                shstrtab.extend_from_slice(b".rela");
                let init_name = u32::try_from(shstrtab.len()).expect("initializer name");
                shstrtab.extend_from_slice(name.as_bytes());
                shstrtab.push(0);
                let (init_off, _) = append(&mut out, &[0; 8], 8);
                let rela = encode_relas(&[(0, sym, R_X86_64_64, 0)]);
                let (rela_off, _) = append(&mut out, &rela, 8);
                init_headers.push((init_name, init_off, rela_name, rela_off));
            }
            let (shstr_off, shstr_len) = append(&mut out, &shstrtab, 1);

            while out.len() % 8 != 0 {
                out.push(0);
            }
            let shoff = u64::try_from(out.len()).expect("shoff");
            out[shoff_at..shoff_at + 8].copy_from_slice(&shoff.to_le_bytes());

            let push_shdr = |out: &mut Vec<u8>, name: u32, kind: u32, flags: u64, off: u64, size: u64, link: u32, info: u32, align: u64, entsize: u64| {
                out.extend_from_slice(&name.to_le_bytes());
                out.extend_from_slice(&kind.to_le_bytes());
                out.extend_from_slice(&flags.to_le_bytes());
                out.extend_from_slice(&0u64.to_le_bytes()); // sh_addr
                out.extend_from_slice(&off.to_le_bytes());
                out.extend_from_slice(&size.to_le_bytes());
                out.extend_from_slice(&link.to_le_bytes());
                out.extend_from_slice(&info.to_le_bytes());
                out.extend_from_slice(&align.to_le_bytes());
                out.extend_from_slice(&entsize.to_le_bytes());
            };
            push_shdr(&mut out, 0, 0, 0, 0, 0, 0, 0, 0, 0); // 0: NULL
            push_shdr(&mut out, 1, 1, 0x6, text_off, text_len, 0, 0, 16, 0); // 1: .text
            push_shdr(&mut out, 7, 1, 0x2, ro_off, ro_len, 0, 0, 8, 0); // 2: .rodata
            push_shdr(&mut out, 15, 1, 0x3, data_off, data_len, 0, 0, 8, 0); // 3: .data
            push_shdr(&mut out, 21, 1, 0x403, tdata_off, tdata_len, 0, 0, 8, 0); // 4: .tdata
            push_shdr(&mut out, 28, 4, 0, rt_off, rt_len, 7, 1, 8, 24); // 5: .rela.text
            push_shdr(&mut out, 39, 4, 0, rd_off, rd_len, 7, 3, 8, 24); // 6: .rela.data
            push_shdr(&mut out, 50, 2, 0, sym_off, sym_len, 8, 1, 8, 24); // 7: .symtab
            push_shdr(&mut out, 58, 3, 0, str_off, str_len, 0, 0, 1, 0); // 8: .strtab
            push_shdr(&mut out, 66, 3, 0, shstr_off, shstr_len, 0, 0, 1, 0); // 9: .shstrtab
            for (i, &(name, off, rela_name, rela_off)) in init_headers.iter().enumerate() {
                let target = u32::try_from(10 + 2 * i).expect("initializer index");
                push_shdr(&mut out, name, 14, 0x3, off, 8, 0, 0, 8, 8); // SHT_INIT_ARRAY
                push_shdr(&mut out, rela_name, 4, 0, rela_off, 24, 7, target, 8, 24);
            }
            out
        }
    }

    #[test]
    fn elf_tls_flags_and_symbol_extents() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = ElfObjBuilder::new(EM_X86_64);
        let mut bytes = with alloc = alloc {
            b.data.push(1);
            b.sym("end", 1, 6, 3, 1, 0);
            b.build()
        };
        let shoff = usize::try_from(u64::from_le_bytes(bytes[40..48].try_into().expect("e_shoff"))).expect("index");
        let flags = shoff + 3 * 64 + 8;
        bytes[flags..flags + 8].copy_from_slice(&0x403u64.to_le_bytes());
        let obj = with alloc = alloc { object::read(Platform::LinuxX86_64, &bytes).expect("zero-sized TLS endpoint") };
        let obj = LinearGuard::new(obj, |value| value.drop_with(alloc));
        assert_eq!(obj.sections[3].kind, SectionKind::ThreadData);

        let bad = with alloc = alloc {
            b.sym("past_end", 1, 1, 3, 1, u64::MAX);
            b.build()
        };
        let result = with alloc = alloc { object::read(Platform::LinuxX86_64, &bad) };
        match result {
            Ok(object) => {
                object.drop_with(alloc);
                panic!("accepted a symbol extending past its section");
            }
            Err(error) => assert!(matches!(error, ReadError::Malformed { what: "an elf symbol extends past its section", .. })),
        }
    }

    #[test]
    fn tlv_descriptors_require_complete_fixup_pairs() {
        let alloc = blaze_own::testing::heap().alloc();
        for (size, paired) in [(16usize, false), (24, false), (24, true)] {
            let bytes = with alloc = alloc {
                let mut b = ElfObjBuilder::new(EM_AARCH64);
                b.data.resize(size, 0);
                if paired {
                    b.tdata.push(1);
                    let thunk = b.sym("__tlv_bootstrap", 1, 0, 0, 0, 0);
                    let var = b.sym("var", 0, 6, 4, 0, 1);
                    b.data_relas.push((0, thunk, 257, 0)); // R_AARCH64_ABS64
                    b.data_relas.push((16, var, 257, 0));
                }
                b.build()
            };
            let inputs = ["first.o", "second.o"].map(|file| Input { from: Origin { package: "test", file }, kind: InputKind::Object, bytes: &bytes });
            let wanted = crate::resolve::Wanted { roots: &[], rust: &[], libraries: &[] };
            let resolved = plan(Platform::LinuxArm64, &inputs, wanted, FixedState, alloc).expect("resolve");
            let mut resolved = LinearGuard::new(resolved, |value| value.drop_with(alloc));
            for pulled in resolved.objects.iter_mut() {
                let data = pulled.object.sections.get_mut(3).expect("data");
                data.kind = SectionKind::ThreadVars;
                data.align_log2 = 4; // A second complete descriptor would need eight padding bytes.
            }
            match lay(&resolved, &inputs, Layout::MACOS_ARM64, alloc) {
                Ok(image) => {
                    image.drop_with(alloc);
                    panic!("accepted incomplete or misaligned TLV descriptors");
                }
                Err(error) => assert!(matches!(error, LayoutError::Section { name: b".data", .. })),
            }
        }
    }

    #[test]
    fn descriptor_export_has_one_definition() {
        let alloc = blaze_own::testing::heap().alloc();
        let bytes = with alloc = alloc {
            let mut b = ElfObjBuilder::new(EM_X86_64);
            b.text.push(0xc3);
            b.sym("__blaze_native_v1", 1, 2, 1, 0, 1);
            b.build()
        };
        let from = Origin { package: "test", file: "collision.o" };
        let inputs = [Input { from, kind: InputKind::Object, bytes: &bytes }];
        let wanted = crate::resolve::Wanted { roots: &[], rust: &[], libraries: &[] };
        match plan(Platform::LinuxX86_64, &inputs, wanted, FixedState, alloc) {
            Err(crate::resolve::ResolveError::Duplicate { name, second, .. }) => {
                assert_eq!(name, b"__blaze_native_v1");
                assert_eq!(second, from);
            }
            Err(error) => panic!("unexpected resolution error: {error:?}"),
            Ok(resolved) => {
                resolved.drop_with(alloc);
                panic!("accepted a second descriptor export");
            }
        }
    }

    #[test]
    fn oversized_section_padding_is_refused_before_materializing() {
        let alloc = blaze_own::testing::heap().alloc();
        let bytes = with alloc = alloc {
            let mut b = ElfObjBuilder::new(EM_X86_64);
            b.text.push(0xc3);
            b.build()
        };
        let inputs = [Input { from: Origin { package: "test", file: "padding.o" }, kind: InputKind::Object, bytes: &bytes }];
        let wanted = crate::resolve::Wanted { roots: &[], rust: &[], libraries: &[] };
        let resolved = plan(Platform::LinuxX86_64, &inputs, wanted, FixedState, alloc).expect("resolve");
        let mut resolved = LinearGuard::new(resolved, |value| value.drop_with(alloc));
        resolved.objects.get_mut(0).expect("object").object.sections.get_mut(1).expect("text").align_log2 = 25;
        match lay(&resolved, &inputs, Layout::LINUX_X86_64, alloc) {
            Ok(image) => {
                image.drop_with(alloc);
                panic!("32 MiB padding for a one-byte section");
            }
            Err(error) => assert_eq!(error, LayoutError::Overflow),
        }
    }

    #[test]
    fn relocation_fields_reject_overflow_and_unaligned_instruction_sites() {
        assert_eq!(align(u64::MAX - 7, 3), Ok(u64::MAX - 7));
        assert_eq!(align(u64::MAX - 6, 3), Err(LayoutError::Overflow));
        assert_eq!(align(0, 64), Err(LayoutError::Overflow));
        assert_eq!(pc_rel32(0x1000, 0, -4), Some(u32::from_ne_bytes((-0x1004i32).to_ne_bytes())));
        let def = Def::In { section: 1, offset: 1 };
        assert_eq!(Lay::def_target(0, def, i64::MAX), Err(LayoutError::Overflow));
        assert_eq!(Lay::def_target(0, Def::Absolute(u64::MAX), 1), Err(LayoutError::Overflow));
        assert_eq!(Lay::def_target(0, def, -1), Ok(Some(Target::Place { object: 0, section: 1, offset: 0 })));
        let low = RelocKind::PageOff12 { scale_log2: 0 };
        assert_eq!(page_field(low, X16_ADD, 2, 0), Err(Reach::Distance { place: 2, to: 0 }));
        assert_eq!(page_field(low, X16_ADD, 4, 0), Ok(X16_ADD));
    }

    #[test]
    fn arm64_branch_alignment_precedes_veneer_selection() {
        let alloc = blaze_own::testing::heap().alloc();
        for (offset, target) in [(0usize, 2), (2, 6), (0, 4)] {
            let bytes = with alloc = alloc {
                let mut b = ElfObjBuilder::new(EM_AARCH64);
                b.text.resize(12, 0);
                b.text[offset..offset + 4].copy_from_slice(&0x9400_0000u32.to_le_bytes());
                let callee = b.sym("callee", 1, 2, 1, target, 4);
                b.text_relas.push((u64::try_from(offset).expect("site"), callee, 283, 0)); // R_AARCH64_CALL26
                b.build()
            };
            let inputs = [Input { from: Origin { package: "test", file: "branch.o" }, kind: InputKind::Object, bytes: &bytes }];
            let wanted = crate::resolve::Wanted { roots: &[], rust: &[], libraries: &[] };
            let resolved = plan(Platform::LinuxArm64, &inputs, wanted, FixedState, alloc).expect("resolve");
            let resolved = LinearGuard::new(resolved, |value| value.drop_with(alloc));
            let result = lay(&resolved, &inputs, Layout::LINUX_ARM64, alloc);
            match result {
                Ok(image) => {
                    image.drop_with(alloc);
                    assert_eq!(target, 4, "misaligned branch must fail");
                }
                Err(err) => {
                    assert_ne!(target, 4, "aligned branch failed: {err:?}");
                    assert!(matches!(err, LayoutError::OutOfRange(Far {
                        kind: RelocKind::Branch26,
                        reach: Reach::Distance { .. },
                        ..
                    })));
                }
            }
        }
    }

    #[test]
    fn elf_init_array_priorities_are_decimal_u16() {
        for (name, expected) in [
            (".init_array.0", Some(0)),
            (".init_array.00098", Some(98)),
            (".init_array.101", Some(101)),
            (".init_array.00000101", Some(101)),
            (".init_array.65535", Some(65535)),
            (".init_array.65536", None),
            (".init_array", None),
            (".init_array.foo", None),
            (".init_array.", None),
            (".init_array.1x", None),
            (".init_array.+1", None),
            (".init_array.99999999999999999999999999999999", None),
            ("__mod_init_func", None),
        ] {
            assert_eq!(elf_init_array_priority(Platform::LinuxX86_64, name.as_bytes()), expected, "x86_64 {name}");
            assert_eq!(elf_init_array_priority(Platform::LinuxArm64, name.as_bytes()), expected, "arm64 {name}");
            assert_eq!(elf_init_array_priority(Platform::MacosArm64, name.as_bytes()), None, "macos {name}");
        }
    }

    #[test]
    fn elf_init_array_fixups_follow_priority_then_object_then_section() {
        let alloc = blaze_own::testing::heap().alloc();
        let object = |entries: &[(&'static str, &'static str)]| with alloc = alloc {
            let mut b = ElfObjBuilder::new(EM_X86_64);
            for &(section, name) in entries {
                let off = u64::try_from(b.text.len()).expect("function offset");
                b.text.push(0xc3); // ret
                let sym = b.sym(name, 1, 2, 1, off, 1);
                b.init_arrays.push((section, sym));
            }
            b.build()
        };
        let a = object(&[
            (".init_array", "a_default"),
            (".init_array.101", "a_first"),
            (".init_array.65535", "a_last_numbered"),
            (".init_array.00101", "a_second"),
        ]);
        let b = object(&[
            (".init_array.101", "b_first"),
            (".init_array", "b_default"),
            (".init_array.98", "b_early"),
        ]);
        let inputs = [
            Input { from: Origin { package: "test", file: "a.o" }, kind: InputKind::Object, bytes: &a },
            Input { from: Origin { package: "test", file: "b.o" }, kind: InputKind::Object, bytes: &b },
        ];
        let wanted = crate::resolve::Wanted { roots: &[], rust: &[], libraries: &[] };
        let resolved = plan(Platform::LinuxX86_64, &inputs, wanted, FixedState, alloc).expect("resolve");
        let resolved = LinearGuard::new(resolved, |value| value.drop_with(alloc));
        let img = lay(&resolved, &inputs, Layout::LINUX_X86_64, alloc).expect("lay");
        let img = LinearGuard::new(img, |value| value.drop_with(alloc));
        let region = img.region(Region::Inits).expect("initializer region");
        let expected = ["b_early", "a_first", "a_second", "b_first", "a_last_numbered", "a_default", "b_default"];
        assert_eq!(img.inits, 7);
        assert_eq!(region.len, 7 * 8);
        let mut fixups = img.fixups.iter().filter(|f| (region.at..region.at + region.len).contains(&f.at));
        for (i, name) in expected.iter().enumerate() {
            let &(_, addr) = img.exports.iter().find(|&&(symbol, _)| symbol == name.as_bytes()).expect("constructor");
            let at = region.at + 8 * u64::try_from(i).expect("slot");
            assert_eq!(fixups.next(), Some(&Fixup { at, to: FixTo::rebase(addr) }), "{name}");
        }
        assert_eq!(fixups.next(), None);
    }

    fn x86_64_fixture() -> Buffer<u8> using alloc: Alloc<'_> {
        let mut b = ElfObjBuilder::new(EM_X86_64);
        // .text layout:
        //  0..5:   call callee (PLT32, internal)
        //  5..10:  call puts   (PLT32, external import -> PLT stub)
        // 10..15:  call rust_cb (PLT32, Rust export word -> PLT stub)
        // 15..20:  call atexit (PLT32, glibc libc_nonshared.a x86-64 stub)
        // 20..27:  mov rax, [rip + ext_var@GOTPCREL] (disp at 23)
        // 27..34:  lea rdx, [rip + msg] (PC32, disp at 30)
        // 34..41:  mov rcx, [rip + tls_var@GOTTPOFF] (disp at 37)
        // 41:      ret
        // 48..54:  callee: mov eax, 42; ret
        b.text.extend_from_slice(&[
            0xE8, 0, 0, 0, 0, // 0: call callee
            0xE8, 0, 0, 0, 0, // 5: call puts
            0xE8, 0, 0, 0, 0, // 10: call rust_cb
            0xE8, 0, 0, 0, 0, // 15: call atexit
            0x48, 0x8B, 0x05, 0, 0, 0, 0, // 20: mov rax, [rip+ext_var@GOTPCREL]
            0x48, 0x8D, 0x15, 0, 0, 0, 0, // 27: lea rdx, [rip+msg]
            0x48, 0x8B, 0x0D, 0, 0, 0, 0, // 34: mov rcx, [rip+tls_var@GOTTPOFF]
            0xC3, // 41: ret
            0x90, 0x90, 0x90, 0x90, 0x90, 0x90, // pad to 48
            0xB8, 42, 0, 0, 0, 0xC3, // 48: callee
        ]);
        b.rodata.extend_from_slice(b"hello-x64\0");
        b.data.extend_from_slice(&[0u8; 16]); // 2 qwords: [callee, ext_var]
        b.tdata.extend_from_slice(&0x1234_5678u64.to_le_bytes());

        b.sym("entry", 1, 2, 1, 0, 42);
        let s_callee = b.sym("callee", 1, 2, 1, 48, 6);
        let s_msg = b.sym("msg", 1, 1, 2, 0, 10);
        let s_tls = b.sym("tls_var", 1, 6, 4, 0, 8);
        let s_puts = b.sym("puts", 1, 0, 0, 0, 0);
        let s_rust = b.sym("rust_cb", 1, 0, 0, 0, 0);
        let s_atexit = b.sym("atexit", 1, 0, 0, 0, 0);
        let s_ext = b.sym("ext_var", 1, 0, 0, 0, 0);

        b.text_relas.push((1, s_callee, R_X86_64_PLT32, -4));
        b.text_relas.push((6, s_puts, R_X86_64_PLT32, -4));
        b.text_relas.push((11, s_rust, R_X86_64_PLT32, -4));
        b.text_relas.push((16, s_atexit, R_X86_64_PLT32, -4));
        b.text_relas.push((23, s_ext, R_X86_64_GOTPCREL, -4));
        b.text_relas.push((30, s_msg, R_X86_64_PC32, -4));
        b.text_relas.push((37, s_tls, R_X86_64_GOTTPOFF, -4));
        b.data_relas.push((0, s_callee, R_X86_64_64, 0));
        b.data_relas.push((8, s_ext, R_X86_64_64, 0));

        b.build()
    }

    #[test]
    fn x86_64_elf_object_read_layout_stubs_got_and_tls() {
        let alloc = blaze_own::testing::heap().alloc();
        let bytes = with alloc = alloc { x86_64_fixture() };

        // Cross-arch guard: reading an EM_X86_64 object for LinuxArm64 MUST fail.
        assert!(matches!(
            with alloc = alloc { object::read(Platform::LinuxArm64, &bytes).map(|obj| obj.drop_with(alloc)) },
            Err(ReadError::Unsupported { value: 62, at: 18, .. })
        ));
        let obj = with alloc = alloc { object::read(Platform::LinuxX86_64, &bytes).expect("x86_64 ET_REL read") };
        let obj = LinearGuard::new(obj, |value| value.drop_with(alloc));
        assert_eq!(obj.relocs.len(), 9);

        let inputs = [Input {
            from: Origin { package: "test", file: "x64.o" },
            kind: InputKind::Object,
            bytes: &bytes,
        }];
        let exports: [&[u8]; 1] = [b"rust_cb"];
        let wanted = crate::resolve::Wanted { roots: &[], rust: &exports, libraries: &[] };
        let resolved = plan(Platform::LinuxX86_64, &inputs, wanted, FixedState, alloc).expect("x86_64 resolve");
        let resolved = LinearGuard::new(resolved, |value| value.drop_with(alloc));
        let img = lay(&resolved, &inputs, Layout::LINUX_X86_64, alloc).expect("x86_64 lay");
        let img = LinearGuard::new(img, |value| value.drop_with(alloc));
        assert_eq!(img.platform, Platform::LinuxX86_64);
        assert_eq!(img.file_start, 0x1000);
        assert_eq!(img.words.as_slice(), &[b"rust_cb".as_slice()]);
        assert_eq!(img.tls.len(), 1, "R_X86_64_GOTTPOFF must produce 1 TlsReloc::TpRel");
        assert!(matches!(img.tls[0], TlsReloc::TpRel { offset: 0, .. }));

        let text_reg = img.region(Region::Text).expect("text");
        let ro_reg = img.region(Region::Const).expect("rodata");
        let got_reg = img.region(Region::Got).expect("got");
        let words_reg = img.region(Region::Words).expect("words");
        let read_i32 = |addr: u64| -> i32 {
            let off = usize::try_from(addr - img.file_start).expect("off");
            i32::from_le_bytes([img.bytes[off], img.bytes[off + 1], img.bytes[off + 2], img.bytes[off + 3]])
        };
        let target_of_rel32 = |disp_addr: u64| -> u64 {
            let disp = i64::from(read_i32(disp_addr));
            (disp_addr + 4).wrapping_add_signed(disp)
        };

        // 1. Direct internal call `callee`
        assert_eq!(target_of_rel32(text_reg.at + 1), text_reg.at + 48);
        // 2. External `puts` call -> 12-byte x86-64 PLT stub (`FF 25 <disp32> CC*6`) targeting GOT
        let puts_stub = target_of_rel32(text_reg.at + 6);
        let puts_off = usize::try_from(puts_stub - img.file_start).expect("stub off");
        assert_eq!(&img.bytes[puts_off..puts_off + 2], &[0xFF, 0x25], "x86-64 PLT stub must start with `jmp [rip+disp32]`");
        assert_eq!(&img.bytes[puts_off + 6..puts_off + 12], &[0xCC; 6], "PLT stub tail padded with int3");
        let puts_got = target_of_rel32(puts_stub + 2);
        assert!(puts_got >= got_reg.at && puts_got < got_reg.at + got_reg.len);
        // 3. Rust word `rust_cb` call -> PLT stub targeting Words cell
        let rust_stub = target_of_rel32(text_reg.at + 11);
        let rust_word_cell = target_of_rel32(rust_stub + 2);
        assert_eq!(rust_word_cell, words_reg.at);
        // 4. glibc `atexit` nonshared stub -> `31 F6` (xor esi, esi), `48 8B 15` (mov rdx, [rip+dso]), `FF 25` (jmp [rip+__cxa_atexit])
        let atexit_stub = target_of_rel32(text_reg.at + 16);
        let ax_off = usize::try_from(atexit_stub - img.file_start).expect("atexit off");
        assert_eq!(&img.bytes[ax_off..ax_off + 2], &[0x31, 0xF6]);
        assert_eq!(&img.bytes[ax_off + 2..ax_off + 5], &[0x48, 0x8B, 0x15]);
        assert_eq!(&img.bytes[ax_off + 9..ax_off + 11], &[0xFF, 0x25]);
        // 5. GOTPCREL -> GOT cell
        let ext_got = target_of_rel32(text_reg.at + 23);
        assert!(ext_got >= got_reg.at && ext_got < got_reg.at + got_reg.len);
        // 6. PC32 -> .rodata `msg`
        assert_eq!(target_of_rel32(text_reg.at + 30), ro_reg.at);
        // 7. GOTTPOFF -> TLS GOT cell
        let TlsReloc::TpRel { got_at: tls_got, .. } = img.tls[0] else { panic!("expected TpRel") };
        assert_eq!(target_of_rel32(text_reg.at + 37), tls_got);

        // Local-exec TLS (`R_X86_64_TPOFF32`) must be refused cleanly.
        let le_bytes = with alloc = alloc {
            let mut le = ElfObjBuilder::new(EM_X86_64);
            le.text.extend_from_slice(&[0x48, 0x8D, 0x80, 0, 0, 0, 0, 0xC3]);
            le.tdata.extend_from_slice(&0u64.to_le_bytes());
            let s_le = le.sym("le_var", 1, 6, 4, 0, 8);
            le.text_relas.push((3, s_le, R_X86_64_TPOFF32, 0));
            le.build()
        };
        let le_inputs = [Input { from: Origin { package: "test", file: "le.o" }, kind: InputKind::Object, bytes: &le_bytes }];
        let le_wanted = crate::resolve::Wanted { roots: &[], rust: &[], libraries: &[] };
        let le_plan = plan(Platform::LinuxX86_64, &le_inputs, le_wanted, FixedState, alloc).expect("le resolve");
        let le_plan = LinearGuard::new(le_plan, |value| value.drop_with(alloc));
        assert!(matches!(
            lay(&le_plan, &le_inputs, Layout::LINUX_X86_64, alloc).map(|image| image.drop_with(alloc)),
            Err(LayoutError::TlsLocalExec { .. })
        ));

        // Cross-arch guard in the other direction: EM_AARCH64 rejected under LinuxX86_64.
        let a64_bytes = with alloc = alloc { ElfObjBuilder::new(EM_AARCH64).build() };
        assert!(matches!(
            with alloc = alloc { object::read(Platform::LinuxX86_64, &a64_bytes).map(|obj| obj.drop_with(alloc)) },
            Err(ReadError::Unsupported { value: 183, at: 18, .. })
        ));
    }
}
