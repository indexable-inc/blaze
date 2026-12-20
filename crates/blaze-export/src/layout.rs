//! The whole program laid out once (run.md, "Export (writer, 2026-11-16)"): every reached
//! function's record placed in one code region, every call between them a direct `bl` and every
//! address of a function, static or vtable an `adrp; add`, so nothing in reach goes through a
//! slot, a stub or an import word. Only a C name is reached through a word (the GOT), which the
//! platform's loader binds.
//!
//! Regions, in image order, each starting on a page of the platform ([`Plan`]):
//!
//! | region | holds | after the loader |
//! |---|---|---|
//! | text | the headers' room (`plan.text_at` bytes), then the code, each record 16-aligned | read, execute |
//! | const | `plan.const_head` bytes the writer fills (ELF's dynamic section), the GOT, the records' relro parts, read-only data | read only |
//! | data | writable statics, then zeroed ones (no file bytes) | read, write |
//!
//! [ExtTSP](crate::exttsp) orders the hot and warm tiers independently.
//! With a profile these are measured functions, then remaining direct callees.
//! Without one they are direct callees of the entry, then address-taken callbacks
//! and their callees. Flat-PIC supplies a complete explicit order.
//! Cold code follows its first referring function in a depth-first traversal.
//! Function records equivalent after relocation normalization are placed once.
//!
//! Every address here is an image offset: the distance from the image's first byte (Mach-O's
//! header, ELF's first load), which the loader slides as a whole. The layout's bytes depend on
//! nothing but its input: no map order, no machine.

use blaze_code::a64::{self, ADRP, B_OR_BL, BLR, BR_X16, LDR64, NOP, add_lo12, adrp, expect, ldr_lo12, read32, write32};
use blaze_code::image::ImageError;
use blaze_code::place::PlaceError;
use blaze_code::record::{OWN_CODE, OWN_RELRO, Space, Symbol, Target, Word};
use blaze_code::tls::{CAP as TLS_CAP, DESC_VARS, ROW_BYTES as TLS_ROW_BYTES, ROW_INIT, descriptor as tls_descriptor, var_row as tls_var_row};
use blaze_ids::Hasher;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard};
use blaze_tier::record::stencil::{StencilDigest, stencil_digest};
use blaze_tier::record::{RecordView, Reloc, RelocKind, calls, page_offset};

use crate::error::{ExportError, aligned};
use crate::icf::{self, DataDedupPlan, IcfStats};
use crate::input::{Data, DataPlace, InitStatic, Platform, Profile, RecordsProgramIn, SectionStatic, Tier};
use crate::par::{
    ExportLinkTimes, ExportRunner, SequentialExportRunner, alloc_zeroed, extend_zeros,
    parallel_prefix_sum_u64, parallel_prefix_sum_usize, resize_zero, usize_to_u64,
};

/// A poll's `adrp x16`.
const ADRP_X16_FORM: (u32, u32) = (0x9F00_001F, 0x9000_0010);
/// A poll's `ldr xzr, [x16, #imm]`.
const LDR_XZR_X16_FORM: (u32, u32) = (0xFFC0_03FF, 0xF940_021F);
/// A stub: `adrp x16, word@PAGE; ldr x16, [x16, word@PAGEOFF]; br x16`.
const STUB_ADRP_X16: u32 = 0x9000_0010;
const STUB_LDR_X16: u32 = 0xF940_0210;
/// A stub's bytes, its last word padding to 16.
const STUB_LEN: u64 = 16;
/// Sentinel indicating an import needs no direct-branch PLT stub.
const NO_STUB: u64 = u64::MAX;
/// AArch64 `b` / `bl` signed 26-bit word-offset reach (`±128 MiB`).
const A64_BRANCH26_REACH: u64 = 1 << 27;
/// Target maximum byte span per function chunk between AArch64 veneer islands (`64 MiB`), keeping
/// every normal call site well inside `±128 MiB` even after island growth.
const A64_VENEER_CHUNK_BYTES: u64 = 64 << 20;
const MAX_VENEER_PASSES: usize = 16;
const CALLEE_CHUNK: usize = 256;
const TEXT_SLAB_BYTES: usize = 64 << 10;
const TEXT_WRITER_PARTS: usize = 64;
const TARGET_PART_BYTES: usize = 256 << 10;
const MIN_PAR_TEXT_BYTES: usize = 64 << 10;
const MAX_TEXT_PARTS: usize = 256;
/// Size of one AArch64 range-extension veneer (`adrp x16; add x16; br x16; nop`), 16-byte aligned.
const VENEER_LEN: u64 = 16;
/// Base `add x16, x16, #0` instruction for AArch64 range-extension veneers.
const VENEER_ADD_X16: u32 = 0x9100_0210;

/// The image may not reach past 4 GiB: `adrp` reaches ±4 GiB and a chained fixup's target is
/// 36 bits; one bound for both keeps every encoding exact.
const IMAGE_LIMIT: u64 = 1 << 32;

/// A function to place: one of the program's `bzcode10` records, or a start record the export
/// made (`tier: None`).
#[derive(Clone, Copy)]
pub struct Member<'r> {
    pub symbol: Symbol,
    pub record: RecordView<'r>,
    pub tier: Option<Tier>,
}

/// Where the platform's file puts the regions: its page, where the code may start (after the
/// file's headers), and the bytes it keeps at the head of the const region.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Plan {
    pub page: u64,
    pub text_at: u64,
    pub const_head: u64,
}

/// A function placed: its home, the length of its code, its tier (`None`: made by the export),
/// and whether an equal record placed earlier holds its code.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Placed {
    pub symbol: Symbol,
    pub at: u64,
    pub len: u64,
    pub tier: Option<Tier>,
    pub folded: bool,
}

/// A static or vtable datum placed in the image (sorted ascending by `target`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PlacedData {
    pub target: Target,
    pub at: u64,
}

/// A contiguous custom `#[link_section = "..."]` section laid out in the image, sorted ascending
/// by `(segment, section)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PlacedSection<'r> {
    /// Mach-O segment name (e.g. `"__DATA"` or `"__DATA_CONST"`), or `""` on ELF.
    pub segment: &'r str,
    /// Section name (e.g. `"__linkme"` on Mach-O, `"linkme_ITEMS"` on ELF).
    pub section: &'r str,
    /// Image offset of the first byte of the merged section.
    pub at: u64,
    /// Total byte length of the merged section (`end = at + len`).
    pub len: u64,
    /// Power-of-two alignment of the merged section.
    pub align: u32,
    /// True if placed in writable `data` (`__DATA`), false if in read-only `konst` (`__DATA_CONST`).
    pub writable: bool,
}

/// Parses a `#[link_section = "..."]` attribute value for `platform` into `(segment, section)`.
///
/// - On Mach-O (`Platform::MacosArm64`), accepts `"<SEG>,<SEC>"` as well as optional trailing
///   comma-separated section type/attributes (e.g. `"__DATA,__linkme,regular,no_dead_strip"`),
///   validating that both `<SEG>` and `<SEC>` are non-empty and fit Mach-O's 16-byte fields.
/// - On ELF (`Platform::LinuxArm64`), returns `("", raw)` after validating non-empty, NUL-free.
pub fn parse_link_section<'r>(platform: Platform, raw: &'r str) -> Result<(&'r str, &'r str), &'static str> {
    if raw.is_empty() || raw.as_bytes().contains(&0) {
        return Err("section name is empty or contains a NUL byte");
    }
    match platform {
        Platform::MacosArm64 => {
            let mut parts = raw.split(',');
            let seg = parts.next().map(str::trim).unwrap_or("");
            let sec = parts.next().map(str::trim).unwrap_or("");
            if seg.is_empty() || sec.is_empty() {
                return Err("Mach-O #[link_section] must be `<segment>,<section>`");
            }
            if seg.len() > 16 || sec.len() > 16 {
                return Err("Mach-O segment or section name exceeds 16 bytes");
            }
            Ok((seg, sec))
        }
        Platform::LinuxArm64
        | Platform::LinuxX86_64
        | Platform::WindowsX86_64
        | Platform::WindowsArm64 => Ok(("", raw)),
    }
}

/// What the loader writes into an 8-byte word.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FixTo {
    /// The image's runtime address plus `target`, an image offset.
    Rebase { target: u64 },
    /// The address of import `import`'s C name.
    Bind { import: u32 },
}

/// One word the loader fixes, at image offset `at` (8-aligned, in the const or data region).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fixup {
    pub at: u64,
    pub to: FixTo,
}

/// A C name the program calls or holds the address of, bound by the loader.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Import<'r> {
    pub symbol: Symbol,
    /// The name as the C library spells it, without a platform's prefix.
    pub name: &'r str,
    /// True iff every reference to this symbol is `Space::WeakOutside` (strong overrides weak).
    pub weak: bool,
}

/// Sorts `imports` by `symbol` and merges duplicates: an import stays `weak: true` ONLY if every
/// reference to that symbol is weak (any strong reference overrides weak).
pub(crate) fn dedup_imports(imports: &mut CapVec<Import<'_>>) {
    // `false < true`, so any strong import sorts before weak imports of the same symbol and is
    // kept by `dedup_by`. Break equal-strength ties by spelling across input records.
    imports.sort_unstable_by(|a, b| (a.symbol, a.weak, a.name).cmp(&(b.symbol, b.weak, b.name)));
    dedup_by(imports, |later, kept| later.symbol == kept.symbol);
}

/// Headroom within each function's own slot, independent of any overflow arena.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SlotPadding {
    None,
    Pow2 { min_bytes: u32 },
    HeadroomPercent { percent: u16, min_bytes: u32 },
}

impl SlotPadding {
    /// Capacity in bytes before applying any stronger record alignment. Compact
    /// slots expose only the code itself. Unrepresentable sizes return `None`.
    pub fn capacity(self, len: u64) -> Option<u64> {
        match self {
            Self::None => Some(len),
            Self::Pow2 { min_bytes } => pow2_capacity(len, u64::from(min_bytes)),
            Self::HeadroomPercent { percent, min_bytes } => {
                // Widen before multiplying so that only the final size can overflow.
                let extra = u128::from(len) * u128::from(percent);
                let extra = extra / 100 + u128::from(extra % 100 != 0);
                let need = len.checked_add(u64::try_from(extra).ok()?)?;
                aligned(need.max(u64::from(min_bytes)), CODE_ALIGN_BYTES)
            }
        }
    }
}

/// Space reserved in a full image for subsequent code-only patches.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IncrementalLayoutConfig {
    /// Reserve an overflow arena and one redirectable GOT entry per function.
    pub enabled: bool,
    pub min_slot_cap: u64,
    pub overflow_pool_bytes: u64,
    /// Explicit home slot sizes. Without this policy, arena builds use
    /// `min_slot_cap` and compact builds can fold identical functions.
    pub fixed_padding: Option<SlotPadding>,
}

impl IncrementalLayoutConfig {
    pub const COMPACT: Self = Self {
        enabled: false, min_slot_cap: 0, overflow_pool_bytes: 0, fixed_padding: None,
    };
    pub const PADDED: Self = Self { enabled: true, min_slot_cap: 64, ..Self::COMPACT };

    /// One independently replaceable slot per function, without a pool or local GOT.
    pub const fn padded_fixed(padding: SlotPadding) -> Self {
        Self { fixed_padding: Some(padding), ..Self::COMPACT }
    }

    fn independent_slots(self) -> bool {
        self.enabled || self.fixed_padding.is_some()
    }

    fn slot_alignment(self, record: RecordView<'_>) -> u64 {
        CODE_ALIGN_BYTES.max(1u64.checked_shl(u32::from(record.code_align())).unwrap_or(u64::MAX))
    }

    // The saturating parallel prefix sum rejects oversized capacities before
    // emission. Arena homes must also fit a redirect stub.
    fn slot_capacity(self, record: RecordView<'_>) -> u64 {
        let len = usize_to_u64(record.code().len());
        let capacity = match self.fixed_padding {
            Some(SlotPadding::None) if !self.enabled => return len,
            Some(padding) => padding.capacity(len),
            None if self.enabled => pow2_capacity(len, self.min_slot_cap),
            None => return len,
        };
        capacity.and_then(|n| {
            let need = if self.enabled { n.max(STUB_LEN) } else { n };
            aligned(need, self.slot_alignment(record))
        }).unwrap_or(u64::MAX)
    }

    // An empty independent body still needs a distinct address. Keep the gap
    // outside the advertised capacity of an unpadded slot.
    fn placement_bytes(self, record: RecordView<'_>) -> u64 {
        let cap = self.slot_capacity(record);
        if cap == 0 && self.independent_slots() { CODE_ALIGN_BYTES } else { cap }
    }
}

/// The program laid out: each region's bytes at its image offset, and what the loader fixes.
#[blaze::linear]
pub struct Laid<'a, 'r> {
    pub(crate) _alloc: core::marker::PhantomData<&'a ()>,
    pub page: u64,
    /// The code: image offsets `[text_at, text_at + text_len_bytes())`. Empty when deferred to
    /// direct-write into the final output buffer (`deferred_text_len > 0`).
    pub text_at: u64,
    pub text: CapVec<u8>,
    pub(crate) deferred_text_len: u64,
    pub overflow_at: u64,
    pub overflow_len: u64,
    /// The const region: `[const_at, const_at + konst.len())`; its first `const_head` bytes zero
    /// for the writer to fill. Empty when nothing is in it and the head is empty.
    pub const_at: u64,
    pub konst: CapVec<u8>,
    /// The GOT: import `i`'s word at `got_at + 8 * i`.
    pub got_at: u64,
    /// Local function GOT slots, sorted by function symbol.
    pub fn_got_at: u64,
    pub fn_got_count: usize,
    /// The data region's file bytes: `[data_at, data_at + data.len())`.
    pub data_at: u64,
    pub data: CapVec<u8>,
    /// Zeroed statics: `[zero_at, zero_at + zero_len)`, no file bytes.
    pub zero_at: u64,
    pub zero_len: u64,
    /// The image's end, on a page.
    pub end: u64,
    /// Sorted by symbol.
    pub imports: CapVec<Import<'r>>,
    /// Sorted by `at`, one per word.
    pub fixups: CapVec<Fixup>,
    /// The image offset the loader enters.
    pub entry: u64,
    /// In placement order.
    pub placed: CapVec<Placed>,
    /// Placed static and vtable data, sorted ascending by `target` (for dylib data symbol exports).
    pub placed_data: CapVec<PlacedData>,
    /// Contiguous custom `#[link_section]` regions, sorted ascending by `(segment, section)`.
    pub placed_sections: CapVec<PlacedSection<'r>>,
    /// Image offset marking the end of regular `__const` bytes inside `konst` (before any
    /// read-only custom sections).
    pub regular_const_end: u64,
    /// Image offset marking the end of regular `__data` bytes inside `data` (before any
    /// writable custom sections).
    pub regular_data_end: u64,
    /// Index into `members` corresponding 1:1 with `placed`, so `eh_sections_with` reads unwind
    /// rows in O(1) without re-sorting `by_symbol`.
    pub(crate) placed_member: CapVec<u32>,
    /// The bytes kept after the code for the unwind tables: what eh_out.rs `eh_room` measured
    /// (the layout's `tail`). `eh_sections` refuses tables past it in every build.
    pub tables_room: u64,
    /// When `Some((at, len))`, the contiguous initializer pointer array in `konst`
    /// (`__DATA_CONST,__mod_init_func` on Mach-O, `DT_INIT_ARRAY`/`DT_INIT_ARRAYSZ` on ELF),
    /// holding any macOS TLS startup initializer, all Rust `InitStatic`s sorted by priority, and
    /// any trailing slice reserved for native C `Region::Inits` on ELF.
    pub inits: Option<(u64, u64)>,
    /// When `Some(at)`, the image offset inside `inits` reserved for `native_merge::merge_elf` to
    /// redirect native C `Region::Inits` relocations into the single ELF `DT_INIT_ARRAY`.
    pub native_inits_at: Option<u64>,
    /// Whether the image includes a thread-local descriptor (runtime-managed or Windows static TLS).
    pub has_tls: bool,
    /// Number of Rust thread-local statics (`Space::Tls`) in the variable table.
    pub tls_count: u32,
    /// Number of synthesized 16-byte AArch64 `> 128 MiB` range-extension veneers emitted in
    /// `__text` (`0` when `.text <= 128 MiB` or on x86-64).
    pub veneers: u32,
}

impl Laid<'_, '_> {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.text.free();
        self.konst.free();
        self.data.free();
        self.imports.free();
        self.fixups.free();
        self.placed.free();
        self.placed_data.free();
        self.placed_sections.free();
        self.placed_member.free();
    }

    /// Byte length of `__text` (whether materialized in `self.text` or deferred to direct-write).
    #[inline]
    pub(crate) fn text_len_bytes(&self) -> u64 {
        if self.text.is_empty() {
            self.deferred_text_len
        } else {
            usize_to_u64(self.text.len())
        }
    }

    /// The end of the code.
    pub fn text_end(&self) -> u64 {
        self.text_at + self.text_len_bytes()
    }

    /// The end of the const region's bytes.
    pub fn const_end(&self) -> u64 {
        self.const_at + usize_to_u64(self.konst.len())
    }

    /// The end of the data region's file bytes.
    pub fn data_end(&self) -> u64 {
        self.data_at + usize_to_u64(self.data.len())
    }

    /// Looks up a placed static or vtable datum's image offset by `target`.
    pub fn data_home(&self, target: Target) -> Option<u64> {
        self.placed_data
            .binary_search_by_key(&target, |p| p.target)
            .ok()
            .and_then(|i| self.placed_data.get(i))
            .map(|p| p.at)
    }

    /// Resolves a linker-synthesized symbol (`__dso_handle`, ELF `__start_<sec>` / `__stop_<sec>`,
    /// Mach-O `section$start$<SEG>$<SEC>` / `section$end$<SEG>$<SEC>` / `segment$...` /
    /// `__mh_*_header`) to its image offset in `self`, or `None` for an ordinary external symbol.
    pub fn resolve_synthetic(&self, platform: Platform, is_dylib: bool, name: &str) -> Option<u64> {
        use crate::synthetic::{self, Synthetic};
        let syn = synthetic::of_unmangled(platform, name.as_bytes())?;
        match syn {
            Synthetic::DsoHandle => Some(0),
            Synthetic::DylibHeader => is_dylib.then_some(0),
            Synthetic::OtherHeader { kind } => (!is_dylib && kind == "an executable").then_some(0),
            Synthetic::Section { segment, section, end } => {
                if let (Ok(seg), Ok(sec)) = (core::str::from_utf8(segment), core::str::from_utf8(section)) {
                    if let Ok(idx) = self.placed_sections.binary_search_by(|p| (p.segment, p.section).cmp(&(seg, sec))) {
                        if let Some(p) = self.placed_sections.get(idx) {
                            return if end { p.at.checked_add(p.len) } else { Some(p.at) };
                        }
                    }
                    if platform == Platform::MacosArm64 {
                        let builtin = match (seg, sec) {
                            ("__TEXT", "__text") => Some((self.text_at, self.text_end())),
                            ("__DATA_CONST", "__got") if !self.imports.is_empty() => {
                                Some((self.got_at, self.got_at.checked_add(8 * usize_to_u64(self.imports.len()))?))
                            }
                            ("__DATA_CONST", "__mod_init_func") => self.inits.and_then(|(at, len)| Some((at, at.checked_add(len)?))),
                            ("__DATA_CONST", "__const") => {
                                let got_end = if self.fn_got_count > 0 {
                                    self.fn_got_at.checked_add(usize_to_u64(self.fn_got_count).checked_mul(8)?)?
                                } else {
                                    self.got_at.checked_add(usize_to_u64(self.imports.len()).checked_mul(8)?)?
                                };
                                let cursor = self.inits.map_or(Some(got_end), |(at, len)| at.checked_add(len))?;
                                let start = aligned(cursor, 16)?;
                                (self.regular_const_end > start).then_some((start, self.regular_const_end))
                            }
                            ("__DATA", "__data") if self.regular_data_end > self.data_at => {
                                Some((self.data_at, self.regular_data_end))
                            }
                            ("__DATA", "__bss") if self.zero_len > 0 => Some((self.zero_at, self.zero_at.checked_add(self.zero_len)?)),
                            _ => None,
                        };
                        if let Some((lo, hi)) = builtin {
                            return Some(if end { hi } else { lo });
                        }
                    }
                }
                // Empty 0-element custom section: synthesize `[empty_at, empty_at)` at a valid,
                // non-zero, aligned image address (`start == end`).
                let empty_at = if !self.konst.is_empty() { self.const_at } else { self.text_at };
                Some(empty_at)
            }
            Synthetic::Segment { segment, end } => {
                let (lo, hi) = match segment {
                    b"__TEXT" => (0, self.const_at),
                    b"__DATA_CONST" if !self.konst.is_empty() => (self.const_at, self.const_end()),
                    b"__DATA" if !self.data.is_empty() || self.zero_len > 0 => (self.data_at, self.zero_at.checked_add(self.zero_len)?),
                    _ => return None,
                };
                Some(if end { hi } else { lo })
            }
        }
    }
}

/// The target a word or relocation names, if it names one: not the record's own code or relro.
#[inline]
pub(crate) fn named(r: &RecordView<'_>, target: u32) -> Option<Target> {
    match target {
        OWN_CODE | OWN_RELRO => None,
        index => usize::try_from(index).ok().filter(|&i| i < r.targets()).map(|i| r.target(i)),
    }
}

/// Whether `at` is inside one of `r`'s loop polls (two instructions each). The polls are sorted by
/// offset (the seal refuses them otherwise): a binary search for the last poll at or before `at`.
pub(crate) fn in_poll(r: &RecordView<'_>, at: u32) -> bool {
    let (mut lo, mut hi) = (0usize, r.polls());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if r.poll(mid).at <= at {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo > 0 && at < r.poll(lo - 1).at.saturating_add(8)
}

/// Whether the GOT pair whose `adrp` is relocation `k` of `r` is the call triple `adrp xN, word;
/// ldr xN, [xN, word]; blr xN` (`N` 16 or 17, adjacent, the `ldr` the next relocation, of the same
/// target). Its `adrp` then becomes a `nop` when relaxed to a direct `bl`.
fn call_triple(r: &RecordView<'_>, k: usize) -> bool {
    let code = r.code();
    let page = r.reloc(k);
    let Some(off) = (k + 1 < r.relocs()).then(|| r.reloc(k + 1)) else { return false };
    if off.kind != RelocKind::GotPageOff12 || off.in_relro || Some(off.at) != page.at.checked_add(4) || off.target != page.target {
        return false;
    }
    let rd = read32(code, u64::from(page.at)) & 0x1F;
    let ldr = read32(code, u64::from(off.at));
    ldr & LDR64.0 == LDR64.1 && (ldr >> 5) & 0x1F == rd && ldr & 0x1F == rd && calls(code, off.at)
}

/// Whether an x86-64 `RelocKind::Pc32` displacement at `at` belongs to `call rel32` (`0xE8`) or
/// `jmp rel32` (`0xE9`).
pub(crate) fn x64_is_pc32_branch(code: &[u8], at: u32) -> bool {
    let Some(prev) = at.checked_sub(1).and_then(|o| usize::try_from(o).ok()) else {
        return false;
    };
    matches!(code.get(prev), Some(0xE8 | 0xE9))
}

/// Whether an x86-64 `RelocKind::GotPc32` displacement at `at` belongs to `call [rip + disp32]`
/// (`FF 15`) or `jmp [rip + disp32]` (`FF 25`).
fn x64_is_got_branch(code: &[u8], at: u32) -> bool {
    let Some(prev) = at.checked_sub(2).and_then(|o| usize::try_from(o).ok()) else {
        return false;
    };
    matches!(code.get(prev..prev + 2), Some([0xFF, 0x15] | [0xFF, 0x25]))
}

/// Computes `to + addend - pc` as a signed 32-bit x86-64 PC-relative displacement.
fn x64_disp32(pc: u64, to: u64, addend: i64, symbol: Symbol) -> Result<u32, ExportError> {
    let delta = i128::from(to) + i128::from(addend) - i128::from(pc);
    i32::try_from(delta)
        .map(|value| u32::from_le_bytes(value.to_le_bytes()))
        .map_err(|cause| ExportError::Displacement { cause, symbol, at: pc, what: "x86-64 pc32 (±2 GiB)" })
}

pub(crate) fn emit_got_stub(
    bytes: &mut [u8], offset: u64, at: u64, got: u64, symbol: Symbol, x86: bool,
) -> Result<(), ExportError> {
    if !x86 && (at % 4 != 0 || got % 8 != 0) {
        return Err(ExportError::Patch(ImageError::OutOfReach { symbol, at, what: "unaligned ARM64 GOT stub or word" }));
    }
    let len = if x86 { 6 } else { 12 };
    let start = usize::try_from(offset).ok();
    let slot = start.and_then(|start| bytes.get_mut(start..start.checked_add(len)?))
        .ok_or(ExportError::TooLarge { what: "GOT stub", len: offset })?;
    if x86 {
        let disp = x64_disp32(at, got, -6, symbol)?;
        slot.get_mut(..2).ok_or(ExportError::TooLarge { what: "GOT stub opcode", len: offset })?
            .copy_from_slice(&[0xFF, 0x25]);
        write32(slot, 2, disp);
    } else {
        write32(slot, 0, adrp(STUB_ADRP_X16, at, got, symbol)?);
        write32(slot, 4, ldr_lo12(STUB_LDR_X16, got));
        write32(slot, 8, BR_X16);
    }
    Ok(())
}

/// Returns `true` iff an AArch64 `b` or `bl` at `pc` directly reaches `to` (`±128 MiB`, 4-byte aligned).
#[inline]
pub(crate) fn branch_in_reach(pc: u64, to: u64) -> bool {
    let delta = i128::from(to) - i128::from(pc);
    (pc | to) % 4 == 0 && (-(1i128 << 27)..(1i128 << 27)).contains(&delta)
}

/// `inst`, an AArch64 `b` or `bl` at `pc`, made to reach `to`.
fn branch(inst: u32, pc: u64, to: u64, symbol: Symbol) -> Result<u32, ExportError> {
    let delta = i128::from(to) - i128::from(pc);
    if !branch_in_reach(pc, to) {
        return Err(ExportError::Patch(ImageError::A64Reach {
            symbol,
            cause: a64::OutOfReach { what: "b/bl (128 MiB)", from: pc, to },
        }));
    }
    let shifted = i32::try_from(delta >> 2)
        .map(|value| u32::from_le_bytes(value.to_le_bytes()))
        .map_err(|cause| ExportError::Displacement { cause, symbol, at: pc, what: "b/bl (128 MiB)" })?;
    Ok((inst & 0xFC00_0000) | (shifted & 0x03FF_FFFF))
}

/// One synthesized 16-byte AArch64 range-extension veneer (`adrp x16; add x16; br x16; nop`)
/// placed inside a veneer island in `__text`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct PlacedVeneer {
    /// Image offset of the 16-byte veneer inside `__text` (16-byte aligned).
    pub(crate) at: u64,
    /// Destination image offset (`Space::Func` + addend, `OWN_CODE` + addend, or PLT stub).
    pub(crate) target_addr: u64,
    /// Target symbol used to name any `adrp` out-of-reach diagnostic.
    pub(crate) symbol: Symbol,
}

/// Finds a synthesized veneer in `veneers` (sorted ascending by `(target_addr, at)`) targeting
/// `target_addr` within `±128 MiB` `Branch26` reach of `pc`, choosing the nearest reachable one.
#[inline]
fn find_veneer(veneers: &[PlacedVeneer], pc: u64, target_addr: u64) -> Option<u64> {
    // All A64 veneers are aligned. Only the two neighbors of pc can win.
    let i = veneers.partition_point(|v| (v.target_addr, v.at) < (target_addr, pc));
    let left = i.checked_sub(1).and_then(|j| veneers.get(j));
    left.into_iter().chain(veneers.get(i))
        .filter(|v| v.target_addr == target_addr && branch_in_reach(pc, v.at))
        .min_by_key(|v| v.at.abs_diff(pc))
        .map(|v| v.at)
}

/// Finds a synthesized veneer in `veneers` (sorted ascending by `(target_addr, at)`) targeting
/// `target_addr` within x86-64 `Pc32` (`±2 GiB`) reach of `pc`, choosing the nearest reachable one.
#[inline]
fn find_veneer_x64(veneers: &[PlacedVeneer], pc: u64, addend: i64, target_addr: u64) -> Option<u64> {
    if veneers.is_empty() {
        return None;
    }
    let start = veneers.partition_point(|v| v.target_addr < target_addr);
    let mut best: Option<(u64, u64)> = None;
    for v in veneers.get(start..)? {
        if v.target_addr != target_addr {
            break;
        }
        let delta = i128::from(v.at) + i128::from(addend) - i128::from(pc);
        if i32::try_from(delta).is_ok() {
            let dist = v.at.abs_diff(pc);
            if best.map_or(true, |(best_dist, _)| dist < best_dist) {
                best = Some((dist, v.at));
            }
        }
    }
    best.map(|(_, at)| at)
}

/// Counts how many members in `members` share an identical [`StencilDigest`] with an earlier
/// member (`members.len() - unique_stencils`), recognizing identical-stencil generic
/// monomorphizations whose `.text` differs only in external symbol bindings.
pub fn count_shared_stencils(members: &[Member<'_>], alloc: Alloc<'_>) -> usize {
    if members.len() < 2 {
        return 0;
    }
    with alloc = alloc {
        let mut digests: CapVec<StencilDigest> = CapVec::with_capacity(members.len());
        for m in members {
            digests.push(stencil_digest(m.record));
        }
        digests.sort_unstable();
        let duplicates = digests.windows(2).filter(|pair| pair.first() == pair.last()).count();
        digests.free();
        duplicates
    }
}

pub(crate) fn dedup_by<T: Copy>(values: &mut CapVec<T>, mut same: impl FnMut(&T, &T) -> bool) {
    let Some(&first) = values.first() else { return };
    let mut last = first;
    let mut len = 1;
    for read in 1..values.len() {
        let Some(&value) = values.get(read) else { return };
        if !same(&value, &last) {
            let Some(dst) = values.get_mut(len) else { return };
            *dst = value;
            last = value;
            len += 1;
        }
    }
    values.truncate(len);
}

impl Member<'_> {
    #[inline]
    fn symbol(&self) -> Symbol {
        self.symbol
    }
    #[inline]
    fn code(&self) -> &[u8] {
        self.record.code()
    }

    fn relro_alignment(&self) -> Result<u64, ExportError> {
        let shift = u32::from(self.record.relro_align());
        1u64.checked_shl(shift).map(|align| align.max(16))
            .ok_or(ExportError::TooLarge { what: "RELRO alignment exponent", len: u64::from(shift) })
    }
    #[inline]
    fn relro(&self) -> &[u8] {
        self.record.relro()
    }
    #[inline]
    fn words(&self) -> usize {
        self.record.words()
    }
    #[inline]
    fn word(&self, i: usize) -> Word {
        self.record.word(i)
    }
    #[inline]
    fn target(&self, i: usize) -> Target {
        self.record.target(i)
    }
    #[inline]
    fn traps(&self) -> usize {
        self.record.traps()
    }
    #[inline]
    fn is_made_start(&self) -> bool {
        self.tier.is_none()
    }
    /// Invokes `f` once per code-site address load targeting an in-program `Space::Func`,
    /// in code offset order.
    fn for_each_code_func_load(&self, mut f: impl FnMut(Symbol)) {
        let r = self.record;
        let code = r.code();
        for k in 0..r.relocs() {
            let reloc = r.reloc(k);
            if reloc.in_relro || in_poll(&r, reloc.at) {
                continue;
            }
            let is_load = match reloc.kind {
                RelocKind::GotPageOff12 => !calls(code, reloc.at),
                RelocKind::Page21 => true,
                RelocKind::Pc32 => !x64_is_pc32_branch(code, reloc.at),
                RelocKind::GotPc32 => !x64_is_got_branch(code, reloc.at),
                RelocKind::Branch26 | RelocKind::PageOff12 { .. } | RelocKind::GotPage21 | RelocKind::Abs64 => false,
            };
            if is_load {
                if let Some(t) = named(&r, reloc.target).filter(|t| t.space == Space::Func) {
                    f(t.symbol);
                }
            }
        }
    }

    /// Visit function pointers in relro in deterministic record order.
    fn for_each_relro_func_ref(&self, mut f: impl FnMut(Symbol)) {
        let r = self.record;
        for w in 0..r.words() {
            if let Some(t) = named(&r, r.word(w).target).filter(|t| t.space == Space::Func) {
                f(t.symbol);
            }
        }
        for k in 0..r.relocs() {
            let reloc = r.reloc(k);
            if reloc.kind == RelocKind::Abs64 {
                if let Some(t) = named(&r, reloc.target).filter(|t| t.space == Space::Func) {
                    f(t.symbol);
                }
            }
        }
    }
}

/// Visit each named call or tail call once, in relocation order. The boot
/// binder may resolve outside symbols to local slots, while the native writer
/// routes them through the GOT. The caller decides which targets are local.
pub fn for_each_direct_call(r: RecordView<'_>, mut f: impl FnMut(Target)) {
    let code = r.code();
    for k in 0..r.relocs() {
        let reloc = r.reloc(k);
        if reloc.in_relro || in_poll(&r, reloc.at) {
            continue;
        }
        let is_call = match reloc.kind {
            RelocKind::Branch26 => true,
            RelocKind::GotPageOff12 => calls(code, reloc.at),
            RelocKind::Pc32 => x64_is_pc32_branch(code, reloc.at),
            RelocKind::GotPc32 => x64_is_got_branch(code, reloc.at),
            RelocKind::Page21 | RelocKind::PageOff12 { .. } | RelocKind::GotPage21 | RelocKind::Abs64 => false,
        };
        if is_call {
            if let Some(t) = named(&r, reloc.target).filter(|t| t.space == Space::Func || t.space.is_outside()) {
                f(t);
            }
        }
    }
}

/// Finds `symbol` in `members` through `by_symbol` (member indices sorted by symbol).
pub(crate) fn find_member(members: &[Member<'_>], by_symbol: &[u32], symbol: Symbol) -> Option<usize> {
    let pos = by_symbol.binary_search_by_key(&Some(symbol), |&i| members.get(to_idx(i)).map(|row| row.symbol)).ok()?;
    by_symbol.get(pos).copied().map(to_idx)
}

fn find_data(data: &[Data<'_>], by_target: &[u32], target: Target) -> Option<usize> {
    let pos = by_target.binary_search_by_key(&Some(target), |&i| data.get(to_idx(i)).map(|row| row.target)).ok()?;
    by_target.get(pos).copied().map(to_idx)
}

/// Thread-local layout inputs when the program uses Rust thread-locals (`Space::Tls`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct TlsPlan {
    /// The `Space::Static` symbol of the runtime descriptor or the Windows TLS index and offset table pointer.
    pub descriptor: Symbol,
    /// Initial value of `DESC.root`: `0` on macOS (written by `tls_init` at startup as
    /// `key * 8`); `TLS_ROOT_OFFSET | ROOT_OWN` on Linux (`PT_TLS` static TLS slot).
    pub initial_root: u64,
}

/// PE32+ uses absolute VAs in the TLS directory. Keep their RVAs until
/// emitting the same rebase fixups as ordinary pointers in the template.
#[derive(Clone, Copy)]
struct WindowsTls {
    directory: u64,
    start: u64,
    end: u64,
}

// IMAGE_TLS_DIRECTORY64.Characteristics uses IMAGE_SCN_ALIGN_1BYTES through
// IMAGE_SCN_ALIGN_8192BYTES. The loader aligns each thread's copy independently.
const WINDOWS_TLS_MAX_ALIGN: u32 = 8192;

/// Initializer table and custom section layout inputs for [`lay_out_const_and_data`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct InitPlan<'a, 'r> {
    /// First loader initializer when TLS setup is not called directly by the start wrapper.
    pub tls_init_fn: Option<Symbol>,
    /// Optional exporter-reserved bootstrap initializer function placed immediately after
    /// `tls_init_fn` (slot 0 without a TLS initializer), strictly ahead of every user
    /// `InitStatic` (including `.init_array.00000`) and native C archive `Inits`.
    pub bootstrap_init_fn: Option<Symbol>,
    /// Rust `#[link_section = ".init_array..."]` / `"__DATA,__mod_init_func"` statics.
    pub statics: &'a [InitStatic],
    /// Raw byte length of the native image's initializer region.
    pub native_inits_len: u64,
    /// Target platform (decides `#[link_section]` parsing and Mach-O segment placement).
    pub platform: Platform,
    /// Rust statics placed in custom `#[link_section = "..."]` sections (`linkme`, etc.).
    pub sections: &'a [SectionStatic<'r>],
    /// Sorted symbols whose C exports require distinct addresses.
    pub pinned_exports: &'a [Symbol],
}

impl Default for InitPlan<'_, '_> {
    fn default() -> Self {
        Self {
            tls_init_fn: None,
            bootstrap_init_fn: None,
            statics: &[],
            native_inits_len: 0,
            platform: Platform::LinuxArm64,
            sections: &[],
            pinned_exports: &[],
        }
    }
}

impl<'a, 'r> InitPlan<'a, 'r> {
    pub(crate) fn for_export(
        program: &'a RecordsProgramIn<'_>,
        tls_init_fn: Option<Symbol>,
        platform: Platform,
        sections: &'a [SectionStatic<'r>],
        pinned_exports: &'a [Symbol],
    ) -> Result<Self, ExportError> {
        if let Some(symbol) = program.bootstrap_init {
            if !program.functions.iter().any(|f| f.symbol == symbol) {
                return Err(ExportError::BootstrapInitNotPlaced { symbol });
            }
        }
        #[cfg(feature = "native")]
        let native_inits_len = program.natives
            .and_then(|image| image.region(blaze_native::image::Region::Inits))
            .map_or(0, |region| region.len);
        #[cfg(not(feature = "native"))]
        let native_inits_len = 0;
        Ok(Self {
            tls_init_fn,
            bootstrap_init_fn: program.bootstrap_init,
            statics: program.inits,
            native_inits_len,
            platform,
            sections,
            pinned_exports,
        })
    }

    pub(crate) fn has_rust_inits(&self) -> bool {
        self.tls_init_fn.is_some() || self.bootstrap_init_fn.is_some() || !self.statics.is_empty()
    }

    pub(crate) fn has_inits(&self) -> bool {
        self.has_rust_inits() || self.native_inits_len > 0
    }

    /// ELF has a single DT_INIT_ARRAY. Native-only arrays can stay in the native image.
    pub(crate) fn native_tail_len(&self) -> u64 {
        match self.platform {
            Platform::LinuxArm64 | Platform::LinuxX86_64 => {
                if self.has_rust_inits() { self.native_inits_len } else { 0 }
            }
            Platform::MacosArm64 | Platform::WindowsArm64 | Platform::WindowsX86_64 => 0,
        }
    }

    pub(crate) fn fixed_slot_bytes(&self) -> u64 {
        (u64::from(self.tls_init_fn.is_some()) + u64::from(self.bootstrap_init_fn.is_some())) * 8
    }
}

/// Checks that `target` falls within `[0, end]` (in `i128`, avoiding wrap) and turns it into a
/// [`FixTo::Rebase`].
fn rebase_target_i128(from: Symbol, at: u64, target: i128, end: u64) -> Result<FixTo, ExportError> {
    // `<=`: a pointer one past a region's last byte (a slice's end) is an address too.
    if target >= 0 && target <= i128::from(end) {
        let target = u64::try_from(target).map_err(|cause| ExportError::FunctionOffset { symbol: from, at, what: "word target", cause })?;
        Ok(FixTo::Rebase { target })
    } else {
        Err(ExportError::WordOutside { from, at })
    }
}

/// The const and data regions laid out after the code, together with each member's relro offset,
/// each datum's image offset, and any synthesized Rust thread-local descriptor/index/row tables.
#[blaze::linear]
pub(crate) struct ConstAndData<'r> {
    pub(crate) const_at: u64,
    pub(crate) konst: CapVec<u8>,
    pub(crate) regular_const_end: u64,
    pub(crate) got_at: u64,
    pub(crate) inits: Option<(u64, u64)>,
    pub(crate) tls_init_at: Option<u64>,
    pub(crate) tls_init_fn: Option<Symbol>,
    pub(crate) bootstrap_init_at: Option<u64>,
    pub(crate) bootstrap_init_fn: Option<Symbol>,
    pub(crate) native_inits_at: Option<u64>,
    pub(crate) tls_indices_at: u64,
    pub(crate) tls_rows_at: u64,
    pub(crate) tls_desc: Option<(Symbol, u64)>,
    windows_tls: Option<WindowsTls>,
    /// Sorted by `Symbol`: `(symbol, datum_index)` for every `Space::Tls` datum; its position is
    /// the thread-local's 0-based index in `DESC.vars` and `tls_indices_at`.
    pub(crate) tls_targets: CapVec<(Symbol, u32)>,
    pub(crate) relro_at: CapVec<u64>,
    pub(crate) data_home: CapVec<u64>,
    pub(crate) placed_sections: CapVec<PlacedSection<'r>>,
    pub(crate) data_at: u64,
    pub(crate) data: CapVec<u8>,
    pub(crate) regular_data_end: u64,
    pub(crate) zero_at: u64,
    pub(crate) zero_end: u64,
    pub(crate) end: u64,
}

impl ConstAndData<'_> {
    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        self.konst.free();
        self.tls_targets.free();
        self.relro_at.free();
        self.data_home.free();
        self.placed_sections.free();
        self.data.free();
    }

    /// Returns the 0-based index of thread-local `symbol`, or `None` if no `Space::Tls` datum
    /// places it.
    pub(crate) fn tls_index_of(&self, symbol: Symbol) -> Option<u32> {
        let idx = self.tls_targets.binary_search_by_key(&symbol, |&(s, _)| s).ok()?;
        u32::try_from(idx).ok()
    }

    /// Writes an 8-byte little-endian value directly into `konst` at image offset `at` (for
    /// relro words naming a `Space::Tls` index, which is an integer rather than a pointer).
    pub(crate) fn write_const_word(&mut self, from: Symbol, at: u64, value: u64) -> Result<(), ExportError> {
        let Some(rel) = at.checked_sub(self.const_at).and_then(|o| usize::try_from(o).ok()) else {
            return Err(ExportError::WordOutside { from, at });
        };
        let Some(slot) = rel.checked_add(8).and_then(|end| self.konst.get_mut(rel..end)) else {
            return Err(ExportError::WordOutside { from, at });
        };
        slot.copy_from_slice(&value.to_le_bytes());
        Ok(())
    }
}

struct CustomGroup<'r> {
    segment: &'r str,
    section: &'r str,
    start: usize,
    end: usize,
    align: u32,
    writable: bool,
}

#[blaze::linear]
struct DatumSections<'r> {
    is_init: CapVec<bool>,
    is_custom: CapVec<bool>,
    sorted_inits: CapVec<u32>,
    custom_entries: CapVec<(&'r str, &'r str, Symbol, u32)>,
    custom_groups: CapVec<CustomGroup<'r>>,
    total_inits_bytes: u64,
}

impl DatumSections<'_> {
    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        self.is_init.free();
        self.is_custom.free();
        self.sorted_inits.free();
        self.custom_entries.free();
        self.custom_groups.free();
    }
}

fn plan_datum_sections<'r>(
    data: &[Data<'r>],
    by_target: &[u32],
    init_plan: InitPlan<'_, 'r>,
) -> Result<DatumSections<'r>, ExportError> using alloc: Alloc<'_> {
    // Resolve, validate, deduplicate, and priority-sort Rust initializer statics (ascending
    // `.init_array.<N>` priority, then unsuffixed `.init_array` / `__mod_init_func`, tie-broken
    // by symbol for byte-exact determinism).
    let mut is_init = LinearGuard::new(CapVec::from_elem(false, data.len()), move |v| v.drop_with(alloc));
    let mut sorted_inits = LinearGuard::new(CapVec::try_with_capacity(init_plan.statics.len())
        .map_err(|cause| ExportError::Allocation { what: "initializer indices", cause })?, move |v| v.drop_with(alloc));
    let mut rust_inits_bytes = 0u64;
    if !init_plan.statics.is_empty() {
        let mut raw_inits = LinearGuard::new(CapVec::try_from_slice(init_plan.statics)
            .map_err(|cause| ExportError::Allocation { what: "initializer statics", cause })?, move |v| v.drop_with(alloc));
        raw_inits.sort_unstable_by(|a, b| {
            a.symbol
                .cmp(&b.symbol)
                .then_with(|| a.priority.unwrap_or(u32::MAX).cmp(&b.priority.unwrap_or(u32::MAX)))
        });
        dedup_by(&mut raw_inits, |later, kept| later.symbol == kept.symbol);
        raw_inits.sort_unstable_by(|a, b| {
            a.priority
                .unwrap_or(u32::MAX)
                .cmp(&b.priority.unwrap_or(u32::MAX))
                .then_with(|| a.symbol.cmp(&b.symbol))
        });
        for init in raw_inits.iter() {
            let target = Target { space: Space::Static, symbol: init.symbol };
            let Some(d) = find_data(data, by_target, target) else {
                return Err(ExportError::InitNotPlaced { symbol: init.symbol });
            };
            let Some(datum) = data.get(d) else {
                return Err(ExportError::InitNotPlaced { symbol: init.symbol });
            };
            if matches!(datum.place, DataPlace::Zeroed { .. }) {
                return Err(ExportError::InitBadDatum { symbol: init.symbol, why: "zeroed initializer static has no function pointers" });
            }
            if datum.bytes.is_empty() || datum.bytes.len() % 8 != 0 {
                return Err(ExportError::InitBadDatum { symbol: init.symbol, why: "initializer static length must be a non-zero multiple of 8 bytes" });
            }
            let d_u32 = u32::try_from(d).map_err(|cause| ExportError::Integer { cause, what: "an initializer datum index", len: u64::try_from(d).unwrap_or(u64::MAX) })?;
            if let Some(flag) = is_init.get_mut(d) {
                *flag = true;
            }
            sorted_inits.push(d_u32);
            rust_inits_bytes = rust_inits_bytes.saturating_add(u64::try_from(datum.bytes.len()).unwrap_or(u64::MAX));
        }
    }
    let native_tail_len = init_plan.native_tail_len();
    if native_tail_len % 8 != 0 {
        return Err(ExportError::TooLarge { what: "unaligned native Inits tail", len: native_tail_len });
    }
    let total_inits_bytes = init_plan.fixed_slot_bytes()
        .saturating_add(rust_inits_bytes)
        .saturating_add(native_tail_len);
    // Validate, deduplicate, and deterministically group custom `#[link_section]` statics by
    // `(segment, section)` with elements ordered by ascending `Symbol` (Rule 25).
    let mut is_custom = LinearGuard::new(CapVec::from_elem(false, data.len()), move |v| v.drop_with(alloc));
    let mut custom_entries = LinearGuard::new(CapVec::try_with_capacity(init_plan.sections.len())
        .map_err(|cause| ExportError::Allocation { what: "custom section entries", cause })?, move |v| v.drop_with(alloc));
    let mut custom_groups = LinearGuard::new(CapVec::<CustomGroup<'r>>::new(), move |v| v.drop_with(alloc));
    if !init_plan.sections.is_empty() {
        for sec in init_plan.sections {
            let (seg, name) = parse_link_section(init_plan.platform, sec.section)
                .map_err(|why| ExportError::SectionBadDatum { symbol: sec.symbol, why })?;
            let target = Target { space: Space::Static, symbol: sec.symbol };
            let Some(d) = find_data(data, by_target, target) else {
                return Err(ExportError::SectionNotPlaced { symbol: sec.symbol });
            };
            if is_init.get(d).copied().unwrap_or(false) {
                return Err(ExportError::SectionBadDatum {
                    symbol: sec.symbol,
                    why: "static is already placed in an initializer section",
                });
            }
            let d_u32 = u32::try_from(d).map_err(|cause| ExportError::Integer { cause,
                what: "a custom section datum index",
                len: u64::try_from(d).unwrap_or(u64::MAX),
            })?;
            custom_entries.push((seg, name, sec.symbol, d_u32));
        }
        custom_entries.sort_unstable_by(|a, b| a.2.cmp(&b.2).then_with(|| (a.0, a.1).cmp(&(b.0, b.1))));
        for pair in custom_entries.windows(2) {
            if let (Some(a), Some(b)) = (pair.first(), pair.get(1)) {
                if a.2 == b.2 && (a.0, a.1) != (b.0, b.1) {
                    return Err(ExportError::SectionBadDatum {
                        symbol: a.2,
                        why: "static is assigned to two different sections",
                    });
                }
            }
        }
        dedup_by(&mut custom_entries, |later, kept| later.2 == kept.2);
        custom_entries.sort_unstable_by(|a, b| (a.0, a.1, a.2).cmp(&(b.0, b.1, b.2)));
        for &(_, _, _, d) in custom_entries.iter() {
            if let Some(flag) = is_custom.get_mut(to_idx(d)) {
                *flag = true;
            }
        }
        let mut g_start = 0usize;
        while g_start < custom_entries.len() {
            let (seg, name, _, _) = *layout_row(&custom_entries, g_start, "custom section")?;
            let mut g_end = g_start + 1;
            while custom_entries.get(g_end).map_or(false, |row| row.0 == seg && row.1 == name) {
                g_end += 1;
            }
            let mut group_align = 1u32;
            let mut writable = init_plan.platform == Platform::MacosArm64 && seg == "__DATA";
            for &(_, _, _, d) in custom_entries.get(g_start..g_end)
                .ok_or(ExportError::TooLarge { what: "custom section group", len: usize_to_u64(g_end) })? {
                if let Some(datum) = data.get(to_idx(d)) {
                    group_align = group_align.max(datum.align);
                    if datum.place == DataPlace::Writable {
                        writable = true;
                    }
                }
            }
            custom_groups.push(CustomGroup { segment: seg, section: name, start: g_start, end: g_end, align: group_align, writable });
            g_start = g_end;
        }
    }
    Ok(DatumSections {
        is_init: LinearGuard::dismiss(is_init),
        is_custom: LinearGuard::dismiss(is_custom),
        sorted_inits: LinearGuard::dismiss(sorted_inits),
        custom_entries: LinearGuard::dismiss(custom_entries),
        custom_groups: LinearGuard::dismiss(custom_groups),
        total_inits_bytes,
    })
}

/// Lays out the const and data regions, refusing images past [`IMAGE_LIMIT`].
fn lay_out_const_and_data<'r>(
    members: &[Member<'_>],
    order: &[u32],
    rep: &[u32],
    data: &[Data<'r>],
    by_target: &[u32],
    datum_sections: &DatumSections<'r>,
    data_dedup: Option<&DataDedupPlan>,
    imports_len: usize,
    fn_got_count: usize,
    tls_plan: Option<TlsPlan>,
    init_plan: InitPlan<'_, 'r>,
    text_end: u64,
    plan: Plan,
    tail: u64,
) -> Result<ConstAndData<'r>, ExportError> using alloc: Alloc<'_> {
    let n = members.len();
    let page = plan.page;
    let DatumSections {
        is_init, is_custom, sorted_inits, custom_entries, custom_groups, total_inits_bytes,
    } = datum_sections;
    let total_inits_bytes = *total_inits_bytes;
    // Gather all `Space::Tls` data in deterministic symbol order (already sorted in `by_target`).
    let mut tls_targets = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    for &d in by_target.iter() {
        let datum = layout_row(data, to_idx(d), "TLS datum")?;
        if datum.target.space == Space::Tls {
            if usize_to_u64(tls_targets.len()) >= TLS_CAP {
                return Err(ExportError::TooLarge { what: "the thread-local table's CAP (65536)", len: TLS_CAP + 1 });
            }
            tls_targets.push((datum.target.symbol, d));
        }
    }
    let tls_count = usize_to_u64(tls_targets.len());
    // The const region: the writer's head, the GOT, optional initializer array, TLS index words,
    // TLS `VarRow` table, relro parts, read-only data and TLS templates.
    let const_at = image_end(text_end, tail, page)?;
    // Pre-compute capacity bounds so neither vector reallocates on large binaries.
    let got_len = usize_to_u64(imports_len).saturating_add(usize_to_u64(fn_got_count)).saturating_mul(8);
    if got_len > IMAGE_LIMIT.saturating_sub(const_at) {
        return Err(ExportError::TooLarge { what: "the GOT", len: got_len });
    }
    // Track absolute const addresses. Ordinary data alignments divide the page size.
    // Windows TLS may need extra padding once the writable base is known.
    let got_start = image_end(const_at, plan.const_head, 8)?;
    let inits_start = image_end(got_start, got_len, 1)?;
    let mut est_konst = image_end(inits_start, total_inits_bytes, 1)?;
    let append = |cursor, align, len| image_end(image_end(cursor, 0, align)?, len, 1);
    let est_post_tables = est_konst;
    if !tls_targets.is_empty() {
        est_konst = image_end(est_konst, 0, 16)?;
    }
    // TLS_CAP bounds both table sizes.
    let static_tls = init_plan.platform == Platform::WindowsArm64 && tls_plan.is_some();
    let tls_row_bytes = if static_tls { 8 } else { TLS_ROW_BYTES };
    let tls_rows_len = tls_targets.len() * tls_row_bytes;
    est_konst = image_end(est_konst, tls_count * 8 + usize_to_u64(tls_rows_len), 1)?;
    for (pos, &i) in order.iter().enumerate() {
        if to_idx(*layout_row(rep, pos, "representative")?) != pos {
            continue;
        }
        let member = layout_row(members, to_idx(i), "RELRO member")?;
        let rlen = usize_to_u64(member.relro().len());
        if rlen > 0 {
            est_konst = append(est_konst, member.relro_alignment()?, rlen)?;
        }
    }
    let mut est_data = 0u64;
    let mut template_len = 0u64;
    let mut template_align = 16u32;
    let mut data_home = LinearGuard::new(CapVec::from_elem(0, data.len()), move |v| v.drop_with(alloc));
    for &d in by_target.iter() {
        let idx = to_idx(d);
        if *layout_row(&is_init, idx, "initializer flag")? || *layout_row(&is_custom, idx, "custom section flag")? {
            continue;
        }
        let datum = layout_row(data, idx, "datum")?;
        // Compute offsets once in symbol order. Once the writable region is placed, data_home
        // becomes an RVA again so pointers inside the template use the usual datum fixups.
        if static_tls && datum.target.space == Space::Tls {
            template_align = template_align.max(datum.align);
            let len = match datum.place {
                DataPlace::Zeroed { len } => len,
                DataPlace::ReadOnly | DataPlace::Writable => usize_to_u64(datum.bytes.len()),
            };
            let align = if datum.words.is_empty() { datum.align } else { datum.align.max(8) };
            let offset = image_end(template_len, 0, u64::from(align))?;
            *layout_row_mut(&mut data_home, idx, "Windows TLS offset")? = offset;
            template_len = offset.checked_add(len)
                .ok_or(ExportError::TooLarge { what: "Windows TLS template", len: u64::MAX })?;
            if template_len >= IMAGE_LIMIT {
                return Err(ExportError::TooLarge { what: "Windows TLS template", len: template_len });
            }
            continue;
        }
        let in_const = match datum.target.space {
            Space::Tls => !matches!(datum.place, DataPlace::Zeroed { .. }) && !datum.bytes.is_empty(),
            Space::Static | Space::Vtable => datum.place == DataPlace::ReadOnly,
            Space::Func | Space::Outside | Space::WeakOutside => false,
        };
        if in_const {
            if data_representative(data_dedup, d)? != d {
                continue;
            }
            if est_konst == est_post_tables {
                est_konst = image_end(est_konst, 0, 16)?;
            }
            let align = match data_dedup {
                Some(dedup) => *layout_row(&dedup.effective_align, idx, "data alignment")?,
                None => datum.align,
            };
            est_konst = append(est_konst, u64::from(align), usize_to_u64(datum.bytes.len()))?;
        } else if datum.target.space != Space::Tls && datum.place == DataPlace::Writable {
            est_data = append(est_data, u64::from(datum.align), usize_to_u64(datum.bytes.len()))?;
        }
    }
    if static_tls {
        // Reserve a real slot even if every thread-local has size zero.
        template_len = template_len.max(1);
        // The data RVA is still unknown. Allow padding after the descriptor
        // and directory even when the template needs more than a page.
        est_data = append(est_data, 16, 56 + u64::from(template_align - 1) + template_len)?;
    } else if tls_plan.is_some() {
        est_data = append(est_data, 8, usize_to_u64(blaze_code::tls::DESC_BYTES))?;
    }
    for g in custom_groups.iter() {
        let target_est = if g.writable { &mut est_data } else { &mut est_konst };
        *target_est = image_end(*target_est, 0, u64::from(g.align))?;
        for &(_, _, _, d) in custom_entries.get(g.start..g.end)
                .ok_or(ExportError::TooLarge { what: "custom section group", len: usize_to_u64(g.end) })? {
            let datum = layout_row(data, to_idx(d), "custom section datum")?;
            let len = match datum.place {
                DataPlace::Zeroed { len } => len,
                DataPlace::ReadOnly | DataPlace::Writable => usize_to_u64(datum.bytes.len()),
            };
            *target_est = append(*target_est, u64::from(datum.align), len)?;
        }
    }
    image_end(image_end(est_konst, 0, page)?, est_data, 16)?;
    let const_len = est_konst - const_at;
    let const_capacity = usize::try_from(const_len)
        .map_err(|cause| ExportError::Integer { cause, what: "const region", len: const_len })?;
    let mut konst = LinearGuard::new(
        CapVec::try_with_capacity(const_capacity).map_err(|cause| ExportError::Allocation { what: "const region", cause })?,
        move |v| v.drop_with(alloc),
    );
    let const_head = usize::try_from(plan.const_head)
        .map_err(|cause| ExportError::Integer { cause, what: "const region header", len: plan.const_head })?;
    resize_zero(&mut konst, const_head)?;
    pad_to(&mut konst, const_at, 8)?;
    let got_len = usize::try_from(got_len).map_err(|cause| ExportError::Integer { cause, what: "the GOT", len: got_len })?;
    extend_zeros(&mut konst, got_len)?;
    let fixed_bytes = init_plan.fixed_slot_bytes();
    let tls_init_at = init_plan.tls_init_fn.map(|_| inits_start);
    let bootstrap_init_at = init_plan.bootstrap_init_fn.map(|_| inits_start + (fixed_bytes - 8));
    let fixed_len = usize::try_from(fixed_bytes)
        .map_err(|cause| ExportError::Integer { cause, what: "initializer slots", len: fixed_bytes })?;
    extend_zeros(&mut konst, fixed_len)?;
    for &d in sorted_inits.iter() {
        let idx = to_idx(d);
        let datum = layout_row(data, idx, "initializer datum")?;
        *layout_row_mut(&mut data_home, idx, "initializer home")? = const_at + usize_to_u64(konst.len());
        konst.extend_from_slice(datum.bytes);
    }
    let native_tail_len = init_plan.native_tail_len();
    let native_inits_at = if native_tail_len > 0 {
        let at = const_at + u64::try_from(konst.len()).unwrap_or(u64::MAX);
        let tail_usize = usize::try_from(native_tail_len)
            .map_err(|cause| ExportError::Integer { cause, what: "native Inits tail", len: native_tail_len })?;
        extend_zeros(&mut konst, tail_usize)?;
        Some(at)
    } else {
        None
    };
    let inits = (total_inits_bytes > 0).then_some((inits_start, total_inits_bytes));
    // Keep `__const` (everything after `__got` and optional initializer array) 16-byte aligned
    // when non-empty so Mach-O's `__const` section header (`align = 4`) matches its start address.
    let post_tables = konst.len();
    if !tls_targets.is_empty() {
        pad_to(&mut konst, const_at, 16)?;
    }
    let tls_indices_at = const_at + u64::try_from(konst.len()).unwrap_or(u64::MAX);
    for k in 0..tls_count {
        konst.extend_from_slice(&k.to_le_bytes());
    }
    let tls_rows_at = const_at + u64::try_from(konst.len()).unwrap_or(u64::MAX);
    let tls_rows_offset = konst.len();
    extend_zeros(&mut konst, tls_rows_len)?;
    let mut relro_at = LinearGuard::new(CapVec::from_elem(0, n), move |v| v.drop_with(alloc));
    for (pos, &i) in order.iter().enumerate() {
        let r = to_idx(*layout_row(rep, pos, "representative")?);
        if r != pos {
            let canonical = to_idx(*layout_row(order, r, "RELRO order")?);
            let at = *layout_row(&relro_at, canonical, "RELRO representative")?;
            *layout_row_mut(&mut relro_at, to_idx(i), "RELRO home")? = at;
            continue;
        }
        let member = layout_row(members, to_idx(i), "RELRO member")?;
        let relro = member.relro();
        if relro.is_empty() {
            continue;
        }
        pad_to(&mut konst, const_at, member.relro_alignment()?)?;
        *layout_row_mut(&mut relro_at, to_idx(i), "RELRO home")? = const_at + usize_to_u64(konst.len());
        konst.extend_from_slice(relro);
    }
    for &d in by_target.iter() {
        let idx = to_idx(d);
        if *layout_row(&is_init, idx, "initializer flag")? || *layout_row(&is_custom, idx, "custom section flag")? {
            continue;
        }
        let datum = layout_row(data, idx, "datum")?;
        let in_const = match datum.target.space {
            Space::Tls => !static_tls && !matches!(datum.place, DataPlace::Zeroed { .. }) && !datum.bytes.is_empty(),
            Space::Static | Space::Vtable => datum.place == DataPlace::ReadOnly,
            Space::Func | Space::Outside | Space::WeakOutside => false,
        };
        if in_const {
            let canonical = to_idx(data_representative(data_dedup, d)?);
            // Representatives precede their aliases in `by_target` order.
            if canonical != idx {
                let at = *layout_row(&data_home, canonical, "data home")?;
                *layout_row_mut(&mut data_home, idx, "data home")? = at;
                continue;
            }
            if konst.len() == post_tables {
                pad_to(&mut konst, const_at, 16)?;
            }
            let align = match data_dedup {
                Some(dedup) => *layout_row(&dedup.effective_align, idx, "data alignment")?,
                None => datum.align,
            };
            pad_to(&mut konst, const_at, u64::from(align))?;
            *layout_row_mut(&mut data_home, idx, "data home")? = const_at + usize_to_u64(konst.len());
            konst.extend_from_slice(datum.bytes);
        }
    }
    let regular_const_end = const_at + usize_to_u64(konst.len());
    let mut placed_sections = LinearGuard::new(CapVec::try_with_capacity(custom_groups.len())
        .map_err(|cause| ExportError::Allocation { what: "placed sections", cause })?, move |v| v.drop_with(alloc));
    for g in custom_groups.iter() {
        if g.writable {
            continue;
        }
        pad_to(&mut konst, const_at, u64::from(g.align))?;
        let sec_start = const_at + usize_to_u64(konst.len());
        for &(_, _, _, d) in custom_entries.get(g.start..g.end)
                .ok_or(ExportError::TooLarge { what: "custom section group", len: usize_to_u64(g.end) })? {
            let idx = to_idx(d);
            let datum = layout_row(data, idx, "datum")?;
            pad_to(&mut konst, const_at, u64::from(datum.align))?;
            *layout_row_mut(&mut data_home, idx, "data home")? = const_at + usize_to_u64(konst.len());
            match datum.place {
                DataPlace::Zeroed { len } => {
                    let add = usize::try_from(len).map_err(|cause| ExportError::Integer { cause, what: "a custom section datum", len })?;
                    extend_zeros(&mut konst, add)?;
                }
                DataPlace::ReadOnly | DataPlace::Writable => konst.extend_from_slice(datum.bytes),
            }
        }
        let sec_end = const_at + usize_to_u64(konst.len());
        placed_sections.push(PlacedSection {
            segment: g.segment,
            section: g.section,
            at: sec_start,
            len: sec_end - sec_start,
            align: g.align,
            writable: false,
        });
    }
    // Windows uses an offset per index. Runtime-managed TLS uses a full VarRow per index.
    for (k, &(_, d)) in tls_targets.iter().enumerate() {
        // TLS_CAP bounds k and the full table already fits the const region.
        let start = tls_rows_offset + k * tls_row_bytes;
        let dst = konst.get_mut(start..).and_then(|tail| tail.get_mut(..tls_row_bytes))
            .ok_or(ExportError::TooLarge { what: "TLS row offset", len: usize_to_u64(start) })?;
        if static_tls {
            let offset = *layout_row(&data_home, to_idx(d), "Windows TLS offset")?;
            dst.copy_from_slice(&offset.to_le_bytes());
            continue;
        }
        let datum = layout_row(data, to_idx(d), "TLS row datum")?;
        let (size, init_len) = match datum.place {
            DataPlace::Zeroed { len } => (len, 0u64),
            DataPlace::ReadOnly | DataPlace::Writable => {
                let len = u64::try_from(datum.bytes.len()).unwrap_or(u64::MAX);
                (len, len)
            }
        };
        // At least 8-byte alignment: macOS `aligned_alloc` refuses smaller alignments.
        let align = u64::from(datum.align).max(8);
        let row = tls_var_row(size, align, 0, init_len);
        dst.copy_from_slice(&row);
    }
    // The data region: writable data, optional TLS `Desc`, then zeroed data with no file bytes.
    let data_at = image_end(const_at, usize_to_u64(konst.len()), page)?;
    let data_capacity = usize::try_from(est_data)
        .map_err(|cause| ExportError::Integer { cause, what: "data region", len: est_data })?;
    let mut bytes = LinearGuard::new(
        CapVec::try_with_capacity(data_capacity).map_err(|cause| ExportError::Allocation { what: "data region", cause })?,
        move |v| v.drop_with(alloc),
    );
    for &d in by_target.iter() {
        let idx = to_idx(d);
        if *layout_row(&is_init, idx, "initializer flag")? || *layout_row(&is_custom, idx, "custom section flag")? {
            continue;
        }
        let datum = layout_row(data, idx, "datum")?;
        if datum.target.space != Space::Tls && datum.place == DataPlace::Writable {
            pad_to(&mut bytes, data_at, u64::from(datum.align))?;
            *layout_row_mut(&mut data_home, idx, "data home")? = data_at + usize_to_u64(bytes.len());
            bytes.extend_from_slice(datum.bytes);
        }
    }
    let mut windows_tls = None;
    let tls_desc = match tls_plan {
        Some(t) if static_tls => {
            pad_to(&mut bytes, data_at, 16)?;
            let at = data_at + usize_to_u64(bytes.len());
            // The loader writes a DWORD at the descriptor. The pointer at +8 addresses
            // the offset table. IMAGE_TLS_DIRECTORY64 immediately follows both slots.
            extend_zeros(&mut bytes, 16)?;
            let directory = data_at + usize_to_u64(bytes.len());
            // Three rebased pointers, null callbacks and zero SizeOfZeroFill.
            extend_zeros(&mut bytes, 36)?;
            let characteristics = (template_align.trailing_zeros() + 1) << 20;
            bytes.extend_from_slice(&characteristics.to_le_bytes());
            pad_to(&mut bytes, data_at, u64::from(template_align))?;
            let start = data_at + usize_to_u64(bytes.len());
            let template = bytes.len();
            extend_zeros(&mut bytes, usize::try_from(template_len)
                .map_err(|cause| ExportError::Integer { cause, what: "Windows TLS template", len: template_len })?)?;
            for &(_, d) in tls_targets.iter() {
                let idx = to_idx(d);
                let datum = layout_row(data, idx, "Windows TLS datum")?;
                let home = layout_row_mut(&mut data_home, idx, "Windows TLS offset")?;
                let offset = usize::try_from(*home)
                    .map_err(|cause| ExportError::Integer { cause, what: "Windows TLS offset", len: *home })?;
                let dst = bytes.get_mut(template..).and_then(|tail| tail.get_mut(offset..))
                    .and_then(|tail| tail.get_mut(..datum.bytes.len()))
                    .ok_or(ExportError::TooLarge { what: "Windows TLS offset", len: *home })?;
                dst.copy_from_slice(datum.bytes);
                *home += start;
            }
            windows_tls = Some(WindowsTls { directory, start, end: start + template_len });
            Some((t.descriptor, at))
        }
        Some(t) => {
            pad_to(&mut bytes, data_at, 8)?;
            let at = data_at + u64::try_from(bytes.len()).unwrap_or(u64::MAX);
            bytes.extend_from_slice(&tls_descriptor(0, t.initial_root, tls_count, tls_count, 0));
            Some((t.descriptor, at))
        }
        None => None,
    };
    let regular_data_end = data_at + usize_to_u64(bytes.len());
    for g in custom_groups.iter() {
        if !g.writable {
            continue;
        }
        pad_to(&mut bytes, data_at, u64::from(g.align))?;
        let sec_start = data_at + usize_to_u64(bytes.len());
        for &(_, _, _, d) in custom_entries.get(g.start..g.end)
                .ok_or(ExportError::TooLarge { what: "custom section group", len: usize_to_u64(g.end) })? {
            let idx = to_idx(d);
            let datum = layout_row(data, idx, "datum")?;
            pad_to(&mut bytes, data_at, u64::from(datum.align))?;
            *layout_row_mut(&mut data_home, idx, "data home")? = data_at + usize_to_u64(bytes.len());
            match datum.place {
                DataPlace::Zeroed { len } => {
                    let add = usize::try_from(len).map_err(|cause| ExportError::Integer { cause, what: "a custom section datum", len })?;
                    extend_zeros(&mut bytes, add)?;
                }
                DataPlace::ReadOnly | DataPlace::Writable => bytes.extend_from_slice(datum.bytes),
            }
        }
        let sec_end = data_at + usize_to_u64(bytes.len());
        placed_sections.push(PlacedSection {
            segment: g.segment,
            section: g.section,
            at: sec_start,
            len: sec_end - sec_start,
            align: g.align,
            writable: true,
        });
    }
    placed_sections.sort_unstable_by(|a, b| (a.segment, a.section).cmp(&(b.segment, b.section)));
    let zero_at = image_end(data_at, usize_to_u64(bytes.len()), 16)?;
    let mut zero_end = zero_at;
    for &d in by_target.iter() {
        let idx = to_idx(d);
        if *layout_row(&is_init, idx, "initializer flag")? || *layout_row(&is_custom, idx, "custom section flag")? {
            continue;
        }
        let datum = layout_row(data, idx, "datum")?;
        if datum.target.space != Space::Tls {
            if let DataPlace::Zeroed { len } = datum.place {
                zero_end = image_end(zero_end, 0, u64::from(datum.align))?;
                *layout_row_mut(&mut data_home, idx, "data home")? = zero_end;
                zero_end = image_end(zero_end, len, 1)?;
            }
        }
    }
    let end = image_end(zero_end, 0, page)?;
    Ok(ConstAndData {
        const_at,
        konst: LinearGuard::dismiss(konst),
        regular_const_end,
        got_at: got_start,
        inits,
        tls_init_at,
        tls_init_fn: init_plan.tls_init_fn,
        bootstrap_init_at,
        bootstrap_init_fn: init_plan.bootstrap_init_fn,
        native_inits_at,
        tls_indices_at,
        tls_rows_at,
        tls_desc,
        windows_tls,
        tls_targets: LinearGuard::dismiss(tls_targets),
        relro_at: LinearGuard::dismiss(relro_at),
        data_home: LinearGuard::dismiss(data_home),
        placed_sections: LinearGuard::dismiss(placed_sections),
        data_at,
        data: LinearGuard::dismiss(bytes),
        regular_data_end,
        zero_at,
        zero_end,
        end,
    })
}

const EMPTY_SLOT: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct SymSlot {
    symbol: Symbol,
    idx: u32,
}

#[derive(Clone, Copy)]
struct TargetSlot {
    target: Target,
    idx: u32,
}

#[inline]
fn hash_symbol_bytes(b: &[u8; 32]) -> usize {
    let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] = *b;
    let w0 = u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]);
    let w1 = u64::from_le_bytes([b8, b9, b10, b11, b12, b13, b14, b15]);
    let w2 = u64::from_le_bytes([b16, b17, b18, b19, b20, b21, b22, b23]);
    let w3 = u64::from_le_bytes([b24, b25, b26, b27, b28, b29, b30, b31]);
    let mut h = w0.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ w1.rotate_left(17) ^ w2.rotate_left(33) ^ w3.rotate_left(49);
    h = (h ^ (h >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    h = (h ^ (h >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    // The probe mask needs only the low pointer-width bits of the hash.
    let mut low = [0; core::mem::size_of::<usize>()];
    for (dst, byte) in low.iter_mut().zip((h ^ (h >> 31)).to_le_bytes()) {
        *dst = byte;
    }
    usize::from_le_bytes(low)
}

#[inline]
fn hash_target(t: Target) -> usize {
    hash_symbol_bytes(&t.symbol.0).wrapping_add(usize::from(t.space.wire_byte()).wrapping_mul(0x517C_C1B7))
}

fn table_cap(len: usize) -> Result<usize, ExportError> {
    if len == 0 {
        return Ok(0);
    }
    // Every stored index must fit below the empty-slot sentinel.
    u32::try_from(len).map_err(|cause| ExportError::Integer {
        cause, what: "lookup table entries", len: usize_to_u64(len),
    })?;
    len.checked_mul(2).and_then(usize::checked_next_power_of_two)
        .map(|cap| cap.max(8))
        .ok_or(ExportError::TooLarge { what: "lookup table capacity", len: usize_to_u64(len) })
}

/// O(1) symbol, datum, and import lookup tables stored in caller-allocated flat power-of-2 slices
/// whose borrowed [`FastIndicesView`] is `Copy + Sync` for parallel `ExportRunner` workers
/// without storing the allocator. Output order is independent of lookup-table order.
#[blaze::linear]
pub(crate) struct FastIndices {
    sym_to_member: CapVec<SymSlot>,
    target_to_data: CapVec<TargetSlot>,
    import_to_idx: CapVec<SymSlot>,
}

#[derive(Clone, Copy)]
pub(crate) struct FastIndicesView<'a> {
    sym_to_member: &'a [SymSlot],
    target_to_data: &'a [TargetSlot],
    import_to_idx: &'a [SymSlot],
}

impl FastIndices {
    fn build(
        members: &[Member<'_>],
        data: &[Data<'_>],
        imports: &[Import<'_>],
    ) -> Result<Self, ExportError> using alloc: Alloc<'_> {
        let sym_cap = table_cap(members.len())?;
        let data_cap = table_cap(data.len())?;
        let imp_cap = table_cap(imports.len())?;
        let mut sym_to_member = LinearGuard::new(CapVec::try_from_elem(
            SymSlot { symbol: Symbol([0; 32]), idx: EMPTY_SLOT },
            sym_cap,
        ).map_err(|cause| ExportError::Allocation { what: "layout lookup table", cause })?, move |v| v.drop_with(alloc));
        if sym_cap > 0 {
            let mask = sym_cap - 1;
            let slots = sym_to_member.as_mut_slice();
            for (i, m) in members.iter().enumerate() {
                let sym = m.symbol();
                let mut pos = hash_symbol_bytes(&sym.0) & mask;
                while slots.get(pos).map_or(false, |s| s.idx != EMPTY_SLOT) {
                    pos = (pos + 1) & mask;
                }
                if let Some(slot) = slots.get_mut(pos) {
                    *slot = SymSlot { symbol: sym, idx: to_u32(i) };
                }
            }
        }

        let mut target_to_data = LinearGuard::new(CapVec::try_from_elem(
            TargetSlot { target: Target { space: Space::Func, symbol: Symbol([0; 32]) }, idx: EMPTY_SLOT },
            data_cap,
        ).map_err(|cause| ExportError::Allocation { what: "layout lookup table", cause })?, move |v| v.drop_with(alloc));
        if data_cap > 0 {
            let mask = data_cap - 1;
            let slots = target_to_data.as_mut_slice();
            for (d, datum) in data.iter().enumerate() {
                let mut pos = hash_target(datum.target) & mask;
                while slots.get(pos).map_or(false, |s| s.idx != EMPTY_SLOT) {
                    pos = (pos + 1) & mask;
                }
                if let Some(slot) = slots.get_mut(pos) {
                    *slot = TargetSlot { target: datum.target, idx: to_u32(d) };
                }
            }
        }

        let mut import_to_idx = LinearGuard::new(CapVec::try_from_elem(
            SymSlot { symbol: Symbol([0; 32]), idx: EMPTY_SLOT },
            imp_cap,
        ).map_err(|cause| ExportError::Allocation { what: "layout lookup table", cause })?, move |v| v.drop_with(alloc));
        if imp_cap > 0 {
            let mask = imp_cap - 1;
            let slots = import_to_idx.as_mut_slice();
            for (k, imp) in imports.iter().enumerate() {
                let mut pos = hash_symbol_bytes(&imp.symbol.0) & mask;
                while slots.get(pos).map_or(false, |s| s.idx != EMPTY_SLOT) {
                    pos = (pos + 1) & mask;
                }
                if let Some(slot) = slots.get_mut(pos) {
                    *slot = SymSlot { symbol: imp.symbol, idx: to_u32(k) };
                }
            }
        }

        Ok(Self {
            sym_to_member: LinearGuard::dismiss(sym_to_member),
            target_to_data: LinearGuard::dismiss(target_to_data),
            import_to_idx: LinearGuard::dismiss(import_to_idx),
        })
    }

    #[inline]
    fn view(&self) -> FastIndicesView<'_> {
        FastIndicesView {
            sym_to_member: self.sym_to_member.as_slice(),
            target_to_data: self.target_to_data.as_slice(),
            import_to_idx: self.import_to_idx.as_slice(),
        }
    }

    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        self.sym_to_member.free();
        self.target_to_data.free();
        self.import_to_idx.free();
    }
}

impl FastIndicesView<'_> {
    #[inline]
    fn lookup_sym(table: &[SymSlot], symbol: Symbol) -> Option<usize> {
        if table.is_empty() {
            return None;
        }
        let mask = table.len() - 1;
        let mut pos = hash_symbol_bytes(&symbol.0) & mask;
        loop {
            let slot = table.get(pos)?;
            if slot.idx == EMPTY_SLOT {
                return None;
            }
            if slot.symbol == symbol {
                return Some(to_idx(slot.idx));
            }
            pos = (pos + 1) & mask;
        }
    }

    #[inline]
    fn lookup_target(table: &[TargetSlot], target: Target) -> Option<usize> {
        if table.is_empty() {
            return None;
        }
        let mask = table.len() - 1;
        let mut pos = hash_target(target) & mask;
        loop {
            let slot = table.get(pos)?;
            if slot.idx == EMPTY_SLOT {
                return None;
            }
            if slot.target == target {
                return Some(to_idx(slot.idx));
            }
            pos = (pos + 1) & mask;
        }
    }

    #[inline]
    fn member_of(self, symbol: Symbol) -> Option<usize> {
        Self::lookup_sym(self.sym_to_member, symbol)
    }

    fn for_each_callee(self, member: &Member<'_>, caller: usize, mut emit: impl FnMut(usize)) {
        for_each_direct_call(member.record, |target| {
            if target.space != Space::Func {
                return;
            }
            if let Some(v) = self.member_of(target.symbol).filter(|&v| v != caller) {
                emit(v);
            }
        });
    }

    #[inline]
    fn import_of(self, symbol: Symbol) -> Option<usize> {
        Self::lookup_sym(self.import_to_idx, symbol)
    }

    #[inline]
    fn target_home(
        self,
        home: &[u64],
        data_home: &[u64],
        tls_desc: Option<(Symbol, u64)>,
        t: Target,
    ) -> Option<u64> {
        match t.space {
            Space::Func => Self::lookup_sym(self.sym_to_member, t.symbol).and_then(|i| home.get(i).copied()),
            Space::Static | Space::Vtable => {
                if t.space == Space::Static {
                    if let Some((sym, at)) = tls_desc {
                        if t.symbol == sym {
                            return Some(at);
                        }
                    }
                }
                Self::lookup_target(self.target_to_data, t).and_then(|d| data_home.get(d).copied())
            }
            Space::Tls | Space::Outside | Space::WeakOutside => None,
        }
    }
}

impl<'r> ConstAndData<'r> {
    /// Emits every placed record's word fixups, every datum's word fixups, and the TLS descriptor,
    /// `VarRow` `init` and `__mod_init_func` fixups into `fixups`, sorts them by offset, and
    /// assembles the final [`Laid`] image alongside tables for
    /// [`TextEmitPlan`] direct-write emission.
    #[blaze::consumes]
    fn finish_with_indices<'a>(
        self,
        members: &[Member<'_>],
        indices: &FastIndices,
        order: &[u32],
        rep: &[u32],
        home: &[u64],
        data: &[Data<'r>],
        by_target: &[u32],
        data_dedup: Option<&DataDedupPlan>,
        entry_member: usize,
        plan: Plan,
        tail: u64,
        text: CapVec<u8>,
        deferred_text_len: u64,
        imports: CapVec<Import<'r>>,
        fixups: CapVec<Fixup>,
        placed: CapVec<Placed>,
    ) -> Result<
        (
            Laid<'a, 'r>,
            CapVec<u64>,
            CapVec<u64>,
            CapVec<(Symbol, u32)>,
            u64,
            Option<(Symbol, u64)>,
            u64,
        ),
        ExportError,
    > using alloc: Alloc<'a> {
        let Self {
            const_at,
            konst,
            regular_const_end,
            got_at,
            inits,
            tls_init_at,
            tls_init_fn,
            bootstrap_init_at,
            bootstrap_init_fn,
            native_inits_at,
            tls_indices_at,
            tls_rows_at,
            tls_desc,
            windows_tls,
            tls_targets,
            relro_at,
            data_home,
            placed_sections,
            data_at,
            data: bytes,
            regular_data_end,
            zero_at,
            zero_end,
            end,
        } = self;
        let mut konst = LinearGuard::new(konst, move |v| v.drop_with(alloc));
        let imports = LinearGuard::new(imports, move |v| v.drop_with(alloc));
        let mut fixups = LinearGuard::new(fixups, move |v| v.drop_with(alloc));
        let placed = LinearGuard::new(placed, move |v| v.drop_with(alloc));
        let text = LinearGuard::new(text, move |v| v.drop_with(alloc));
        let bytes = LinearGuard::new(bytes, move |v| v.drop_with(alloc));
        let placed_sections = LinearGuard::new(placed_sections, move |v| v.drop_with(alloc));
        let relro_at = LinearGuard::new(relro_at, move |v| v.drop_with(alloc));
        let data_home = LinearGuard::new(data_home, move |v| v.drop_with(alloc));
        let tls_targets = LinearGuard::new(tls_targets, move |v| v.drop_with(alloc));
        let indices_view = indices.view();
        let import_of = |symbol: Symbol| indices_view.import_of(symbol);
        let home_of = |t: Target| indices_view.target_home(home, &data_home, tls_desc, t);
        let tls_index_of = |symbol: Symbol| -> Option<u32> {
            let idx = tls_targets.binary_search_by_key(&symbol, |&(s, _)| s).ok()?;
            u32::try_from(idx).ok()
        };
        // Pre-reserve exact upper bound of word fixups to eliminate doubling reallocations.
        let overflow = ExportError::TooLarge { what: "fixup count", len: u64::MAX };
        let mut additional_fixups = tls_targets.len().checked_add(3).ok_or(overflow)?;
        for (pos, &i) in order.iter().enumerate() {
            if to_idx(*layout_row(rep, pos, "representative")?) == pos {
                additional_fixups = additional_fixups.checked_add(layout_row(members, to_idx(i), "member")?.words()).ok_or(overflow)?;
            }
        }
        for &d in by_target.iter() {
            additional_fixups = additional_fixups.checked_add(layout_row(data, to_idx(d), "data")?.words.len()).ok_or(overflow)?;
        }
        fixups.try_reserve(additional_fixups)
            .map_err(|cause| ExportError::Allocation { what: "image fixups", cause })?;
        // Emit `__mod_init_func` rebase (macOS TLS startup initializer).
        if let (Some(at), Some(init_sym)) = (tls_init_at, tls_init_fn) {
            if let Some(target) = home_of(Target { space: Space::Func, symbol: init_sym }) {
                fixups.push(Fixup { at, to: FixTo::Rebase { target } });
            }
        }
        // Emit exporter-reserved bootstrap initializer rebase (strictly ahead of all user inits).
        if let (Some(at), Some(init_sym)) = (bootstrap_init_at, bootstrap_init_fn) {
            if let Some(target) = home_of(Target { space: Space::Func, symbol: init_sym }) {
                fixups.push(Fixup { at, to: FixTo::Rebase { target } });
            }
        }
        // PE32+ uses absolute VAs for StartAddressOfRawData, EndAddressOfRawData and AddressOfIndex.
        if let (Some((_, desc_at)), Some(tls)) = (tls_desc, windows_tls) {
            fixups.push(Fixup { at: desc_at + 8, to: FixTo::Rebase { target: tls_rows_at } });
            fixups.push(Fixup { at: tls.directory, to: FixTo::Rebase { target: tls.start } });
            fixups.push(Fixup { at: tls.directory + 8, to: FixTo::Rebase { target: tls.end } });
            fixups.push(Fixup { at: tls.directory + 16, to: FixTo::Rebase { target: desc_at } });
        } else if let Some((_, desc_at)) = tls_desc.filter(|_| !tls_targets.is_empty()) {
            let desc_vars_off = u64::try_from(DESC_VARS).unwrap_or(0);
            fixups.push(Fixup { at: desc_at + desc_vars_off, to: FixTo::Rebase { target: tls_rows_at } });
            let row_init_off = u64::try_from(ROW_INIT).unwrap_or(0);
            let row_bytes = u64::try_from(TLS_ROW_BYTES).unwrap_or(0);
            for (k, &(_, d)) in tls_targets.iter().enumerate() {
                let row_at = tls_rows_at + u64::try_from(k).unwrap_or(0).saturating_mul(row_bytes);
                let target = usize::try_from(d)
                    .ok()
                    .and_then(|idx| data.get(idx).zip(data_home.get(idx)))
                    .map_or(desc_at, |(datum, &h)| {
                        if matches!(datum.place, DataPlace::Zeroed { .. }) || datum.bytes.is_empty() {
                            desc_at
                        } else {
                            h
                        }
                    });
                fixups.push(Fixup { at: row_at + row_init_off, to: FixTo::Rebase { target } });
            }
        }
        for (pos, &i) in order.iter().enumerate() {
            if to_idx(*layout_row(rep, pos, "representative")?) != pos {
                continue;
            }
            let m = layout_row(members, to_idx(i), "member")?;
            let symbol = m.symbol();
            for w in 0..m.words() {
                let word = m.word(w);
                let at = *layout_row(&relro_at, to_idx(i), "RELRO home")? + u64::from(word.at);
                let to = match word.target {
                    OWN_CODE => rebase_target_i128(symbol, at, i128::from(*layout_row(home, to_idx(i), "function home")?) + i128::from(word.addend), end)?,
                    OWN_RELRO => rebase_target_i128(symbol, at, i128::from(*layout_row(&relro_at, to_idx(i), "RELRO home")?) + i128::from(word.addend), end)?,
                    index => {
                        let t = m.target(to_idx(index));
                        match t.space {
                            Space::Tls => {
                                let Some(idx) = tls_index_of(t.symbol) else {
                                    return Err(ExportError::OutOfReach { from: symbol, target: t });
                                };
                                let value = u64::from(idx).checked_add_signed(word.addend)
                                    .ok_or(ExportError::WordOutside { from: symbol, at })?;
                                let Some(rel) = at.checked_sub(const_at).and_then(|o| usize::try_from(o).ok()) else {
                                    return Err(ExportError::WordOutside { from: symbol, at });
                                };
                                let Some(slot) = rel.checked_add(8).and_then(|e| konst.get_mut(rel..e)) else {
                                    return Err(ExportError::WordOutside { from: symbol, at });
                                };
                                slot.copy_from_slice(&value.to_le_bytes());
                                continue;
                            }
                            Space::Outside | Space::WeakOutside if word.addend != 0 => return Err(ExportError::OutsideAddend { from: symbol, target: t }),
                            Space::Outside | Space::WeakOutside => match import_of(t.symbol) {
                                Some(import) => FixTo::Bind {
                                    import: u32::try_from(import).map_err(|cause| ExportError::Integer {
                                        cause, what: "GOT import index", len: usize_to_u64(import),
                                    })?,
                                },
                                None => return Err(ExportError::OutOfReach { from: symbol, target: t }),
                            },
                            Space::Func | Space::Static | Space::Vtable => match home_of(t) {
                                Some(to) => rebase_target_i128(symbol, at, i128::from(to) + i128::from(word.addend), end)?,
                                None => return Err(ExportError::OutOfReach { from: symbol, target: t }),
                            },
                        }
                    }
                };
                fixups.push(Fixup { at, to });
            }
        }
        for &d in by_target.iter() {
            if data_representative(data_dedup, d)? != d {
                continue;
            }
            let datum = layout_row(data, to_idx(d), "data")?;
            let base = *layout_row(&data_home, to_idx(d), "data home")?;
            for w in datum.words {
                let at = base + u64::from(w.at);
                let to = match w.target {
                    // `OWN_DATUM` (`target: None`) inside a `Space::Tls` template points to an
                    // immutable `'static` sub-allocation packed in the read-only template tail
                    // (`make_template_entry` already refuses self-pointers into the TLS slot).
                    None => rebase_target_i128(datum.target.symbol, at, i128::from(base) + i128::from(w.addend), end)?,
                    Some(t) => match t.space {
                        Space::Tls => return Err(ExportError::DataTlsTarget { from: datum.target, target: t }),
                        Space::Outside | Space::WeakOutside => {
                            let Some(import) = import_of(t.symbol).filter(|_| w.addend == 0) else {
                                return Err(ExportError::DataOutOfReach { from: datum.target, target: t });
                            };
                            let import = u32::try_from(import).map_err(|cause| ExportError::Integer { cause, what: "a datum bind import index", len: usize_to_u64(import) })?;
                            FixTo::Bind { import }
                        }
                        Space::Func | Space::Static | Space::Vtable => match home_of(t) {
                            Some(to) => rebase_target_i128(datum.target.symbol, at, i128::from(to) + i128::from(w.addend), end)?,
                            None => return Err(ExportError::DataOutOfReach { from: datum.target, target: t }),
                        },
                    },
                };
                fixups.push(Fixup { at, to });
            }
        }
        fixups.sort_unstable_by_key(|f| f.at);

        let entry_at = *layout_row(home, entry_member, "function home")?;
        let tls_count = u32::try_from(tls_targets.len()).map_err(|cause| ExportError::Integer {
            cause, what: "TLS target count", len: usize_to_u64(tls_targets.len()),
        })?;
        let has_tls = tls_desc.is_some();
        let mut placed_data = LinearGuard::new(CapVec::try_with_capacity(
            by_target.len().checked_add(usize::from(has_tls)).ok_or(ExportError::TooLarge { what: "data count", len: u64::MAX })?,
        ).map_err(|cause| ExportError::Allocation { what: "placed data", cause })?, move |v| v.drop_with(alloc));
        for &d in by_target.iter() {
            let idx = to_idx(d);
            let datum = layout_row(data, idx, "placed datum")?;
            if datum.target.space == Space::Tls {
                continue;
            }
            let at = *layout_row(&data_home, idx, "placed datum home")?;
            placed_data.push(PlacedData { target: datum.target, at });
        }
        if let Some((symbol, at)) = tls_desc {
            let target = Target { space: Space::Static, symbol };
            let pos = placed_data.partition_point(|p| p.target < target);
            placed_data.insert_shift(pos, PlacedData { target, at });
        }
        let placed_member = CapVec::try_from_slice(order)
            .map_err(|cause| ExportError::Allocation { what: "placed members", cause })?;
        let laid = Laid {
            _alloc: core::marker::PhantomData,
            page: plan.page,
            text_at: plan.text_at,
            text: LinearGuard::dismiss(text),
            deferred_text_len,
            overflow_at: 0,
            overflow_len: 0,
            const_at,
            konst: LinearGuard::dismiss(konst),
            got_at,
            fn_got_at: 0,
            fn_got_count: 0,
            data_at,
            data: LinearGuard::dismiss(bytes),
            zero_at,
            zero_len: zero_end - zero_at,
            end,
            imports: LinearGuard::dismiss(imports),
            fixups: LinearGuard::dismiss(fixups),
            entry: entry_at,
            placed: LinearGuard::dismiss(placed),
            placed_data: LinearGuard::dismiss(placed_data),
            placed_sections: LinearGuard::dismiss(placed_sections),
            regular_const_end,
            regular_data_end,
            placed_member,
            tables_room: tail,
            inits,
            native_inits_at,
            has_tls,
            tls_count,
            veneers: 0,
        };
        Ok((
            laid,
            LinearGuard::dismiss(relro_at),
            LinearGuard::dismiss(data_home),
            LinearGuard::dismiss(tls_targets),
            tls_indices_at,
            tls_desc,
            got_at,
        ))
    }
}

/// The aligned end of an image range, bounded before reserving its backing bytes.
fn image_end(at: u64, len: u64, align: u64) -> Result<u64, ExportError> {
    if !align.is_power_of_two() {
        return Err(ExportError::TooLarge { what: "a power-of-two image alignment", len: align });
    }
    let end = at.checked_add(len).and_then(|n| aligned(n, align))
        .ok_or(ExportError::TooLarge { what: "an aligned image offset", len: u64::MAX })?;
    if end > IMAGE_LIMIT {
        return Err(ExportError::TooLarge { what: "adrp's 4 GiB and a chained fixup's 36-bit target", len: end });
    }
    Ok(end)
}

/// Pads `bytes` with zeros until `region_at + bytes.len()` is a multiple of `align`.
pub(crate) fn pad_to(bytes: &mut CapVec<u8>, region_at: u64, align: u64) -> Result<(), ExportError> using alloc: Alloc<'_> {
    let len = image_end(region_at, usize_to_u64(bytes.len()), align)? - region_at;
    let size = usize::try_from(len).map_err(|cause| ExportError::Integer { cause, what: "padded image region", len })?;
    bytes.try_resize(size, 0).map_err(|cause| ExportError::Allocation { what: "image region padding", cause })
}

/// Checks every datum's form and returns their indices sorted by target.
pub(crate) fn check_data(data: &[Data<'_>], tls_desc: Option<Symbol>, page: u64, platform: Platform) -> Result<CapVec<u32>, ExportError> using alloc: Alloc<'_> {
    u32::try_from(data.len()).map_err(|cause| ExportError::Integer {
        cause, what: "datum count", len: usize_to_u64(data.len()),
    })?;
    let mut by_target = LinearGuard::new(CapVec::with_capacity(data.len()), move |v| v.drop_with(alloc));
    for (i, d) in data.iter().enumerate() {
        if !matches!(d.target.space, Space::Static | Space::Vtable | Space::Tls) {
            return Err(ExportError::DataSpace { target: d.target });
        }
        if d.target.space == Space::Tls && tls_desc.is_none() {
            return Err(ExportError::NoTlsRuntime { target: d.target });
        }
        if let Some(desc) = tls_desc {
            if d.target == (Target { space: Space::Static, symbol: desc }) {
                return Err(ExportError::TwoData { target: d.target });
            }
        }
        let max_align = if d.target.space == Space::Tls && platform == Platform::WindowsArm64 {
            u64::from(WINDOWS_TLS_MAX_ALIGN)
        } else {
            page
        };
        if !d.align.is_power_of_two() || u64::from(d.align) > max_align {
            return Err(ExportError::DataAlign { target: d.target, align: d.align });
        }
        if matches!(d.place, DataPlace::Zeroed { .. }) && (!d.bytes.is_empty() || !d.words.is_empty()) {
            return Err(ExportError::ZeroedWithBytes { target: d.target });
        }
        let mut prev = None;
        for w in d.words {
            if w.at % 8 != 0 || u64::from(w.at) + 8 > usize_to_u64(d.bytes.len()) || prev.map_or(false, |at| at >= w.at) {
                return Err(ExportError::DataWordOutside { target: d.target, at: w.at });
            }
            prev = Some(w.at);
        }
        by_target.push(u32::try_from(i).map_err(|cause| ExportError::Integer {
            cause, what: "datum index", len: usize_to_u64(i),
        })?);
    }
    by_target.sort_unstable_by_key(|&i| data.get(to_idx(i)).map(|row| row.target));
    for (&a, &b) in by_target.iter().zip(by_target.iter().skip(1)) {
        let target = layout_row(data, to_idx(a), "data")?.target;
        if target == layout_row(data, to_idx(b), "data")?.target {
            return Err(ExportError::TwoData { target });
        }
    }
    Ok(LinearGuard::dismiss(by_target))
}

#[cfg(test)]
pub(crate) use crate::exttsp::MAX_CHAIN_LEN as MAX_CDSORT_CHAIN_LEN;

/// Code alignment between placed functions in `__text` (16-byte AArch64 fetch-group alignment).
const CODE_ALIGN_BYTES: u64 = 16;

fn data_representative(plan: Option<&DataDedupPlan>, index: u32) -> Result<u32, ExportError> {
    match plan {
        Some(plan) => Ok(*layout_row(&plan.rep, to_idx(index), "data representative")?),
        None => Ok(index),
    }
}

#[inline]
fn layout_row<'a, T>(rows: &'a [T], index: usize, what: &'static str) -> Result<&'a T, ExportError> {
    rows.get(index).ok_or_else(|| ExportError::TooLarge { what, len: usize_to_u64(index) })
}

#[inline]
fn layout_row_mut<'a, T>(rows: &'a mut [T], index: usize, what: &'static str) -> Result<&'a mut T, ExportError> {
    rows.get_mut(index).ok_or_else(|| ExportError::TooLarge { what, len: usize_to_u64(index) })
}

#[inline]
pub(super) fn to_idx(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

#[inline]
fn to_u32(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

/// Returns `true` when `m` contains a trap (`traps() > 0` or an AArch64 `brk` instruction) and has
/// no normal return (`ret`/`retaa`/`retab`) or tail-call branch (`b`/`br`), identifying noreturn
/// panic/trap stubs that belong in the cold tail.
///
/// Scans backwards from the end of `code` and short-circuits immediately on the first return or
/// tail-call instruction: >99% of normal functions end with `ret` in their last 1-2 words, cutting
/// instruction scanning traffic by >100x on large binaries.
fn is_trap_stub(m: &Member<'_>, is_x86_64: bool) -> bool {
    if is_x86_64 {
        return false;
    }
    let code = m.code();
    if code.len() < 4 || code.len() % 4 != 0 {
        return false;
    }
    let mut has_brk = m.traps() > 0;
    for chunk in code.chunks_exact(4).rev() {
        let Ok(bytes) = <[u8; 4]>::try_from(chunk) else {
            continue;
        };
        let inst = u32::from_le_bytes(bytes);
        // `ret` / `ret xN` / `retaa` / `retab`, the tail branch `b imm26`, the indirect tail
        // branch `br xN`.
        if a64::is_ret(inst) || inst & a64::B.0 == a64::B.1 || inst & a64::BR.0 == a64::BR.1 {
            return false;
        }
        if !has_brk && a64::brk_code(inst).is_some() {
            has_brk = true;
        }
    }
    has_brk
}

/// The cold tail includes traps and symbols reached only through relro or data.
/// A measured hot root can override the static trap classification.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reach {
    Trap,
    Unseen,
    Direct,
    Callback,
}

fn callee_range<'a>(offsets: &[usize], callees: &'a [u32], caller: usize) -> Result<&'a [u32], ExportError> {
    let start = *layout_row(offsets, caller, "callee start")?;
    let end = *layout_row(offsets, caller.saturating_add(1), "callee end")?;
    callees.get(start..end).ok_or(ExportError::TooLarge { what: "callee range", len: usize_to_u64(end) })
}

/// Induce a tier-local graph in canonical symbol order. One edge per relocation
/// keeps call-site multiplicity intact until ExtTSP canonicalizes the graph.
fn pack_tier_ext_tsp(
    tier: &[u32],
    members: &[Member<'_>],
    offsets: &[usize],
    callees: &[u32],
    ranks: &[usize],
    page: u64,
    incremental: IncrementalLayoutConfig,
    order: &mut CapVec<u32>,
) -> Result<(), ExportError> using alloc: Alloc<'_> {
    if tier.len() < 2 {
        order.extend_from_slice(tier);
        return Ok(());
    }
    let mut slot = LinearGuard::new(CapVec::from_elem(usize::MAX, members.len()), move |v| v.drop_with(alloc));
    let mut sizes = LinearGuard::new(CapVec::with_capacity(tier.len()), move |v| v.drop_with(alloc));
    let mut hotness = LinearGuard::new(CapVec::with_capacity(tier.len()), move |v| v.drop_with(alloc));
    for (i, &raw) in tier.iter().enumerate() {
        let u = to_idx(raw);
        *layout_row_mut(&mut slot, u, "tier slot")? = i;
        let bytes = aligned(incremental.placement_bytes(layout_row(members, u, "member")?.record), CODE_ALIGN_BYTES).unwrap_or(u64::MAX);
        // Oversized records cannot merge. The placement pass checks the actual u64 extent.
        sizes.push(u32::try_from(bytes).unwrap_or(u32::MAX));
        // Profile.hot supplies ranks, not counts. Retain the exporter's squared
        // reverse-rank proxy. All zeros request the shared static graph proxy.
        let rank = usize_to_u64(*layout_row(ranks, u, "profile rank")?);
        hotness.push(rank.saturating_mul(rank));
    }
    let mut edges = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    for (i, &raw) in tier.iter().enumerate() {
        let u = to_idx(raw);
        let weight = usize_to_u64(*layout_row(ranks, u, "profile rank")?).max(1);
        for &target in callee_range(offsets, callees, u)? {
            let j = *layout_row(&slot, to_idx(target), "tier slot")?;
            if j != usize::MAX {
                edges.push(crate::exttsp::CallEdge { caller: to_u32(i), callee: to_u32(j), weight });
            }
        }
    }
    LinearGuard::dismiss(slot).free();
    let packed = LinearGuard::new(crate::exttsp::order_functions_with_cap(&sizes, &hotness, &edges, page), move |v| v.drop_with(alloc));
    for &index in packed.iter() {
        order.push(*layout_row(tier, to_idx(index), "tier member")?);
    }
    LinearGuard::dismiss(packed).free();
    LinearGuard::dismiss(edges).free();
    LinearGuard::dismiss(hotness).free();
    LinearGuard::dismiss(sizes).free();
    Ok(())
}

/// Keep member indices throughout reachability and placement. Only the induced
/// graphs use symbol-sorted local indices, so neither input nor worker order can
/// affect ties. The loader's entry is resolved through its final home.
fn order_members<R: ExportRunner>(
    members: &[Member<'_>],
    by_symbol: &[u32],
    entry: usize,
    profile: Option<Profile<'_>>,
    plan: Plan,
    incremental: IncrementalLayoutConfig,
    is_x86_64: bool,
    runner: &R,
) -> Result<CapVec<u32>, ExportError> using alloc: Alloc<'_> {
    let n = members.len();
    let indices = LinearGuard::new(FastIndices::build(members, &[], &[])?, move |v| {
        with alloc = alloc { v.free(); }
    });
    let lookup = indices.view();
    let mut queue = LinearGuard::new(CapVec::with_capacity(n), move |v| v.drop_with(alloc));
    let mut ranks = LinearGuard::new(CapVec::from_elem(0usize, n), move |v| v.drop_with(alloc));
    let mut order = LinearGuard::new(CapVec::with_capacity(n), move |v| v.drop_with(alloc));
    if let Some(profile) = profile {
        for &sym in profile.hot {
            if let Some(u) = lookup.member_of(sym).filter(|&u| ranks.get(u) == Some(&0)) {
                queue.push(u);
                *layout_row_mut(&mut ranks, u, "profile rank")? = queue.len();
            }
        }
        // export_flat_pic supplies an explicit permutation through Profile.
        // Even a strong direct call must respect its requested entry offset.
        if queue.len() == n && profile.digest == [0; 32]
            && plan.page == crate::flat_pic::FLAT_PIC_PAGE
            && plan.text_at == crate::flat_pic::ENTRY_STUB_LEN
            && plan.const_head == 0
        {
            for &u in queue.iter() {
                order.push(to_u32(u));
            }
            return Ok(LinearGuard::dismiss(order));
        }
    }

    // Parallel count and fill over disjoint CSR ranges. Keep only the target
    // index here, since each range already identifies its caller.
    let mut scan = LinearGuard::new(CapVec::from_elem((usize::MAX, Reach::Unseen), n), move |v| v.drop_with(alloc));
    runner.try_for_each_chunk_mut(scan.as_mut_slice(), CALLEE_CHUNK, |start, chunk| {
        for (k, (count, state)) in chunk.iter_mut().enumerate() {
            let Some(u) = start.checked_add(k) else {
                *count = usize::MAX;
                return;
            };
            let Some(m) = members.get(u) else {
                *count = usize::MAX;
                return;
            };
            if u != entry && !m.is_made_start() && is_trap_stub(m, is_x86_64) {
                *state = Reach::Trap;
            }
            *count = 0;
            lookup.for_each_callee(m, u, |_| *count += 1);
        }
    }).map_err(|error| ExportError::Runner { what: "callee counts", error })?;
    if scan.iter().any(|&(count, _)| count == usize::MAX) {
        return Err(ExportError::IncompleteWorker { what: "callee counts" });
    }
    let mut counts = CapVec::with_capacity(n);
    let mut reach = LinearGuard::new(CapVec::with_capacity(n), move |v| v.drop_with(alloc));
    for &(count, state) in scan.iter() {
        counts.push(count);
        reach.push(state);
    }
    LinearGuard::dismiss(scan).free();
    let mut offsets = LinearGuard::new(CapVec::from_elem(0usize, n + 1), move |v| v.drop_with(alloc));
    let total = parallel_prefix_sum_usize(&counts, &mut offsets, runner);
    counts.free();
    let total = total?;
    *layout_row_mut(&mut offsets, n, "callee limit")? = total;
    let mut callees = LinearGuard::new(
        CapVec::try_from_elem(0u32, total).map_err(|cause| ExportError::Allocation { what: "callee ranges", cause })?,
        move |v| v.drop_with(alloc),
    );
    if total != 0 {
        let parts = n / CALLEE_CHUNK + usize::from(n % CALLEE_CHUNK != 0);
        let mut splits = CapVec::with_capacity(parts + 1);
        for &offset in offsets.iter().take(n).step_by(CALLEE_CHUNK) {
            splits.push(offset);
        }
        splits.push(total);
        let mut done = CapVec::<Option<bool>>::from_elem(None, parts);
        let filled = runner.try_map_splits_mut(callees.as_mut_slice(), &splits, &mut done, |part, slice| {
            let Some(start) = part.checked_mul(CALLEE_CHUNK).filter(|&u| u < n) else { return false };
            let mut output = slice.iter_mut();
            let mut filled = true;
            for u in start..start.saturating_add(CALLEE_CHUNK).min(n) {
                let Some(m) = members.get(u) else { return false };
                lookup.for_each_callee(m, u, |v| {
                    if let Some(slot) = output.next() {
                        *slot = to_u32(v);
                    } else {
                        filled = false;
                    }
                });
            }
            filled && output.next().is_none()
        });
        let complete = done.iter().all(|result| *result == Some(true));
        done.free();
        splits.free();
        filled.map_err(|error| ExportError::Runner { what: "callee ranges", error })?;
        if !complete {
            return Err(ExportError::IncompleteWorker { what: "callee ranges" });
        }
    }

    let profiled = !queue.is_empty();
    for (pos, &u) in queue.iter().enumerate() {
        *layout_row_mut(&mut ranks, u, "profile rank")? = queue.len() - pos;
        *layout_row_mut(&mut reach, u, "profile reach")? = Reach::Direct;
    }
    if *layout_row(&reach, entry, "reachability")? != Reach::Direct {
        *layout_row_mut(&mut reach, entry, "entry reach")? = Reach::Direct;
        queue.push(entry);
    }

    // A start wrapper can pass main by address. Other address-taken
    // callbacks and their callees form a second tier only without a profile.
    let enqueue_loads = |u: usize, kind: Reach, reach: &mut [Reach], queue: &mut CapVec<usize>| -> Result<(), ExportError> {
        let mut result = Ok(());
        layout_row(members, u, "callback member")?.for_each_code_func_load(|sym| {
            if let Some(v) = lookup.member_of(sym) {
                match layout_row_mut(reach, v, "callback reach") {
                    Ok(state) if *state == Reach::Unseen => {
                        *state = kind;
                        with alloc = alloc { queue.push(v); }
                    }
                    Ok(_) => {}
                    Err(error) => result = Err(error),
                }
            }
        });
        result
    };
    let mut head = 0;
    for kind in [Reach::Direct, Reach::Callback] {
        if kind == Reach::Callback {
            if profiled {
                break;
            }
            for i in 0..head {
                enqueue_loads(*layout_row(&queue, i, "member queue")?, kind, &mut reach, &mut queue)?;
            }
        }
        while head < queue.len() {
            let u = *layout_row(&queue, head, "member queue")?;
            head += 1;
            for &target in callee_range(&offsets, &callees, u)? {
                let v = to_idx(target);
                if *layout_row(&reach, v, "reachability")? == Reach::Unseen {
                    *layout_row_mut(&mut reach, v, "callee reach")? = kind;
                    queue.push(v);
                }
            }
            if kind == Reach::Direct && (u == entry || layout_row(members, u, "member")?.is_made_start()) {
                enqueue_loads(u, kind, &mut reach, &mut queue)?;
            }
        }
    }
    LinearGuard::dismiss(queue).free();
    let mut hot = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut warm = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut cold = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    for &raw in by_symbol {
        let u = to_idx(raw);
        match *layout_row(&reach, u, "reachability")? {
            Reach::Direct if profiled && *layout_row(&ranks, u, "profile rank")? == 0 => warm.push(raw),
            Reach::Direct => hot.push(raw),
            Reach::Callback => warm.push(raw),
            Reach::Trap | Reach::Unseen => cold.push(raw),
        }
    }
    LinearGuard::dismiss(reach).free();
    for tier in [hot.as_slice(), warm.as_slice()] {
        pack_tier_ext_tsp(tier, members, &offsets, &callees, &ranks, plan.page, incremental, &mut order)?;
    }
    LinearGuard::dismiss(warm).free();
    LinearGuard::dismiss(hot).free();
    LinearGuard::dismiss(ranks).free();

    // Stack order preserves the original cold affinity walk. Roots follow
    // hot/warm callers, then unreferenced symbols. Visit each body once.
    if !cold.is_empty() {
        let mut pending = LinearGuard::new(CapVec::from_elem(false, n), move |v| v.drop_with(alloc));
        for &raw in cold.iter() {
            *layout_row_mut(&mut pending, to_idx(raw), "cold member")? = true;
        }
        cold.reverse();
        let push_refs = |u: usize, root: bool, stack: &mut CapVec<u32>, pending: &[bool]| -> Result<(), ExportError> {
            let base = stack.len();
            for &raw in callee_range(&offsets, &callees, u)? {
                if *layout_row(pending, to_idx(raw), "pending member")? {
                    with alloc = alloc { stack.push(raw); }
                }
            }
            let mut push = |sym| {
                if let Some(v) = lookup.member_of(sym).filter(|&v| pending.get(v) == Some(&true)) {
                    with alloc = alloc { stack.push(to_u32(v)); }
                }
            };
            let member = layout_row(members, u, "cold member")?;
            if root {
                member.for_each_code_func_load(&mut push);
                member.for_each_relro_func_ref(&mut push);
            } else {
                member.for_each_relro_func_ref(&mut push);
                member.for_each_code_func_load(&mut push);
            }
            stack.get_mut(base..).ok_or(ExportError::TooLarge { what: "cold stack", len: usize_to_u64(base) })?.reverse();
            Ok(())
        };
        for &raw in order.iter().rev() {
            push_refs(to_idx(raw), true, &mut cold, &pending)?;
        }
        while let Some(raw) = cold.pop() {
            let u = to_idx(raw);
            if *layout_row(&pending, u, "pending member")? {
                *layout_row_mut(&mut pending, u, "cold member")? = false;
                order.push(raw);
                push_refs(u, false, &mut cold, &pending)?;
            }
        }
        LinearGuard::dismiss(pending).free();
    }
    LinearGuard::dismiss(cold).free();
    Ok(LinearGuard::dismiss(order))
}

/// Lays the program out from unified `bzcode10` [`Member`]s. `members` holds every function
/// (the program's and the start's), in any order; `entry` is the one the loader enters.
pub fn lay_out<'a, 'r>(
    members: &[Member<'r>],
    data: &[Data<'r>],
    entry: Symbol,
    profile: Option<Profile<'_>>,
    plan: Plan,
    // Bytes kept after the code, before the const region's page: the unwind tables
    // (eh_out.rs `eh_room` measures them; `eh_sections` places them there).
    tail: u64,
    alloc: Alloc<'a>,
) -> Result<Laid<'a, 'r>, ExportError> {
    with alloc = alloc {
        lay_out_with_tls(members, data, entry, profile, plan, tail, None, InitPlan::default())
    }
}

/// [`lay_out`] with optional Rust thread-local runtime ([`TlsPlan`]) and initializer table
/// ([`InitPlan`]) plans.
pub(crate) fn lay_out_with_tls<'a, 'r>(
    members: &[Member<'r>],
    data: &[Data<'r>],
    entry: Symbol,
    profile: Option<Profile<'_>>,
    plan: Plan,
    tail: u64,
    tls_plan: Option<TlsPlan>,
    init_plan: InitPlan<'_, 'r>,
) -> Result<Laid<'a, 'r>, ExportError> using alloc: Alloc<'a> {
    let mut times = ExportLinkTimes::default();
    let is_x86_64 = plan.page == crate::elf::PAGE_X86_64;
    lay_out_with_tls_par(members, data, entry, profile, plan, tail, tls_plan, init_plan, is_x86_64, &SequentialExportRunner, &mut times)
}

#[inline]
pub(crate) fn reloc_kind_tag(kind: RelocKind) -> u64 {
    match kind {
        RelocKind::Branch26 => 1,
        RelocKind::Page21 => 2,
        RelocKind::PageOff12 { scale } => 3 | (u64::from(scale) << 8),
        RelocKind::GotPage21 => 4,
        RelocKind::GotPageOff12 => 5,
        RelocKind::Abs64 => 6,
        RelocKind::Pc32 => 7,
        RelocKind::GotPc32 => 8,
    }
}

pub(crate) fn pow2_capacity(len: u64, min_slot_cap: u64) -> Option<u64> {
    len.checked_mul(2)?.max(min_slot_cap).max(CODE_ALIGN_BYTES).checked_next_power_of_two()
}

pub(crate) fn fill_traps(bytes: &mut [u8], is_x86_64: bool) {
    fill_trap_chunk(bytes, 0, is_x86_64);
}

fn fill_trap_chunk(bytes: &mut [u8], offset: usize, is_x86_64: bool) {
    if is_x86_64 {
        bytes.fill(0xCC);
    } else {
        let [a, b, c, d] = a64::brk(0).to_le_bytes();
        for (i, byte) in bytes.iter_mut().enumerate() {
            *byte = match offset.wrapping_add(i) & 3 {
                0 => a,
                1 => b,
                2 => c,
                _ => d,
            };
        }
    }
}

pub(crate) struct RelocationSites<'a> {
    pub target: &'a dyn Fn(Target) -> Option<u64>,
    pub got: &'a dyn Fn(Symbol) -> Option<u64>,
    pub stub: &'a dyn Fn(Symbol) -> Option<u64>,
    pub tls: &'a dyn Fn(Symbol) -> Option<u64>,
    pub veneers: &'a [PlacedVeneer],
    pub is_x86_64: bool,
}

pub(crate) fn emit_function(
    symbol: Symbol,
    r: RecordView<'_>,
    at_home: u64,
    own_relro: u64,
    slice: &mut [u8],
    sites: &RelocationSites<'_>,
) -> Result<(), ExportError> {
    let code = r.code();
    if slice.len() != code.len() || at_home.checked_add(usize_to_u64(code.len())).is_none() {
        return Err(ExportError::TooLarge { what: "relocation code range", len: usize_to_u64(code.len()) });
    }
    slice.copy_from_slice(code);
    let word_of = |sym: Symbol| {
        (sites.got)(sym).ok_or(ExportError::OutOfReach {
            from: symbol,
            target: Target { space: Space::Outside, symbol: sym },
        })
    };
    let target_base = |reloc: Reloc| -> Result<u64, ExportError> {
        let base = match reloc.target {
            OWN_CODE => at_home,
            OWN_RELRO => own_relro,
            index => {
                let t = r.target(to_idx(index));
                match t.space {
                    Space::Tls => return Err(ExportError::TlsAddress { from: symbol, at: reloc.at }),
                    Space::Outside | Space::WeakOutside => {
                        return Err(ExportError::AddressOfOutside { from: symbol, target: t, at: reloc.at });
                    }
                    Space::Func | Space::Static | Space::Vtable => {
                        match (sites.target)(t) {
                            Some(to) => to,
                            None => return Err(ExportError::OutOfReach { from: symbol, target: t }),
                        }
                    }
                }
            }
        };
        Ok(base)
    };
    let address = |reloc: Reloc| -> Result<u64, ExportError> {
        target_base(reloc)?.checked_add_signed(reloc.addend).ok_or(ExportError::Patch(
            ImageError::OutOfReach { symbol, at: u64::from(reloc.at), what: "relocation address" },
        ))
    };

    for k in 0..r.relocs() {
        let reloc = r.reloc(k);
        if reloc.kind == RelocKind::Abs64 || in_poll(&r, reloc.at) {
            continue;
        }
        let pc = at_home + u64::from(reloc.at);
        let x = u64::from(reloc.at);
        match reloc.kind {
            RelocKind::Branch26
            | RelocKind::Page21
            | RelocKind::PageOff12 { .. }
            | RelocKind::GotPage21
            | RelocKind::GotPageOff12
                if sites.is_x86_64 =>
            {
                return Err(ExportError::Place(PlaceError::Site(ImageError::NotInstruction {
                    symbol,
                    at: u64::from(reloc.at),
                    want: "x86-64 relocation (Pc32 or GotPc32; arm64 relocations are refused in an x86-64 export)",
                })));
            }
            RelocKind::Branch26 => {
                let inst = expect(slice, x, B_OR_BL, symbol, "b or bl")?;
                let to = match named(&r, reloc.target) {
                    None if reloc.target == OWN_RELRO => {
                        return Err(ExportError::CallOfData { from: symbol, at: reloc.at });
                    }
                    None => address(reloc)?,
                    Some(t) => match t.space {
                        Space::Func => address(reloc)?,
                        Space::Outside | Space::WeakOutside => match (sites.stub)(t.symbol)
                        {
                            Some(at) => at,
                            None => return Err(ExportError::OutOfReach { from: symbol, target: t }),
                        },
                        Space::Static | Space::Vtable | Space::Tls => {
                            return Err(ExportError::CallOfData { from: symbol, at: reloc.at });
                        }
                    },
                };
                let branch_to = if branch_in_reach(pc, to) {
                    to
                } else if let Some(veneer_at) = find_veneer(sites.veneers, pc, to) {
                    veneer_at
                } else {
                    to
                };
                write32(slice, x, branch(inst, pc, branch_to, symbol)?);
            }
            RelocKind::Page21 => {
                let inst = expect(slice, x, ADRP, symbol, "adrp")?;
                let to = address(reloc)?;
                write32(slice, x, adrp(inst, pc, to, symbol)?);
            }
            RelocKind::PageOff12 { scale } => {
                let inst = read32(slice, x);
                let to = address(reloc)?;
                write32(slice, x, page_offset(inst, scale, to, u64::from(reloc.at), symbol).map_err(ExportError::Place)?);
            }
            RelocKind::GotPage21 => {
                let inst = expect(slice, x, ADRP, symbol, "adrp")?;
                let t = r.target(to_idx(reloc.target));
                let triple = call_triple(&r, k);
                let to = match t.space {
                    Space::Outside | Space::WeakOutside => word_of(t.symbol)?,
                    Space::Tls => {
                        if triple {
                            return Err(ExportError::CallOfData { from: symbol, at: reloc.at });
                        }
                        let Some(word) = (sites.tls)(t.symbol) else {
                            return Err(ExportError::OutOfReach { from: symbol, target: t });
                        };
                        word
                    }
                    Space::Func if triple => {
                        let Some(to) = (sites.target)(t) else {
                            return Err(ExportError::OutOfReach { from: symbol, target: t });
                        };
                        if branch_in_reach(pc + 8, to) {
                            write32(slice, x, NOP);
                        } else {
                            write32(slice, x, adrp(inst, pc, to, symbol)?);
                        }
                        continue;
                    }
                    Space::Static | Space::Vtable if triple => {
                        return Err(ExportError::CallOfData { from: symbol, at: reloc.at });
                    }
                    Space::Func | Space::Static | Space::Vtable => {
                        match (sites.target)(t) {
                            Some(to) => to,
                            None => return Err(ExportError::OutOfReach { from: symbol, target: t }),
                        }
                    }
                };
                write32(slice, x, adrp(inst, pc, to, symbol)?);
            }
            RelocKind::GotPageOff12 => {
                let inst = expect(slice, x, LDR64, symbol, "ldr")?;
                let t = r.target(to_idx(reloc.target));
                let call = calls(code, reloc.at);
                match t.space {
                    Space::Outside | Space::WeakOutside => write32(slice, x, ldr_lo12(inst, word_of(t.symbol)?)),
                    Space::Tls => {
                        if call {
                            return Err(ExportError::CallOfData { from: symbol, at: reloc.at });
                        }
                        let Some(word) = (sites.tls)(t.symbol) else {
                            return Err(ExportError::OutOfReach { from: symbol, target: t });
                        };
                                                write32(slice, x, ldr_lo12(inst, word));
                    }
                    Space::Func | Space::Static | Space::Vtable => {
                        let Some(to) = (sites.target)(t) else {
                            return Err(ExportError::OutOfReach { from: symbol, target: t });
                        };
                        match call {
                            true if t.space == Space::Func => {
                                expect(slice, x + 4, BLR, symbol, "blr")?;
                                if let Ok(branch_word) = branch(a64::BL.1, pc + 4, to, symbol) {
                                    write32(slice, x, NOP);
                                    write32(slice, x + 4, branch_word);
                                } else {
                                    write32(slice, x, add_lo12(inst, to));
                                }
                            }
                            true => return Err(ExportError::CallOfData { from: symbol, at: reloc.at }),
                            false => write32(slice, x, add_lo12(inst, to)),
                        }
                    }
                }
            }
            RelocKind::Pc32 => {
                if !sites.is_x86_64 {
                    return Err(ExportError::Place(PlaceError::Site(ImageError::NotInstruction {
                        symbol,
                        at: u64::from(reloc.at),
                        want: "arm64 relocation (Pc32 and GotPc32 are x86-64's; an export is for arm64)",
                    })));
                }
                let disp = match named(&r, reloc.target) {
                    Some(t) if t.space.is_outside() => {
                        if !x64_is_pc32_branch(code, reloc.at) {
                            return Err(ExportError::AddressOfOutside { from: symbol, target: t, at: reloc.at });
                        }
                        let stub = match (sites.stub)(t.symbol)
                        {
                            Some(at) => at,
                            None => return Err(ExportError::OutOfReach { from: symbol, target: t }),
                        };
                        match x64_disp32(pc, stub, reloc.addend, symbol) {
                            Ok(disp) => disp,
                            Err(err) if reloc.addend == -4 => match find_veneer_x64(sites.veneers, pc, reloc.addend, stub) {
                                Some(veneer_at) => x64_disp32(pc, veneer_at, reloc.addend, symbol)?,
                                None => return Err(err),
                            },
                            Err(err) => return Err(err),
                        }
                    }
                    None | Some(_) => {
                        let is_branch = x64_is_pc32_branch(code, reloc.at);
                        if is_branch
                            && (reloc.target == OWN_RELRO
                                || named(&r, reloc.target)
                                    .map_or(false, |t| matches!(t.space, Space::Static | Space::Vtable | Space::Tls)))
                        {
                            return Err(ExportError::CallOfData { from: symbol, at: reloc.at });
                        }
                        let target_entry = target_base(reloc)?;
                        match x64_disp32(pc, target_entry, reloc.addend, symbol) {
                            Ok(disp) => disp,
                            Err(err) if is_branch && reloc.addend == -4 => {
                                match find_veneer_x64(sites.veneers, pc, reloc.addend, target_entry) {
                                    Some(veneer_at) => x64_disp32(pc, veneer_at, reloc.addend, symbol)?,
                                    None => return Err(err),
                                }
                            }
                            Err(err) => return Err(err),
                        }
                    }
                };
                write32(slice, x, disp);
            }
            RelocKind::GotPc32 => {
                if !sites.is_x86_64 {
                    return Err(ExportError::Place(PlaceError::Site(ImageError::NotInstruction {
                        symbol,
                        at: u64::from(reloc.at),
                        want: "arm64 relocation (Pc32 and GotPc32 are x86-64's; an export is for arm64)",
                    })));
                }
                let t = r.target(to_idx(reloc.target));
                let x_idx = usize::try_from(x).map_err(|cause| ExportError::Integer { cause, what: "x86-64 text offset", len: x })?;
                match t.space {
                    Space::Outside | Space::WeakOutside => {
                        let disp = x64_disp32(pc, word_of(t.symbol)?, reloc.addend, symbol)?;
                        write32(slice, x, disp);
                    }
                    Space::Tls => {
                        if x64_is_got_branch(code, reloc.at) {
                            return Err(ExportError::CallOfData { from: symbol, at: reloc.at });
                        }
                        let Some(word) = (sites.tls)(t.symbol) else {
                            return Err(ExportError::OutOfReach { from: symbol, target: t });
                        };
                                                let disp = x64_disp32(pc, word, reloc.addend, symbol)?;
                        write32(slice, x, disp);
                    }
                    Space::Func | Space::Static | Space::Vtable => {
                        let Some(to) = (sites.target)(t) else {
                            return Err(ExportError::OutOfReach { from: symbol, target: t });
                        };
                        if x_idx >= 2 && matches!(slice.get(x_idx - 2..x_idx), Some([0xFF, 0x15])) {
                            if t.space != Space::Func {
                                return Err(ExportError::CallOfData { from: symbol, at: reloc.at });
                            }
                            if let Some(patch) = slice.get_mut(x_idx - 2..x_idx) {
                                patch.copy_from_slice(&[0x90, 0xE8]);
                            }
                            let disp = x64_disp32(pc, to, reloc.addend, symbol)?;
                            write32(slice, x, disp);
                        } else if x_idx >= 2 && matches!(slice.get(x_idx - 2..x_idx), Some([0xFF, 0x25])) {
                            if t.space != Space::Func {
                                return Err(ExportError::CallOfData { from: symbol, at: reloc.at });
                            }
                            if let Some(patch) = slice.get_mut(x_idx - 2..x_idx) {
                                patch.copy_from_slice(&[0x90, 0xE9]);
                            }
                            let disp = x64_disp32(pc, to, reloc.addend, symbol)?;
                            write32(slice, x, disp);
                        } else if x_idx >= 3
                            && slice.get(x_idx - 3).map_or(false, |&rex| (rex & 0xFB) == 0x48)
                            && slice.get(x_idx - 2) == Some(&0x8B)
                            && slice.get(x_idx - 1).map_or(false, |&modrm| (modrm & 0xC7) == 0x05)
                        {
                            if let Some(op) = slice.get_mut(x_idx - 2) {
                                *op = 0x8D;
                            }
                            let disp = x64_disp32(pc, to, reloc.addend, symbol)?;
                            write32(slice, x, disp);
                        } else {
                            return Err(ExportError::Place(PlaceError::Site(ImageError::NotInstruction {
                                symbol,
                                at: u64::from(reloc.at),
                                want: "x86-64 GOTPCRELX call/jmp/mov [rip + disp32]",
                            })));
                        }
                    }
                }
            }
            RelocKind::Abs64 => continue,
        }
    }
    for p in 0..r.polls() {
        let px = u64::from(r.poll(p).at);
        // x86 records only prove that the first byte of a poll exists. The
        // instruction pair below is specific to AArch64.
        if sites.is_x86_64 || r.is_x86_64() || px + 8 > usize_to_u64(slice.len()) {
            return Err(ExportError::Patch(ImageError::NotInstruction {
                symbol, at: px, want: "complete AArch64 poll pair",
            }));
        }
        expect(slice, px, ADRP_X16_FORM, symbol, "adrp x16 (a poll's first instruction)")?;
        expect(slice, px + 4, LDR_XZR_X16_FORM, symbol, "ldr xzr, [x16] (a poll's second instruction)")?;
        write32(slice, px, NOP);
        write32(slice, px + 4, NOP);
    }
    Ok(())
} 

/// Function placements and relocation lookups for direct parallel text emission.
pub(crate) struct TextEmitPlan<'id> {
    pub(crate) icf: IcfStats,
    _brand: core::marker::PhantomData<fn(&'id ()) -> &'id ()>,
    unique_placed: CapVec<(u32, usize)>,
    home: CapVec<u64>,
    relro_at: CapVec<u64>,
    data_home: CapVec<u64>,
    tls_targets: CapVec<(Symbol, u32)>,
    tls_indices_at: u64,
    tls_desc: Option<(Symbol, u64)>,
    windows_tls_directory_rva: Option<u64>,
    got_at: u64,
    text_at: u64,
    fns_text_len: usize,
    total_text_len: usize,
    pub(crate) arm64_runtime: crate::pe::Arm64Runtime,
    is_x86_64: bool,
    incremental: IncrementalLayoutConfig,
    pub(crate) overflow_at: u64,
    pub(crate) overflow_len: u64,
    pub(crate) fn_got_at: u64,
    pub(crate) fn_got_count: usize,
    stub_at: CapVec<u64>,
    veneers: CapVec<PlacedVeneer>,
    indices: FastIndices,
}

impl<'id> TextEmitPlan<'id> {
    /// Frees every backing buffer held by this plan.
    #[blaze::consumes]
    pub(crate) fn free(self) using alloc: Alloc<'_> {
        self.unique_placed.free();
        self.home.free();
        self.relro_at.free();
        self.data_home.free();
        self.tls_targets.free();
        self.stub_at.free();
        self.veneers.free();
        self.arm64_runtime.free();
        self.indices.free();
    }

    /// Total byte length of `__text` (functions + PLT stubs).
    #[inline]
    pub(crate) fn total_text_len(&self) -> usize {
        self.total_text_len
    }

    pub(crate) fn unique_atom_count(&self) -> usize {
        self.unique_placed.len()
    }

    pub(crate) fn slot_capacity(&self, record: RecordView<'_>) -> u64 {
        self.incremental.slot_capacity(record)
    }

    pub(crate) fn tls_indices_at(&self) -> u64 {
        self.tls_indices_at
    }

    pub(crate) fn windows_tls_directory_rva(&self) -> Option<u64> {
        self.windows_tls_directory_rva
    }

    fn arm64_runtime_offset(&self) -> Result<usize, ExportError> {
        let len = self.arm64_runtime.code.len();
        self.total_text_len.checked_sub(len)
            .ok_or(ExportError::TooLarge { what: "ARM64 runtime code", len: usize_to_u64(len) })
    }

    /// Returns the `.text` RVA of the direct-branch / IAT-jump stub for import `index`, if one was
    /// allocated.
    pub(crate) fn import_stub_at(&self, index: usize) -> Option<u64> {
        self.stub_at.get(index).copied().filter(|&at| at != NO_STUB)
    }

    fn emit_slot(
        &self, members: &[Member<'_>], index: u32, start: usize, dst: &mut [u8],
    ) -> Result<(), ExportError> {
        self.emit_slot_with_got(members, index, start, None, dst)
    }

    fn emit_slot_with_got(
        &self,
        members: &[Member<'_>],
        index: u32,
        start: usize,
        got_overrides: Option<&[u64]>,
        dst: &mut [u8],
    ) -> Result<(), ExportError> {
        let i = to_idx(index);
        let m = members.get(i).ok_or(ExportError::TooLarge {
            what: "partition code member", len: u64::from(index),
        })?;
        let len = m.record.code().len();
        let capacity = self.slot_capacity(m.record);
        let capacity = usize::try_from(capacity)
            .map_err(|cause| ExportError::Integer { cause, what: "partition code slot", len: capacity })?;
        let end = start.checked_add(capacity).ok_or(ExportError::TooLarge {
            what: "partition code slot", len: u64::MAX,
        })?;
        let slot = dst.get_mut(start..end).ok_or(ExportError::TooLarge {
            what: "partition code slot", len: usize_to_u64(end),
        })?;
        let invalid_slot = ExportError::TooLarge { what: "code in partition slot", len: usize_to_u64(len) };
        let code = slot.get_mut(..len).ok_or(invalid_slot)?;
        let indices = self.indices.view();
        let sites = RelocationSites {
            target: &|t| indices.target_home(self.home.as_slice(), self.data_home.as_slice(), self.tls_desc, t),
            got: &|sym| {
                indices.import_of(sym).map(|i| {
                    got_overrides
                        .and_then(|ov| ov.get(i).copied())
                        .unwrap_or(self.got_at + 8 * usize_to_u64(i))
                })
            },
            stub: &|sym| indices.import_of(sym)
                .and_then(|i| self.stub_at.get(i).copied()).filter(|&at| at != NO_STUB),
            tls: &|sym| self.tls_targets.binary_search_by_key(&sym, |&(s, _)| s)
                .ok().map(|i| self.tls_indices_at + 8 * usize_to_u64(i)),
            veneers: self.veneers.as_slice(),
            is_x86_64: self.is_x86_64,
        };
        emit_function(m.symbol, m.record, *layout_row(&self.home, i, "function home")?, *layout_row(&self.relro_at, i, "RELRO home")?, code, &sites)?;
        fill_traps(slot.get_mut(len..).ok_or(invalid_slot)?, self.is_x86_64);
        Ok(())
    }

    pub(crate) fn emit_into_writer_par<R: ExportRunner, W: crate::par::BulkSliceWriter + ?Sized>(
        &self, members: &[Member<'_>], imports: &[Import<'_>], text_at: u64, writer: &W, runner: &R,
    ) -> Result<(), crate::par::EmitError<W::Error>> using alloc: Alloc<'_> {
        use crate::par::{EmitError, for_each_job};
        text_at.checked_add(usize_to_u64(self.total_text_len)).ok_or(ExportError::TooLarge {
            what: "positioned text range", len: text_at,
        })?;
        let functions = self.unique_placed.as_slice();
        let target = self.fns_text_len.div_ceil(TEXT_WRITER_PARTS).max(TEXT_SLAB_BYTES);
        let mut parts = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        let mut splits = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        splits.push(0usize);
        let mut first = 0;
        while first < functions.len() {
            let remaining = functions.get(first..).ok_or(ExportError::IncompleteWorker { what: "text functions" })?;
            let base = layout_row(remaining, 0, "text partition")?.1;
            let end = first + remaining.partition_point(|&(_, at)| at.saturating_sub(base) < target);
            let mut room = TEXT_SLAB_BYTES;
            for &(idx, _) in functions.get(first..end).ok_or(ExportError::IncompleteWorker { what: "text partition" })? {
                let member = members.get(to_idx(idx)).ok_or(ExportError::TooLarge {
                    what: "text worker member", len: u64::from(idx),
                })?;
                let cap = self.slot_capacity(member.record);
                let cap = usize::try_from(cap)
                    .map_err(|cause| ExportError::Integer { cause, what: "text worker buffer", len: cap })?;
                room = room.max(cap);
            }
            parts.push(first..end);
            let next = splits.last().copied().unwrap_or(0).checked_add(room)
                .ok_or(ExportError::TooLarge { what: "text scratch slabs", len: u64::MAX })?;
            splits.push(next);
            first = end;
        }

        let mut scratch = LinearGuard::new(
            alloc_zeroed(splits.last().copied().unwrap_or(0))?, move |v| v.drop_with(alloc),
        );
        let mut results = LinearGuard::new(
            CapVec::<Option<Result<(), EmitError<W::Error>>>>::with_capacity(parts.len()),
            move |v| v.drop_with(alloc),
        );
        for _ in parts.iter() {
            results.push(None);
        }
        let ranges = parts.as_slice();
        runner.try_map_splits_mut(scratch.as_mut_slice(), splits.as_slice(), results.as_mut_slice(), |part, slab| {
            let mut base = 0usize;
            let mut filled = 0usize;
            let missing = ExportError::IncompleteWorker { what: "positioned text partition" };
            let range = ranges.get(part).ok_or(missing)?;
            for &(index, at) in functions.get(range.clone()).ok_or(missing)? {
                let member = members.get(to_idx(index)).ok_or(missing)?;
                let cap = self.slot_capacity(member.record);
                let cap = usize::try_from(cap)
                    .map_err(|cause| ExportError::Integer { cause, what: "text worker buffer", len: cap })?;
                if filled != 0 && at.checked_sub(base).and_then(|n| n.checked_add(cap)).ok_or(missing)? > slab.len() {
                    writer.write_slice_at(text_at + usize_to_u64(base), slab.get(..filled).ok_or(missing)?)
                        .map_err(EmitError::Storage)?;
                    filled = 0;
                }
                if filled == 0 {
                    base = at;
                }
                let start = at - base;
                slab.get_mut(filled..start).ok_or(missing)?.fill(0);
                self.emit_slot(members, index, start, slab)?;
                filled = start + cap;
            }
            if filled != 0 {
                writer.write_slice_at(text_at + usize_to_u64(base), slab.get(..filled).ok_or(missing)?)
                    .map_err(EmitError::Storage)?;
            }
            Ok::<(), EmitError<W::Error>>(())
        }).map_err(|error| ExportError::Runner { what: "positioned text emission", error })?;
        let result = results.iter_mut().try_for_each(|result| {
            result.take().ok_or(ExportError::IncompleteWorker { what: "positioned text emission" })?
        });
        LinearGuard::dismiss(results).free();
        result?;

        for v in self.veneers.iter() {
            let words = [
                adrp(STUB_ADRP_X16, v.at, v.target_addr, v.symbol).map_err(ExportError::from)?,
                add_lo12(VENEER_ADD_X16, v.target_addr), BR_X16, NOP,
            ];
            let mut bytes = [0; 16];
            for (dst, word) in bytes.chunks_exact_mut(4).zip(words) {
                dst.copy_from_slice(&word.to_le_bytes());
            }
            writer.write_slice_at(text_at + (v.at - self.text_at), &bytes).map_err(EmitError::Storage)?;
        }
        for (k, (imp, &at)) in imports.iter().zip(self.stub_at.iter()).enumerate() {
            if at == NO_STUB {
                continue;
            }
            let mut bytes = [0; 16];
            emit_got_stub(&mut bytes, 0, at, self.got_at + 8 * usize_to_u64(k), imp.symbol, self.is_x86_64)?;
            if self.is_x86_64 {
                fill_traps(bytes.get_mut(6..).ok_or(ExportError::IncompleteWorker { what: "stub padding" })?, true);
            } else {
                write32(&mut bytes, 12, NOP);
            }
            writer.write_slice_at(text_at + (at - self.text_at), &bytes).map_err(EmitError::Storage)?;
        }
        let runtime = self.arm64_runtime.code.as_slice();
        if !runtime.is_empty() {
            writer.write_slice_at(text_at + usize_to_u64(self.arm64_runtime_offset()?), runtime)
                .map_err(EmitError::Storage)?;
        }
        let len = usize::try_from(self.overflow_len)
            .map_err(|cause| ExportError::Integer { cause, what: "overflow arena size", len: self.overflow_len })?;
        for_each_job(runner, len.div_ceil(TEXT_SLAB_BYTES), |job| {
            let start = job * TEXT_SLAB_BYTES;
            let mut slab = [0u8; TEXT_SLAB_BYTES];
            let bytes = slab.get_mut(..TEXT_SLAB_BYTES.min(len - start)).ok_or(ExportError::IncompleteWorker { what: "overflow slab" })?;
            fill_trap_chunk(bytes, start, self.is_x86_64);
            writer.write_slice_at(text_at + (self.overflow_at - self.text_at) + usize_to_u64(start), bytes)
                .map_err(EmitError::Storage)
        })
    }

    /// Directly copies every unique function's machine code, applies every ARM64/x86-64
    /// relocation and loop-poll NOP, and writes every direct-branch PLT stub directly into
    /// `dst[..self.total_text_len]` across disjoint function-aligned partitions via `runner`.
    pub(crate) fn emit_into_par<R: ExportRunner>(
        &self,
        members: &[Member<'_>],
        imports: &[Import<'_>],
        dst: &mut [u8],
        runner: &R,
    ) -> Result<(), ExportError> using alloc: Alloc<'_> {
        self.emit_into_par_with_got(members, imports, None, dst, runner)
    }

    /// Like [`Self::emit_into_par`], optionally overriding each import index `k`'s GOT/IAT slot
    /// RVA via `got_overrides[k]` (used by PE32+ to bind directly to `.idata`'s IAT slots).
    pub(crate) fn emit_into_par_with_got<R: ExportRunner>(
        &self,
        members: &[Member<'_>],
        imports: &[Import<'_>],
        got_overrides: Option<&[u64]>,
        dst: &mut [u8],
        runner: &R,
    ) -> Result<(), ExportError> using alloc: Alloc<'_> {
        let Some(text) = dst.get_mut(..self.total_text_len) else {
            return Err(ExportError::TooLarge {
                what: "direct-write __text output slice",
                len: usize_to_u64(self.total_text_len),
            });
        };
        let unique_slice = self.unique_placed.as_slice();
        let is_x86_64 = self.is_x86_64;
        let got_at = self.got_at;
        let fns_text_len = self.fns_text_len;

        // Partition `unique_placed` into balanced byte-range slices (~256 KiB each, up to 256
        // parts) so 4/8/16+ workers stay saturated even on medium 4-16 MiB binaries.
        let mut splits = CapVec::new();
        let mut part_fn_ranges = CapVec::new();
        splits.push(0);
        if !unique_slice.is_empty() {
            if fns_text_len < MIN_PAR_TEXT_BYTES || unique_slice.len() < 32 {
                part_fn_ranges.push((0, unique_slice.len()));
                splits.push(fns_text_len);
            } else {
                let target_bytes = (fns_text_len / MAX_TEXT_PARTS).max(TARGET_PART_BYTES);
                let mut fn_start = 0usize;
                let mut part_start_byte = 0usize;
                for (u_idx, &(_member_idx, rel_off)) in unique_slice.iter().enumerate() {
                    if u_idx > fn_start && rel_off.saturating_sub(part_start_byte) >= target_bytes {
                        part_fn_ranges.push((fn_start, u_idx));
                        splits.push(rel_off);
                        fn_start = u_idx;
                        part_start_byte = rel_off;
                    }
                }
                part_fn_ranges.push((fn_start, unique_slice.len()));
                splits.push(fns_text_len);
            }
        }

        let num_parts = part_fn_ranges.len();
        let mut part_results = CapVec::from_elem(None::<Result<(), ExportError>>, num_parts);
        let splits_slice = splits.as_slice();
        let ranges_slice = part_fn_ranges.as_slice();

        let result = if let Some(fns_text_mut) = text.get_mut(..fns_text_len) {
            runner.try_map_splits_mut(fns_text_mut, splits_slice, part_results.as_mut_slice(), |part_idx, slice| {
                let missing = ExportError::IncompleteWorker { what: "contiguous text partition" };
                let &base_rel = splits_slice.get(part_idx).ok_or(missing)?;
                let &(fn_start, fn_end) = ranges_slice.get(part_idx).ok_or(missing)?;
                let part_fns = unique_slice.get(fn_start..fn_end).ok_or(missing)?;
                for &(i, rel_off) in part_fns {
                    self.emit_slot_with_got(members, i, rel_off.checked_sub(base_rel).ok_or(missing)?, got_overrides, slice)?;
                }
                Ok(())
            }).map_err(|error| ExportError::Runner { what: "contiguous text emission", error })
        } else {
            Err(ExportError::TooLarge { what: "function text output slice", len: usize_to_u64(fns_text_len) })
        };
        let result = result.and_then(|()| {
            part_results.iter_mut().try_for_each(|result| {
                result.take().ok_or(ExportError::IncompleteWorker { what: "contiguous text emission" })?
            })
        });
        part_results.free();
        splits.free();
        part_fn_ranges.free();
        result?;

        // Write synthesized AArch64 `> 128 MiB` range-extension veneers (`adrp x16; add x16; br x16; nop`).
        for v in self.veneers.as_slice().iter() {
            let x = v.at - self.text_at;
            write32(text, x, adrp(STUB_ADRP_X16, v.at, v.target_addr, v.symbol)?);
            write32(text, x + 4, add_lo12(VENEER_ADD_X16, v.target_addr));
            write32(text, x + 8, BR_X16);
            write32(text, x + 12, NOP);
        }

        let runtime = self.arm64_runtime.code.as_slice();
        text.get_mut(self.arm64_runtime_offset()?..)
            .ok_or(ExportError::TooLarge { what: "ARM64 runtime code", len: usize_to_u64(runtime.len()) })?
            .copy_from_slice(runtime);
        // Write direct-branch PLT stubs in the tail of `text`.
        for (k, (imp, &at)) in imports.iter().zip(self.stub_at.as_slice().iter()).enumerate() {
            if at == NO_STUB {
                continue;
            }
            let word = got_overrides
                .and_then(|ov| ov.get(k).copied())
                .unwrap_or(got_at + 8 * usize_to_u64(k));
            let x = at - self.text_at;
            emit_got_stub(text, x, at, word, imp.symbol, is_x86_64)?;
            if is_x86_64 {
                let padding = usize::try_from(x).ok().and_then(|start| text.get_mut(start..))
                    .and_then(|stub| stub.get_mut(6..16))
                    .ok_or(ExportError::TooLarge { what: "x86-64 stub padding", len: x })?;
                fill_traps(padding, true);
            } else {
                write32(text, x + 12, NOP);
            }
        }
        if self.overflow_len != 0 {
            let offset = self.overflow_at - self.text_at;
            let start = usize::try_from(offset)
                .map_err(|cause| ExportError::Integer { cause, what: "overflow arena offset", len: offset })?;
            let end = offset + self.overflow_len;
            let end = usize::try_from(end)
                .map_err(|cause| ExportError::Integer { cause, what: "overflow arena end", len: end })?;
            let arena = text.get_mut(start..end)
                .ok_or(ExportError::TooLarge { what: "overflow arena", len: usize_to_u64(end) })?;
            if arena.len() >= MIN_PAR_TEXT_BYTES {
                runner.try_for_each_chunk_mut(arena, 16 << 10, |start, chunk| {
                    fill_trap_chunk(chunk, start, is_x86_64);
                }).map_err(|error| ExportError::Runner { what: "overflow arena trap fill", error })?;
            } else {
                fill_traps(arena, is_x86_64);
            }
        }
        Ok(())
    }
}

/// Canonical, input-order-invariant key for deduplicating veneers inside an AArch64 veneer island.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct VeneerKey {
    is_import: bool,
    symbol: Symbol,
    addend: i64,
}

#[derive(Clone, Copy)]
struct IslandVeneer {
    key: VeneerKey,
    target_idx: u32,
    at: u64,
}

/// Inserts chunked 16-byte AArch64 range-extension veneer islands (`<= 64 MiB` chunks, with a
/// leading island slot before chunk 0 and a trailing island slot after every chunk) whenever
/// `.text >= 128 MiB` and any `Branch26` target exceeds `±128 MiB`, converging function, island,
/// and PLT stub addresses to a deterministic fixed point (Rule 25).
fn plan_a64_veneers(
    members: &[Member<'_>],
    order: &[u32],
    rep: &[u32],
    unique_placed: &mut [(u32, usize)],
    home: &mut [u64],
    placed: &mut [Placed],
    stub_at: &mut [u64],
    imports: &[Import<'_>],
    indices_view: FastIndicesView<'_>,
    text_at: u64,
    incremental: IncrementalLayoutConfig,
    veneers_out: &mut CapVec<PlacedVeneer>,
) -> Result<u64, ExportError> using alloc: Alloc<'_> {
    let u_len = unique_placed.len();
    if u_len == 0 {
        return Ok(0);
    }

    // Map every member index to its canonical ICF representative's symbol so folded aliases share
    // one deduplicated veneer per island.
    let mut rep_sym = LinearGuard::new(CapVec::from_elem(Symbol([0; 32]), members.len()), move |v| v.drop_with(alloc));
    for (pos, &i) in order.iter().enumerate() {
        let r = to_idx(*layout_row(rep, pos, "representative")?);
        let canonical = to_idx(*layout_row(order, r, "veneer representative")?);
        *layout_row_mut(&mut rep_sym, to_idx(i), "veneer alias")? = layout_row(members, canonical, "veneer member")?.symbol;
    }

    // Partition `unique_placed` into chunks of at most `A64_VENEER_CHUNK_BYTES` (`64 MiB`),
    // closing a chunk immediately before any function that would overflow the budget (including
    // oversized `> 64 MiB` single functions so islands sit both immediately before and after them).
    let mut chunk_ranges = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut chunk_start = 0usize;
    let mut chunk_bytes = 0u64;
    for (u_idx, &(member, _)) in unique_placed.iter().enumerate() {
        let member_idx = to_idx(member);
        let record = layout_row(members, member_idx, "member")?.record;
        let aligned_len = image_end(0, incremental.placement_bytes(record), incremental.slot_alignment(record))?;
        if chunk_bytes > 0 && chunk_bytes.saturating_add(aligned_len) > A64_VENEER_CHUNK_BYTES {
            chunk_ranges.push((chunk_start, u_idx));
            chunk_start = u_idx;
            chunk_bytes = aligned_len;
        } else {
            chunk_bytes = chunk_bytes.saturating_add(aligned_len);
        }
    }
    chunk_ranges.push((chunk_start, u_len));

    let num_islands = chunk_ranges.len().saturating_add(1);
    let mut island_at = LinearGuard::new(CapVec::from_elem(0u64, num_islands), move |v| v.drop_with(alloc));
    let mut island_count = LinearGuard::new(CapVec::from_elem(0usize, num_islands), move |v| v.drop_with(alloc));
    let mut entries = LinearGuard::new(CapVec::<(usize, IslandVeneer)>::new(), move |v| v.drop_with(alloc));
    let mut final_cursor = 0u64;

    for pass in 0..MAX_VENEER_PASSES {
        island_count.fill(0);
        for &(isl, _) in entries.iter() {
            if let Some(slot) = island_count.get_mut(isl) {
                *slot = slot.saturating_add(1);
            }
        }

        let mut cursor = 0u64;
        let count = *layout_row(&island_count, 0, "veneer island count")?;
        let start = image_end(text_at, cursor, VENEER_LEN)?;
        *layout_row_mut(&mut island_at, 0, "veneer island")? = start;
        if count > 0 {
            cursor = image_end(start, usize_to_u64(count).saturating_mul(VENEER_LEN), 1)? - text_at;
        }

        for (c, &(u_start, u_end)) in chunk_ranges.iter().enumerate() {
            for item in unique_placed.get_mut(u_start..u_end).ok_or(ExportError::TooLarge { what: "veneer placement", len: usize_to_u64(u_end) })? {
                let member_idx = item.0;
                let record = layout_row(members, to_idx(member_idx), "member")?.record;
                let aligned = image_end(text_at, cursor, incremental.slot_alignment(record))? - text_at;
                let at = text_at + aligned;
                let aligned_usize = usize::try_from(aligned)
                    .map_err(|cause| ExportError::Integer { cause, what: "the code region", len: aligned })?;
                *item = (member_idx, aligned_usize);
                *layout_row_mut(home, to_idx(member_idx), "veneer home")? = at;
                cursor = aligned + incremental.placement_bytes(record);
            }
            let isl = c + 1;
            let count = *layout_row(&island_count, isl, "veneer island count")?;
            let start = image_end(text_at, cursor, VENEER_LEN)?;
            *layout_row_mut(&mut island_at, isl, "veneer island")? = start;
            if count > 0 {
                cursor = image_end(start, usize_to_u64(count).saturating_mul(VENEER_LEN), 1)? - text_at;
            }
        }

        for (pos, &i) in order.iter().enumerate() {
            let r = to_idx(*layout_row(rep, pos, "representative")?);
            let at = *layout_row(home, to_idx(*layout_row(order, r, "veneer order")?), "veneer home")?;
            *layout_row_mut(home, to_idx(i), "veneer home")? = at;
            layout_row_mut(placed, pos, "placed function")?.at = at;
        }

        for slot in stub_at.iter_mut() {
            if *slot == NO_STUB {
                continue;
            }
            let aligned = image_end(text_at, cursor, STUB_LEN)? - text_at;
            *slot = text_at + aligned;
            cursor = aligned + STUB_LEN;
        }

        let mut cur_isl = usize::MAX;
        let mut slot_in_isl = 0u64;
        for &mut (isl, ref mut ev) in entries.iter_mut() {
            if isl != cur_isl {
                cur_isl = isl;
                slot_in_isl = 0;
            }
            ev.at = *layout_row(&island_at, isl, "veneer island")? + slot_in_isl.saturating_mul(VENEER_LEN);
            slot_in_isl = slot_in_isl.saturating_add(1);
        }

        let old_len = entries.len();
        let mut added = false;
        for (c, &(u_start, u_end)) in chunk_ranges.iter().enumerate() {
            let own_trailing_isl = c + 1;
            for &(i, _) in unique_placed.get(u_start..u_end).ok_or(ExportError::TooLarge { what: "veneer members", len: usize_to_u64(u_end) })? {
                let m = layout_row(members, to_idx(i), "member")?;
                let r = m.record;
                let at_home = *layout_row(home, to_idx(i), "function home")?;
                for k in 0..r.relocs() {
                    let reloc = r.reloc(k);
                    if reloc.kind != RelocKind::Branch26 || reloc.in_relro || in_poll(&r, reloc.at) {
                        continue;
                    }
                    let pc = at_home + u64::from(reloc.at);
                    let Some((to, key, target_idx)) = (match named(&r, reloc.target) {
                        None if reloc.target == OWN_CODE => {
                            let to = at_home.checked_add_signed(reloc.addend).ok_or(ExportError::Patch(
                                ImageError::OutOfReach { symbol: m.symbol, at: pc, what: "branch target" },
                            ))?;
                            Some((
                                to,
                                VeneerKey { is_import: false, symbol: *layout_row(&rep_sym, to_idx(i), "representative symbol")?, addend: reloc.addend },
                                i,
                            ))
                        }
                        None => None,
                        Some(t) => match t.space {
                            Space::Func => {
                                let target_m = indices_view.member_of(t.symbol)
                                    .ok_or(ExportError::OutOfReach { from: m.symbol, target: t })?;
                                let to = layout_row(home, target_m, "function home")?.checked_add_signed(reloc.addend)
                                    .ok_or(ExportError::OutOfReach { from: m.symbol, target: t })?;
                                Some((
                                    to,
                                    VeneerKey { is_import: false, symbol: *layout_row(&rep_sym, target_m, "representative symbol")?, addend: reloc.addend },
                                    to_u32(target_m),
                                ))
                            }
                            Space::Outside | Space::WeakOutside => indices_view.import_of(t.symbol).and_then(|imp| {
                                let stub = *stub_at.get(imp)?;
                                let symbol = imports.get(imp)?.symbol;
                                (stub != NO_STUB).then(|| {
                                    (
                                        stub,
                                        VeneerKey { is_import: true, symbol, addend: 0 },
                                        to_u32(imp),
                                    )
                                })
                            }),
                            Space::Static | Space::Vtable | Space::Tls => None,
                        },
                    }) else {
                        continue;
                    };
                    if pc % 4 != 0 || to % 4 != 0 || branch_in_reach(pc, to) {
                        continue;
                    }
                    // Prefer the chunk's own trailing island when it is within ±128 MiB so
                    // chunk 0's entry function stays at `text_at` whenever possible; otherwise
                    // pick the nearest island whose whole range is within ±128 MiB of `pc`.
                    let island_fits = |isl: usize| -> Result<bool, ExportError> {
                        let base = *layout_row(&island_at, isl, "veneer island")?;
                        let count = *layout_row(&island_count, isl, "veneer count")?;
                        let end = image_end(base, usize_to_u64(count).saturating_mul(VENEER_LEN), 1)?;
                        Ok(branch_in_reach(pc, base) && branch_in_reach(pc, end))
                    };
                    let chosen_isl = if island_fits(own_trailing_isl)? {
                        Some(own_trailing_isl)
                    } else {
                        let mut best: Option<(u64, usize)> = None;
                        for (isl, &isl_at) in island_at.iter().enumerate() {
                            if island_fits(isl)? {
                                let dist = isl_at.abs_diff(pc);
                                if best.map_or(true, |(best_dist, _)| dist < best_dist) {
                                    best = Some((dist, isl));
                                }
                            }
                        }
                        best.map(|(_, isl)| isl)
                    };
                    let Some(isl) = chosen_isl else {
                        continue;
                    };
                    let already = entries.get(..old_len).ok_or(ExportError::TooLarge { what: "veneer entries", len: usize_to_u64(old_len) })?
                        .binary_search_by(|&(e_isl, ref ev)| (e_isl, ev.key).cmp(&(isl, key)))
                        .is_ok();
                    if !already {
                        entries.push((isl, IslandVeneer { key, target_idx, at: 0 }));
                        added = true;
                    }
                }
            }
        }

        final_cursor = cursor;
        if !added {
            break;
        }
        // Newly appended entries still have at=0 until the next placement pass.
        if pass + 1 == MAX_VENEER_PASSES {
            return Err(ExportError::TooLarge { what: "AArch64 veneer convergence", len: cursor });
        }
        entries.sort_unstable_by(|a, b| (a.0, a.1.key).cmp(&(b.0, b.1.key)));
        dedup_by(&mut entries, |later, kept| later.0 == kept.0 && later.1.key == kept.1.key);
    }

    veneers_out.clear();
    veneers_out.try_reserve(entries.len())
        .map_err(|cause| ExportError::Allocation { what: "veneer entries", cause })?;
    for &(_, ev) in entries.iter() {
        let target_addr = if ev.key.is_import {
            *layout_row(stub_at, to_idx(ev.target_idx), "veneer stub")?
        } else {
            layout_row(home, to_idx(ev.target_idx), "function home")?.checked_add_signed(ev.key.addend).ok_or(ExportError::Patch(
                ImageError::OutOfReach { symbol: ev.key.symbol, at: ev.at, what: "veneer target" },
            ))?
        };
        veneers_out.push(PlacedVeneer { at: ev.at, target_addr, symbol: ev.key.symbol });
    }
    veneers_out.sort_unstable_by(|a, b| (a.target_addr, a.at).cmp(&(b.target_addr, b.at)));
    Ok(final_cursor)
}

/// `mold`-style parallel layout planner: runs ExtTSP ordering, 256-way parallel radix ICF
/// folding, 2-pass parallel prefix-sum offset assignment, const/data/fixup layout, and returns
/// `(Laid, TextEmitPlan)` WITHOUT allocating or touching the `__text` byte buffer yet so Mach-O
/// and ELF writers can direct-write machine code + relocations straight into the final output
/// buffer in parallel (zero double-copy, 100% bit-for-bit deterministic — Rule 25).
pub(crate) fn lay_out_plan_par<'a, 'r, 'id, R: ExportRunner>(
    members: &[Member<'r>],
    data: &[Data<'r>],
    entry: Symbol,
    profile: Option<Profile<'_>>,
    plan: Plan,
    tail: u64,
    tls_plan: Option<TlsPlan>,
    init_plan: InitPlan<'_, 'r>,
    is_x86_64: bool,
    incremental: IncrementalLayoutConfig,
    _balloc: &BrandedAlloc<'id, Alloc<'a>>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<(Laid<'a, 'r>, TextEmitPlan<'id>), ExportError> using alloc: Alloc<'a> {
    let t_order = runner.now_ns();
    let n = members.len();
    // u32::MAX is reserved for an empty lookup slot.
    u32::try_from(n).map_err(|cause| ExportError::Integer {
        cause, what: "function count", len: usize_to_u64(n),
    })?;
    let page = plan.page;
    let mut stronger_alignment = false;
    let mut by_symbol = LinearGuard::new(CapVec::with_capacity(n), move |v| v.drop_with(alloc));
    for (i, member) in members.iter().enumerate() {
        if incremental.fixed_padding.is_some() {
            let record = member.record;
            if member.tier.is_some() && record.is_x86_64() != is_x86_64 {
                return Err(ExportError::UnsupportedPlatform);
            }
            if !is_x86_64 && record.code().len() % 4 != 0 {
                return Err(ExportError::TooLarge {
                    what: "unaligned AArch64 code slot", len: usize_to_u64(record.code().len()),
                });
            }
        }
        stronger_alignment |= incremental.slot_alignment(member.record) > CODE_ALIGN_BYTES;
        if member.record.position_slots() != 0 {
            return Err(ImageError::UnresolvedPosition { symbol: member.symbol, row: member.record.position_slot(0) }.into());
        }
        let idx = u32::try_from(i).map_err(|cause| ExportError::Integer { cause, what: "function count", len: usize_to_u64(i) })?;
        by_symbol.push(idx);
    }
    by_symbol.sort_unstable_by_key(|&i| members.get(to_idx(i)).map(|row| row.symbol));
    for (&a, &b) in by_symbol.iter().zip(by_symbol.iter().skip(1)) {
        let symbol = layout_row(members, to_idx(a), "members")?.symbol;
        if symbol == layout_row(members, to_idx(b), "members")?.symbol {
            return Err(ExportError::TwoRecords { symbol });
        }
    }
    let by_target = LinearGuard::new(check_data(data, tls_plan.map(|t| t.descriptor), page, init_plan.platform)?, move |v| v.drop_with(alloc));
    let Some(entry_member) = find_member(members, &by_symbol, entry) else {
        return Err(ExportError::NoEntry { symbol: entry });
    };
    let order = LinearGuard::new(
        order_members(members, &by_symbol, entry_member, profile, plan, incremental, is_x86_64, runner)?,
        move |v| v.drop_with(alloc),
    );
    times.order_ns = runner.now_ns().saturating_sub(t_order);

    let t_fold = runner.now_ns();
    let datum_sections = LinearGuard::new(
        plan_datum_sections(data, by_target.as_slice(), init_plan)?,
        move |v| { with alloc = alloc { v.free(); } },
    );
    let data_dedup_plan = if incremental.independent_slots() {
        None
    } else {
        Some(LinearGuard::new(
            icf::dedup_readonly_data(
                data,
                by_target.as_slice(),
                datum_sections.is_init.as_slice(),
                datum_sections.is_custom.as_slice(),
                init_plan.pinned_exports,
            )?,
            move |v| { with alloc = alloc { v.free(); } },
        ))
    };
    let data_dedup = data_dedup_plan.as_deref();
    let (rep, icf_stats) = if incremental.independent_slots() {
        let mut ids = CapVec::with_capacity(n);
        for i in 0..n {
            ids.push(to_u32(i));
        }
        (ids, IcfStats::default())
    } else {
        let icf_plan = icf::fold_records_fixed_point_par(
            members, order.as_slice(), by_symbol.as_slice(), data, by_target.as_slice(),
            data_dedup, init_plan.pinned_exports, is_x86_64, runner, crate::plant::NoPlant,
        )?;
        icf_plan.param_groups.free();
        (icf_plan.rep, icf_plan.stats)
    };
    let rep = LinearGuard::new(rep, move |v| v.drop_with(alloc));
    times.fold_ns = runner.now_ns().saturating_sub(t_fold);

    // Parallel prefix-sum layout: `offsets[pos] = sum(aligned_size[0..pos])` in O(N/P + P).
    let t_reloc = runner.now_ns();
    let order_slice = order.as_slice();
    let rep_slice = rep.as_slice();
    let mut aligned_sizes = LinearGuard::new(CapVec::from_elem(0u64, n), move |v| v.drop_with(alloc));
    runner.try_for_each_chunk_mut(aligned_sizes.as_mut_slice(), 256, |start, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            let pos = start + k;
            if rep_slice.get(pos).map_or(false, |&r| to_idx(r) == pos) {
                if let Some(m) = order_slice.get(pos).and_then(|&idx| members.get(to_idx(idx))) {
                    *slot = aligned(incremental.placement_bytes(m.record), CODE_ALIGN_BYTES).unwrap_or(u64::MAX);
                }
            }
        }
    }).map_err(|error| ExportError::Runner { what: "aligned function sizes", error })?;
    let mut aligned_offsets = LinearGuard::new(CapVec::from_elem(0u64, n), move |v| v.drop_with(alloc));
    let first_at = aligned(plan.text_at, CODE_ALIGN_BYTES)
        .filter(|&at| at <= IMAGE_LIMIT)
        .ok_or(ExportError::TooLarge { what: "text start", len: plan.text_at })?;
    let total_aligned = if stronger_alignment {
        // Only over-aligned records require an address-dependent prefix. This
        // path also skips folded aliases, which inherit their representative's alignment.
        let mut cursor = first_at;
        for (pos, &idx) in order_slice.iter().enumerate() {
            if to_idx(*layout_row(rep_slice, pos, "representative")?) != pos {
                continue;
            }
            let align = incremental.slot_alignment(layout_row(members, to_idx(idx), "member")?.record);
            cursor = aligned(cursor, align).unwrap_or(u64::MAX);
            *layout_row_mut(&mut aligned_offsets, pos, "aligned offset")? = cursor - first_at;
            cursor = cursor.saturating_add(*layout_row(&aligned_sizes, pos, "aligned size")?);
        }
        cursor - first_at
    } else {
        parallel_prefix_sum_u64(aligned_sizes.as_slice(), aligned_offsets.as_mut_slice(), runner)?
    };
    LinearGuard::dismiss(aligned_sizes).free();
    if total_aligned > IMAGE_LIMIT.saturating_sub(first_at) {
        return Err(ExportError::TooLarge { what: "the function slots", len: total_aligned });
    }
    let first_pad = first_at - plan.text_at;

    // Parallel `pos_home` for every unique position, then parallel `Placed` for every position.
    let mut pos_home = LinearGuard::new(CapVec::from_elem(0u64, n), move |v| v.drop_with(alloc));
    let aligned_offsets_slice = aligned_offsets.as_slice();
    runner.try_for_each_chunk_mut(pos_home.as_mut_slice(), 256, |start, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            let pos = start + k;
            if rep_slice.get(pos).map_or(false, |&r| to_idx(r) == pos) {
                if let Some(&off) = aligned_offsets_slice.get(pos) {
                    *slot = plan.text_at + first_pad + off;
                }
            }
        }
    }).map_err(|error| ExportError::Runner { what: "function addresses", error })?;
    LinearGuard::dismiss(aligned_offsets).free();
    let pos_home_slice = pos_home.as_slice();
    let mut placed = LinearGuard::new(
        CapVec::from_elem(Placed { symbol: Symbol([0; 32]), at: 0, len: 0, tier: None, folded: false }, n),
        move |v| v.drop_with(alloc),
    );
    runner.try_for_each_chunk_mut(placed.as_mut_slice(), 256, |start, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            let pos = start + k;
            let Some(m) = order_slice.get(pos).and_then(|&i| members.get(to_idx(i))) else {
                continue;
            };
            let Some(&r_u32) = rep_slice.get(pos) else {
                continue;
            };
            let r = to_idx(r_u32);
            let folded = r != pos;
            let at = pos_home_slice.get(r).copied().unwrap_or(0);
            let len = usize_to_u64(m.record.code().len());
            *slot = Placed { symbol: m.symbol, at, len, tier: m.tier, folded };
        }
    }).map_err(|error| ExportError::Runner { what: "function placement", error })?;

    let mut home = LinearGuard::new(CapVec::from_elem(0u64, n), move |v| v.drop_with(alloc));
    let mut unique_placed = LinearGuard::new(CapVec::with_capacity(n), move |v| v.drop_with(alloc));
    let mut text_cursor = if incremental.independent_slots() { first_pad + total_aligned } else { 0 };
    for (pos, (&i, &r_u32)) in order.iter().zip(rep.iter()).enumerate() {
        let r = to_idx(r_u32);
        let at = *layout_row(&pos_home, r, "representative address")?;
        *layout_row_mut(&mut home, to_idx(i), "member address")? = at;
        if r == pos {
            let aligned = at.checked_sub(plan.text_at)
                .ok_or(ExportError::IncompleteWorker { what: "function addresses" })?;
            let aligned_usize = usize::try_from(aligned)
                .map_err(|cause| ExportError::Integer { cause, what: "the code region", len: aligned })?;
            unique_placed.push((i, aligned_usize));
            if !incremental.independent_slots() {
                text_cursor = aligned + layout_row(&placed, pos, "placed function")?.len;
            }
        }
    }
    LinearGuard::dismiss(pos_home).free();
    let mut fns_text_len = usize::try_from(text_cursor)
        .map_err(|cause| ExportError::Integer { cause, what: "the code region", len: text_cursor })?;

    // Every target a placed record actually USES (loop polls are NOP-ed and never bound; dead
    // strong targets not referenced by any word or reloc are ignored so they cannot override a
    // used weak reference to the same symbol).
    let mut imports = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    for &(i, _) in unique_placed.as_slice() {
        let Some(m) = members.get(to_idx(i)) else {
            continue;
        };
        let r = m.record;
        let word_targets = (0..r.words()).map(|w| r.word(w).target);
        let reloc_targets = (0..r.relocs())
            .filter(|&k| {
                let reloc = r.reloc(k);
                reloc.in_relro || !in_poll(&r, reloc.at)
            })
            .map(|k| r.reloc(k).target);
        for target_idx in word_targets.chain(reloc_targets) {
            let Some(t) = named(&r, target_idx) else {
                continue;
            };
            match t.space {
                Space::Tls => {
                    if tls_plan.is_none() {
                        return Err(ExportError::NoTlsRuntime { target: t });
                    }
                    if find_data(data, &by_target, t).is_none() {
                        return Err(ExportError::OutOfReach { from: m.symbol, target: t });
                    }
                }
                Space::Outside | Space::WeakOutside => {
                    let Some(name) = r.name(t.symbol) else {
                        return Err(ExportError::OutsideNameMissing { from: m.symbol, target: t });
                    };
                    imports.push(Import { symbol: t.symbol, name, weak: t.space == Space::WeakOutside });
                }
                Space::Func | Space::Static | Space::Vtable => {}
            }
        }
    }
    for &d in by_target.iter() {
        if data_representative(data_dedup, d)? != d {
            continue;
        }
        let Some(datum) = data.get(to_idx(d)) else {
            continue;
        };
        // Data::outside need not be sorted. Preserve first-name wins for duplicate keys.
        let mut names = LinearGuard::new(CapVec::<(usize, (Symbol, &str))>::new(), move |v| v.drop_with(alloc));
        if !datum.words.is_empty() && datum.outside.iter().zip(datum.outside.iter().skip(1)).any(|(a, b)| a.0 > b.0) {
            names.try_extend_from_iter(datum.outside.iter().copied().enumerate())
                .map_err(|cause| ExportError::Allocation { what: "outside names", cause })?;
            names.sort_unstable_by_key(|&(i, (sym, _))| (sym, i));
        }
        for w in datum.words {
            if let Some(t) = w.target.filter(|t| t.space.is_outside()) {
                let row = if names.is_empty() {
                    datum.outside.get(datum.outside.partition_point(|&(sym, _)| sym < t.symbol))
                } else {
                    names.get(names.partition_point(|&(_, (sym, _))| sym < t.symbol)).map(|row| &row.1)
                };
                if let Some(&(_, name)) = row.filter(|row| row.0 == t.symbol) {
                    imports.push(Import { symbol: t.symbol, name, weak: t.space == Space::WeakOutside });
                }
            }
        }
    }
    if init_plan.platform == Platform::WindowsArm64 {
        crate::pe::Arm64Runtime::add_dependencies(&mut imports);
    }
    dedup_imports(&mut imports);
    u32::try_from(imports.len()).map_err(|cause| ExportError::Integer {
        cause, what: "import count", len: usize_to_u64(imports.len()),
    })?;
    let indices = LinearGuard::new(FastIndices::build(members, data, &imports)?, move |v| {
        with alloc = alloc { v.free(); }
    });

    // Direct-branch PLT stubs: one 16-byte stub per C import reached by a direct branch
    // (`Branch26` on arm64, `Pc32` call/jmp on x86-64), placed right after the functions in
    // import order.
    let mut stub_at = LinearGuard::new(CapVec::from_elem(NO_STUB, imports.len()), move |v| v.drop_with(alloc));
    {
        let indices_view = indices.view();
        for &(i, _) in unique_placed.as_slice() {
            let Some(m) = members.get(to_idx(i)) else {
                continue;
            };
            let r = m.record;
            for k in 0..r.relocs() {
                let reloc = r.reloc(k);
                if reloc.in_relro || in_poll(&r, reloc.at) {
                    continue;
                }
                let needs_stub = match reloc.kind {
                    RelocKind::Branch26 => !is_x86_64,
                    RelocKind::Pc32 => is_x86_64 && x64_is_pc32_branch(r.code(), reloc.at),
                    RelocKind::Page21 | RelocKind::PageOff12 { .. } | RelocKind::GotPage21
                    | RelocKind::GotPageOff12 | RelocKind::GotPc32 | RelocKind::Abs64 => false,
                };
                if !needs_stub {
                    continue;
                }
                if let Some(slot) = named(&r, reloc.target)
                    .filter(|t| t.space.is_outside())
                    .and_then(|t| indices_view.import_of(t.symbol))
                    .and_then(|index| stub_at.get_mut(index))
                {
                    *slot = 0;
                }
            }
        }
        if init_plan.platform.is_windows() {
            // PE32+ binds imports exclusively through `.idata` IAT slots; function pointers to
            // imported DLL symbols stored in `.rdata` / `.data` point to `.text` IAT-jump thunks
            // relocated with `IMAGE_REL_BASED_DIR64`.
            for &(i, _) in unique_placed.as_slice() {
                let Some(m) = members.get(to_idx(i)) else {
                    continue;
                };
                let r = m.record;
                for w in 0..r.words() {
                    if let Some(slot) = named(&r, r.word(w).target)
                        .filter(|t| t.space.is_outside())
                        .and_then(|t| indices_view.import_of(t.symbol))
                        .and_then(|index| stub_at.get_mut(index))
                    {
                        *slot = 0;
                    }
                }
                for k in 0..r.relocs() {
                    let reloc = r.reloc(k);
                    if reloc.kind == RelocKind::Abs64 {
                        if let Some(slot) = named(&r, reloc.target)
                            .filter(|t| t.space.is_outside())
                            .and_then(|t| indices_view.import_of(t.symbol))
                            .and_then(|index| stub_at.get_mut(index))
                        {
                            *slot = 0;
                        }
                    }
                }
            }
            for datum in data {
                for word in datum.words {
                    if let Some(slot) = word.target
                        .filter(|t| t.space.is_outside())
                        .and_then(|t| indices_view.import_of(t.symbol))
                        .and_then(|index| stub_at.get_mut(index))
                    {
                        *slot = 0;
                    }
                }
            }
        }
    }
    for slot in stub_at.as_mut_slice() {
        if *slot == NO_STUB {
            continue;
        }
        let aligned = image_end(plan.text_at, text_cursor, STUB_LEN)? - plan.text_at;
        *slot = plan.text_at + aligned;
        text_cursor = aligned + STUB_LEN;
    }
    let mut veneers = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    if !is_x86_64 && text_cursor >= A64_BRANCH26_REACH {
        text_cursor = plan_a64_veneers(
            members,
            &order,
            &rep,
            unique_placed.as_mut_slice(),
            home.as_mut_slice(),
            placed.as_mut_slice(),
            stub_at.as_mut_slice(),
            imports.as_slice(),
            indices.view(),
            plan.text_at,
            incremental,
            &mut veneers,
        )?;
        if let Some(&(i, rel_off)) = unique_placed.last() {
            let len = incremental.slot_capacity(layout_row(members, to_idx(i), "member")?.record);
            let end = usize_to_u64(rel_off).saturating_add(len);
            fns_text_len = usize::try_from(end)
                .map_err(|cause| ExportError::Integer { cause, what: "the code region", len: end })?;
        }
    }
    let (overflow_at, overflow_len) = if incremental.enabled {
        let at = image_end(plan.text_at, text_cursor, 16)?;
        let requested = if incremental.overflow_pool_bytes == 0 {
            (usize_to_u64(fns_text_len) / 4).max(65_536)
        } else {
            incremental.overflow_pool_bytes
        };
        if requested > IMAGE_LIMIT {
            return Err(ExportError::TooLarge { what: "the overflow arena", len: requested });
        }
        let len = image_end(0, requested, 16)?;
        text_cursor = image_end(at, len, 1)? - plan.text_at;
        (at, len)
    } else {
        (0, 0)
    };
    let veneer_count = u32::try_from(veneers.len())
        .map_err(|cause| ExportError::Integer { cause, what: "AArch64 range-extension veneers", len: usize_to_u64(veneers.len()) })?;
    let arm64_runtime = LinearGuard::new(
        crate::pe::Arm64Runtime::plan(init_plan.platform, &imports, plan.text_at + text_cursor),
        move |runtime| { with alloc = alloc { runtime.free(); } },
    );
    text_cursor += usize_to_u64(arm64_runtime.code.len());
    let total_text_len = usize::try_from(text_cursor)
        .map_err(|cause| ExportError::Integer { cause, what: "the code region", len: text_cursor })?;
    let text_end = plan.text_at + text_cursor;
    if text_end > IMAGE_LIMIT {
        return Err(ExportError::TooLarge { what: "the code region", len: text_end });
    }
    let fn_got_count = if incremental.enabled { n } else { 0 };

    let mut regions = LinearGuard::new(
        lay_out_const_and_data(
            members, &order, &rep, data, &by_target, &datum_sections, data_dedup, imports.len(),
            fn_got_count, tls_plan, init_plan, text_end, plan, tail,
        )?,
        move |v| { with alloc = alloc { v.free(); } },
    );
    LinearGuard::dismiss(datum_sections).free();
    times.reloc_ns = runner.now_ns().saturating_sub(t_reloc);

    // Every word the loader fixes: the GOT's, `Abs64` relro relocs, `words()`, and data's.
    let t_fixups = runner.now_ns();
    let mut fixups = LinearGuard::new(CapVec::try_with_capacity(
        imports.len().checked_add(fn_got_count).ok_or(ExportError::TooLarge { what: "fixup count", len: u64::MAX })?,
    ).map_err(|cause| ExportError::Allocation { what: "fixups", cause })?, move |v| v.drop_with(alloc));
    for k in 0..imports.len() {
        let k_u64 = u64::try_from(k).map_err(|cause| ExportError::Integer { cause, what: "GOT import index", len: u64::MAX })?;
        let k_u32 = u32::try_from(k).map_err(|cause| ExportError::Integer { cause, what: "GOT import index", len: k_u64 })?;
        let to = match arm64_runtime.address(k) {
            Some(target) => FixTo::Rebase { target },
            None => FixTo::Bind { import: k_u32 },
        };
        fixups.push(Fixup { at: regions.got_at + 8 * k_u64, to });
    }
    let fn_got_at = if fn_got_count > 0 {
        let start = regions.got_at + 8 * usize_to_u64(imports.len());
        for (k, &member) in by_symbol.iter().enumerate() {
            let at = start + 8 * usize_to_u64(k);
            let target = *layout_row(&home, to_idx(member), "function home")?;
            fixups.push(Fixup { at, to: FixTo::Rebase { target } });
        }
        start
    } else {
        0
    };
    {
        let indices_view = indices.view();
        let home_slice = home.as_slice();
        for &(i, _) in unique_placed.as_slice() {
            let m_idx = to_idx(i);
            let Some(m) = members.get(m_idx) else {
                continue;
            };
            let (r, symbol) = (m.record, m.symbol);
            let at_home = home_slice.get(m_idx).copied().unwrap_or(0);
            let own_relro = regions.relro_at.get(m_idx).copied().unwrap_or(0);
            for k in 0..r.relocs() {
                let reloc = r.reloc(k);
                if reloc.kind != RelocKind::Abs64 {
                    continue;
                }
                let at = own_relro + u64::from(reloc.at);
                match named(&r, reloc.target) {
                    Some(t) if t.space == Space::Tls => {
                        let Some(index) = regions.tls_index_of(t.symbol) else {
                            return Err(ExportError::OutOfReach { from: symbol, target: t });
                        };
                        let value = u64::from(index).checked_add_signed(reloc.addend)
                            .ok_or(ExportError::WordOutside { from: symbol, at })?;
                        regions.write_const_word(symbol, at, value)?;
                    }
                    Some(t) if t.space.is_outside() => {
                        if reloc.addend != 0 {
                            return Err(ExportError::OutsideAddend { from: symbol, target: t });
                        }
                        let import = match indices_view.import_of(t.symbol) {
                            Some(idx) => u32::try_from(idx).map_err(|cause| ExportError::Integer { cause, what: "bind import index", len: usize_to_u64(idx) })?,
                            None => return Err(ExportError::OutOfReach { from: symbol, target: t }),
                        };
                        fixups.push(Fixup { at, to: FixTo::Bind { import } });
                    }
                    None | Some(_) => {
                        let base = match reloc.target {
                            OWN_CODE => at_home,
                            OWN_RELRO => own_relro,
                            index => {
                                let t = r.target(to_idx(index));
                                match indices_view.target_home(home_slice, &regions.data_home, regions.tls_desc, t) {
                                    Some(to) => to,
                                    None => return Err(ExportError::OutOfReach { from: symbol, target: t }),
                                }
                            }
                        };
                        let target = i128::from(base) + i128::from(reloc.addend);
                        let to = rebase_target_i128(symbol, at, target, regions.end)?;
                        fixups.push(Fixup { at, to });
                    }
                }
            }
        }
    }
    let windows_tls_directory_rva = regions.windows_tls.map(|tls| tls.directory);
    let (mut laid, relro_at, data_home, tls_targets, tls_indices_at, tls_desc, got_at) = LinearGuard::dismiss(regions).finish_with_indices(
        members,
        &indices,
        &order,
        &rep,
        home.as_slice(),
        data,
        &by_target,
        data_dedup,
        entry_member,
        plan,
        tail,
        CapVec::new(),
        text_cursor,
        LinearGuard::dismiss(imports),
        LinearGuard::dismiss(fixups),
        LinearGuard::dismiss(placed),
    )?;
    laid.veneers = veneer_count;
    laid.overflow_at = overflow_at;
    laid.overflow_len = overflow_len;
    laid.fn_got_at = fn_got_at;
    laid.fn_got_count = fn_got_count;
    times.fixups_ns = runner.now_ns().saturating_sub(t_fixups);
    let text_plan = TextEmitPlan {
        icf: icf_stats,
        _brand: core::marker::PhantomData,
        unique_placed: LinearGuard::dismiss(unique_placed),
        home: LinearGuard::dismiss(home),
        relro_at,
        data_home,
        tls_targets,
        tls_indices_at,
        tls_desc,
        windows_tls_directory_rva,
        got_at,
        text_at: plan.text_at,
        fns_text_len,
        total_text_len,
        arm64_runtime: LinearGuard::dismiss(arm64_runtime),
        is_x86_64,
        incremental,
        overflow_at,
        overflow_len,
        fn_got_at,
        fn_got_count,
        stub_at: LinearGuard::dismiss(stub_at),
        veneers: LinearGuard::dismiss(veneers),
        indices: LinearGuard::dismiss(indices),
    };
    Ok((laid, text_plan))
}

/// Parallel [`lay_out_with_tls`]: unified `bzcode10` (`RecordView`) layout engine supporting
/// AArch64 and System V AMD64, materializing `Laid::text` via [`lay_out_plan_par`] +
/// [`TextEmitPlan::emit_into_par`] (100% bit-for-bit identical regardless of worker count, Rule 25).
pub(crate) fn lay_out_with_tls_par<'a, 'r, R: ExportRunner>(
    members: &[Member<'r>],
    data: &[Data<'r>],
    entry: Symbol,
    profile: Option<Profile<'_>>,
    plan: Plan,
    tail: u64,
    tls_plan: Option<TlsPlan>,
    init_plan: InitPlan<'_, 'r>,
    is_x86_64: bool,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<Laid<'a, 'r>, ExportError> using alloc: Alloc<'a> {
    BrandedAlloc::scope(alloc, |balloc| {
        let (laid, text_plan) = lay_out_plan_par(
            members, data, entry, profile, plan, tail, tls_plan, init_plan, is_x86_64, IncrementalLayoutConfig::COMPACT, balloc, runner, times,
        )?;
        let laid = LinearGuard::new(laid, move |v| { with alloc = alloc { v.free(); } });
        let text_plan = LinearGuard::new(text_plan, move |v| { with alloc = alloc { v.free(); } });
        let t_emit = runner.now_ns();
        let mut text = LinearGuard::new(alloc_zeroed(text_plan.total_text_len())?, move |v| v.drop_with(alloc));
        text_plan.emit_into_par(members, laid.imports.as_slice(), text.as_mut_slice(), runner)?;
        let mut laid = LinearGuard::dismiss(laid);
        laid.text.free();
        laid.text = LinearGuard::dismiss(text);
        times.reloc_ns = times.reloc_ns.saturating_add(runner.now_ns().saturating_sub(t_emit));
        Ok(laid)
    })
}

const DELTA_NON_TEXT_DOMAIN: &str = "blaze-export delta non-text 1";
const DELTA_CODE_DOMAIN: &str = "blaze-export delta fn code 1";
const DELTA_RAW_RECORD_DOMAIN: &str = "blaze-export delta raw record 1";
const DELTA_UNWIND_DOMAIN: &str = "blaze-export delta fn unwind 1";
const DELTA_ABI_DOMAIN: &str = "blaze-export fn abi hash 1";
const SLOT_TABLE_CHECKSUM_DOMAIN: &str = "blaze-export slot table blzslt01";

/// Canonical magic header for serialized [`SlotTable`] binaries (`BLZSLT01`).
pub const SLOT_TABLE_MAGIC: &[u8; 8] = b"BLZSLT01";
const SLOT_TABLE_VERSION: u32 = 5;
const SLOT_TABLE_FLAG_HAS_META: u32 = 1;
const SLOT_TABLE_FLAG_INCREMENTAL_PADDED: u32 = 2;
const SLOT_TABLE_HEADER_LEN: usize = 364;
const SLOT_TABLE_CHECKSUM_LEN: usize = 32;
const SLOT_ENTRY_WIRE_LEN: usize = 162;
const SLOT_META_WIRE_LEN: usize = 110;
const GOT_SLOT_WIRE_LEN: usize = 33;
const DATA_HOME_WIRE_LEN: usize = 41;
const TLS_SYM_WIRE_LEN: usize = 32;
const FREE_HOLE_WIRE_LEN: usize = 16;
const STUB_HOME_WIRE_LEN: usize = 40;

/// Computes a deterministic 32-byte ABI signature digest for one function record.
///
/// Covers the canonical monomorphized `symbol`, ISA (`x86_64` vs `aarch64`), code alignment,
/// unwind ABI contract, relro alignment/presence, and any optional caller-supplied signature
/// bytes (such as typed parameter/return ABI layout hashes from the frontend).
pub fn compute_record_abi_hash(
    symbol: Symbol,
    record: RecordView<'_>,
    extra_sig: Option<&[u8]>,
) -> [u8; 32] {
    let mut h = Hasher::new(DELTA_ABI_DOMAIN);
    h.update(&symbol.0);
    h.update(&[
        u8::from(record.is_x86_64()),
        record.code_align(),
        record.relro_align(),
        u8::from(!record.relro().is_empty()),
        u8::from(record.unwind_frame().is_some()),
    ]);
    h.update(&record.frame().to_le_bytes());
    if let Some(frame) = record.unwind_frame() {
        h.update(&[frame.x_pairs, frame.d_pairs]);
    }
    if let Some(sig) = extra_sig {
        h.update(&usize_to_u64(sig.len()).to_le_bytes());
        h.update(sig);
    }
    h.finish().0
}

fn default_symbol_abi_hash(symbol: Symbol, is_x86_64: bool) -> [u8; 32] {
    let mut h = Hasher::new(DELTA_ABI_DOMAIN);
    h.update(&symbol.0);
    h.update(&[u8::from(is_x86_64), 0, 0, 0, 0]);
    h.finish().0
}

/// Why encoding or decoding a canonical `BLZSLT01` [`SlotTable`] failed (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SlotTableCodecError {
    /// Reserving the output buffer failed before encoding began.
    Alloc(blaze_own::AllocFailure),
    Integer { what: &'static str, cause: core::num::TryFromIntError },
    /// Input buffer is shorter than the fixed header + checksum, or shorter than its declared tables.
    Truncated { need: usize, have: usize },
    /// Input buffer contains unconsumed trailing bytes after the checksummed payload.
    TrailingBytes { extra: usize },
    /// First 8 bytes do not match [`SLOT_TABLE_MAGIC`] (`BLZSLT01`).
    BadMagic,
    /// Trailing BLAKE3 checksum does not match the payload bytes.
    ChecksumMismatch,
    /// Format version is not supported by this decoder.
    UnsupportedVersion { version: u32 },
    /// Header flags or per-entry flag/reserved bytes contain unknown bits.
    InvalidFlags { what: &'static str, value: u32 },
    /// A `PlacedData` target space tag is not `Space::Static` or `Space::Vtable`.
    InvalidSpaceTag { tag: u8 },
    /// A table expected to be strictly sorted ascending had an out-of-order or duplicate key.
    UnsortedOrDuplicate { table: &'static str },
    /// Arena, hole or slot geometry is inconsistent with the image.
    InvalidRange { what: &'static str },
    /// A table count or encoded byte length overflowed `u32` / `usize`.
    TooLarge { what: &'static str },
}

impl core::fmt::Display for SlotTableCodecError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            SlotTableCodecError::Truncated { need, have } => {
                write!(f, "BLZSLT01 slot table truncated: need {need} bytes, have {have}")
            }
            SlotTableCodecError::TrailingBytes { extra } => {
                write!(f, "BLZSLT01 slot table has {extra} unexpected trailing bytes")
            }
            SlotTableCodecError::BadMagic => write!(f, "BLZSLT01 slot table has invalid magic header"),
            SlotTableCodecError::ChecksumMismatch => write!(f, "BLZSLT01 slot table checksum mismatch"),
            SlotTableCodecError::UnsupportedVersion { version } => {
                write!(f, "BLZSLT01 slot table version {version} is not supported")
            }
            SlotTableCodecError::InvalidFlags { what, value } => {
                write!(f, "BLZSLT01 slot table has invalid {what} flags ({value:#x})")
            }
            SlotTableCodecError::InvalidSpaceTag { tag } => {
                write!(f, "BLZSLT01 slot table has invalid data space tag {tag}")
            }
            SlotTableCodecError::UnsortedOrDuplicate { table } => {
                write!(f, "BLZSLT01 slot table {table} entries are unsorted or duplicated")
            }
            SlotTableCodecError::InvalidRange { what } => {
                write!(f, "BLZSLT01 slot table has an invalid {what} range")
            }
            SlotTableCodecError::Integer { what, cause } => write!(f, "BLZSLT01 slot table {what}: {cause}"),
            SlotTableCodecError::Alloc(cause) => write!(f, "BLZSLT01 slot table output: {cause}"),
            SlotTableCodecError::TooLarge { what } => {
                write!(f, "BLZSLT01 slot table {what} exceeds representable size")
            }
        }
    }
}

impl core::error::Error for SlotTableCodecError {}

pub use crate::commands::CommandsError;

/// Explicit, typed reason why an in-place Mach-O delta patch-link cannot safely apply and the
/// caller must run a full link (Rule 3: zero silent fallbacks).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PatchSkipReason {
    Segment(CommandsError),
    Integer { what: &'static str, cause: core::num::TryFromIntError },
    Relocation(DeltaSlotRelocError),
    /// No previous Mach-O image bytes were provided (empty buffer).
    MissingExistingImage,
    /// The existing Mach-O header, segment commands, or load commands do not match.
    HeaderOrLoadCommandMismatch,
    /// `__TEXT,__text` file offset or byte length changed.
    TextOffsetMismatch,
    /// The set of placed functions changed (added or removed function).
    FunctionSetChanged,
    /// A changed function's code (`need` bytes) outgrew its aligned slot (`have` bytes).
    FunctionGrewPastSlot { symbol: Symbol, need: u64, have: u64 },
    /// A patched function's address, fold sharing, instruction alignment, relro, or relocation
    /// targets changed.
    RelocLayoutChanged,
    /// `__DATA_CONST`, `__DATA`, fixups, unwind tables, imports, or symbol table digest changed.
    DataOrSymtabChanged,
    /// The existing Mach-O image lacks a valid SHA-256 `LC_CODE_SIGNATURE` `CodeDirectory`.
    SignatureMissing,
}

impl core::fmt::Display for PatchSkipReason {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            PatchSkipReason::Segment(cause) => write!(f, "invalid Mach-O segment: {cause:?}"),
            PatchSkipReason::Integer { what, cause } => write!(f, "Mach-O {what}: {cause}"),
            PatchSkipReason::Relocation(cause) => write!(f, "slot relocation failed: {cause:?}"),
            PatchSkipReason::MissingExistingImage => write!(f, "no existing Mach-O image bytes to patch"),
            PatchSkipReason::HeaderOrLoadCommandMismatch => write!(f, "existing Mach-O header or load commands do not match"),
            PatchSkipReason::TextOffsetMismatch => write!(f, "__TEXT,__text file offset or size changed"),
            PatchSkipReason::FunctionSetChanged => write!(f, "placed function set changed"),
            PatchSkipReason::FunctionGrewPastSlot { symbol, need, have } => {
                write!(f, "function {symbol} grew to {need} bytes, exceeding aligned slot capacity {have}")
            }
            PatchSkipReason::RelocLayoutChanged => write!(f, "patched function relocation, alignment, or slot layout changed"),
            PatchSkipReason::DataOrSymtabChanged => write!(f, "non-text section, fixup, unwind, or symtab digest changed"),
            PatchSkipReason::SignatureMissing => write!(f, "existing Mach-O lacks a valid SHA-256 LC_CODE_SIGNATURE CodeDirectory"),
        }
    }
}

impl core::error::Error for PatchSkipReason {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::Integer { cause, .. } = self {
            Some(cause)
        } else if let Self::Relocation(DeltaSlotRelocError::Encoding(error)) = self {
            Some(error)
        } else {
            None
        }
    }
}

/// Outcome of attempting an in-place Mach-O delta patch-link (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PatchOutcome {
    /// In-place patch succeeded: `patched_fns` function slots were overwritten in `__TEXT,__text`
    /// and `rehashed_pages` 4 KiB pages were re-hashed in `LC_CODE_SIGNATURE`.
    Patched { patched_fns: usize, rehashed_pages: usize },
    /// In-place patch could not safely apply; caller must run a full link for `reason`.
    NeedFullLink { reason: PatchSkipReason },
}

/// One placed function's fixed slot in a baseline Mach-O image.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlotEntry {
    pub symbol: Symbol,
    /// Image/file offset inside `__TEXT,__text`.
    pub at: u64,
    /// Current active code length, excluding trap padding.
    pub code_len: u64,
    /// Replaceable bytes starting at `at`, excluding gaps reserved for alignment.
    pub slot_cap: u64,
    /// Entry point used by callers and data relocations for the full lifetime of the image.
    pub home_at: u64,
    pub home_cap: u64,
    /// Image offset of the function's local GOT cell, or zero in a compact image.
    pub got_at: u64,
    /// File offset of the ELF GOT cell's RELATIVE relocation, or zero if absent.
    pub rela_at: u64,
    pub relro_at: u64,
    /// Whether this symbol was folded onto another identical record in the baseline layout.
    pub folded: bool,
    /// `true` iff 2 or more distinct symbols share physical slot `at` (refused on edit so patching
    /// one symbol never corrupts a folded twin).
    pub shared_slot: bool,
    /// Deterministic BLAKE3 digest of the relocated machine code in `[at .. at + code_len)`.
    pub code_digest: [u8; 32],
    /// Deterministic 32-byte ABI signature digest verified before in-place patching or startup
    /// `BZOV01` GOT-overlay swapping.
    pub abi_hash: [u8; 32],
}

/// One GOT import cell in a baseline Mach-O image (sorted ascending by `symbol`; import `k` sits
/// at `got_at + 8 * k`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GotSlot {
    pub symbol: Symbol,
    pub weak: bool,
}

/// Per-slot raw record & unwind provenance parallel 1:1 with [`SlotTable::slots`] when captured
/// from a full export (enables `O(|changed|)` diffing and unwind/LSDA safety checks).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlotMeta {
    /// Number of relocation rows in the current function record.
    pub reloc_count: u32,
    /// BLAKE3 digest of the raw `CodeView::bytes()` before relocation.
    pub record_digest: [u8; 32],
    /// BLAKE3 digest of `CodeView::frame()` and `CodeView::pad(..)` unwind metadata.
    pub unwind_digest: [u8; 32],
    pub relro_digest: [u8; 32],
    /// Original full-link code length (the FDE `pc_range` when `has_lsda` is true).
    pub baseline_code_len: u64,
    /// `true` iff this function has landing pads (`unwind.frame().is_some() && unwind.lands()`).
    pub has_lsda: bool,
    pub has_unwind: bool,
    /// Full-link relocations from other atoms can reference an address inside this body.
    pub has_interior_incoming: bool,
    /// `true` iff this slot is a user function (`tier.is_some()`), `false` for export-made start records.
    pub is_user_fn: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct FileStamp {
    pub dev: u64,
    pub ino: u64,
    pub len: u64,
    pub mtime: i64,
    pub mtime_nsec: i64,
    pub ctime: i64,
    pub ctime_nsec: i64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum PatchCommitState {
    Clean = 0,
    InProgress = 1,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FreeHole {
    pub at: u64,
    pub cap: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct IncrementalSlotState {
    platform: Platform,
    incremental_padded: bool,
    commit_state: PatchCommitState,
    generation: u64,
    image_len: u64,
    file_stamp: FileStamp,
    overflow_at: u64,
    overflow_cursor: u64,
    overflow_end: u64,
    fn_got_at: u64,
    fn_got_rela_at: u64,
}

impl IncrementalSlotState {
    fn from_laid(laid: &Laid<'_, '_>) -> Self {
        Self {
            platform: match laid.page {
                crate::elf::PAGE => Platform::LinuxArm64,
                crate::elf::PAGE_X86_64 => Platform::LinuxX86_64,
                _ => Platform::MacosArm64,
            },
            incremental_padded: laid.overflow_len != 0,
            commit_state: PatchCommitState::Clean,
            generation: 0,
            image_len: 0,
            file_stamp: FileStamp::default(),
            overflow_at: laid.overflow_at,
            overflow_cursor: laid.overflow_at,
            overflow_end: laid.overflow_at + laid.overflow_len,
            fn_got_at: laid.fn_got_at,
            fn_got_rela_at: 0,
        }
    }
}

/// Compact, deterministic snapshot of a baseline [`Laid`] image's section geometry, non-text
/// digest (const/data/imports/fixups/TLS/EH/symtab), relocation lookup tables (GOT, data, TLS),
/// and per-function aligned slot table.
pub struct SlotTable<'a> {
    pub text_at: u64,
    pub text_len: u64,
    pub const_at: u64,
    pub data_at: u64,
    pub zero_at: u64,
    pub zero_len: u64,
    pub end: u64,
    pub entry: u64,
    pub non_text_digest: [u8; 32],
    got_at: u64,
    tls_indices_at: u64,
    inputs_digest: [u8; 32],
    uuid_seed: [u8; 32],
    binary_uuid: [u8; 16],
    user_fn_count: u32,
    bound_imports: u32,
    eh_functions: u32,
    incremental: IncrementalSlotState,
    rows: SlotRowsGuard<'a>,
}

// The external SlotTable API owns its rows and releases them on Drop. Keep the
// allocator at that boundary, once for all allocator-free buffers.
#[derive(PartialEq, Eq)]
#[blaze::linear]
struct SlotRows {
    slots: CapVec<SlotEntry>,
    slot_meta: CapVec<SlotMeta>,
    // Fenwick tree over symbol-ordered relocation counts. Derived at capture/decode,
    // never serialized. A changed row shifts later spans without rewriting them.
    reloc_sums: CapVec<u64>,
    got_imports: CapVec<GotSlot>,
    data_homes: CapVec<PlacedData>,
    tls_symbols: CapVec<Symbol>,
    free_holes: CapVec<FreeHole>,
    stub_homes: CapVec<(Symbol, u64)>,
}

// Teardown accepts any allocator lifetime so a directory can shorten the table borrow.
type ReleaseSlotRows = for<'a> fn((SlotRows, Alloc<'a>));
type SlotRowsGuard<'a> = LinearGuard<(SlotRows, Alloc<'a>), ReleaseSlotRows>;

impl SlotRows {
    fn guarded<'a>(
        slots: usize,
        meta: usize,
        got: usize,
        data: usize,
        tls: usize,
    ) -> SlotRowsGuard<'a> using alloc: Alloc<'a> {
        let rows = Self {
            slots: CapVec::new(),
            slot_meta: CapVec::new(),
            reloc_sums: CapVec::new(),
            got_imports: CapVec::new(),
            data_homes: CapVec::new(),
            tls_symbols: CapVec::new(),
            free_holes: CapVec::new(),
            stub_homes: CapVec::new(),
        };
        let release: ReleaseSlotRows = Self::release;
        let mut guarded = LinearGuard::new((rows, alloc), release);
        guarded.0.slots.reserve_exact(slots);
        guarded.0.slot_meta.reserve_exact(meta);
        guarded.0.reloc_sums.reserve_exact(meta);
        guarded.0.got_imports.reserve_exact(got);
        guarded.0.data_homes.reserve_exact(data);
        guarded.0.tls_symbols.reserve_exact(tls);
        guarded
    }

    fn index_relocs(&mut self) using alloc: Alloc<'_> {
        // Both dimensions are u32 on wire, so all intermediate sums fit in u64.
        for meta in self.slot_meta.iter() {
            self.reloc_sums.push(u64::from(meta.reloc_count));
        }
        for i in 0..self.reloc_sums.len() {
            let Some(&subtotal) = self.reloc_sums.get(i) else { break };
            if let Some(parent) = self.reloc_sums.get_mut(i | (i + 1)) {
                *parent += subtotal;
            }
        }
    }

    fn release(#[blaze::consumes] owned: (Self, Alloc<'_>)) {
        let (rows, alloc) = owned;
        let Self { slots, slot_meta, reloc_sums, got_imports, data_homes, tls_symbols, free_holes, stub_homes } = rows;
        with alloc = alloc {
            slots.free();
            slot_meta.free();
            reloc_sums.free();
            got_imports.free();
            data_homes.free();
            tls_symbols.free();
            free_holes.free();
            stub_homes.free();
        }
    }
}

impl PartialEq for SlotTable<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.text_at == other.text_at
            && self.text_len == other.text_len
            && self.const_at == other.const_at
            && self.data_at == other.data_at
            && self.zero_at == other.zero_at
            && self.zero_len == other.zero_len
            && self.end == other.end
            && self.entry == other.entry
            && self.non_text_digest == other.non_text_digest
            && self.got_at == other.got_at
            && self.tls_indices_at == other.tls_indices_at
            && self.inputs_digest == other.inputs_digest
            && self.uuid_seed == other.uuid_seed
            && self.binary_uuid == other.binary_uuid
            && self.user_fn_count == other.user_fn_count
            && self.bound_imports == other.bound_imports
            && self.eh_functions == other.eh_functions
            && self.incremental == other.incremental
            && self.rows.0 == other.rows.0
    }
}

impl Eq for SlotTable<'_> {}

impl core::fmt::Debug for SlotTable<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SlotTable")
            .field("text_at", &self.text_at)
            .field("text_len", &self.text_len)
            .field("const_at", &self.const_at)
            .field("data_at", &self.data_at)
            .field("zero_at", &self.zero_at)
            .field("zero_len", &self.zero_len)
            .field("end", &self.end)
            .field("entry", &self.entry)
            .field("non_text_digest", &self.non_text_digest)
            .field("got_at", &self.got_at)
            .field("tls_indices_at", &self.tls_indices_at)
            .field("inputs_digest", &self.inputs_digest)
            .field("uuid_seed", &self.uuid_seed)
            .field("binary_uuid", &self.binary_uuid)
            .field("user_fn_count", &self.user_fn_count)
            .field("bound_imports", &self.bound_imports)
            .field("eh_functions", &self.eh_functions)
            .field("incremental", &self.incremental)
            .field("slots", &self.rows.0.slots.as_slice())
            .field("slot_meta", &self.rows.0.slot_meta.as_slice())
            .field("got_imports", &self.rows.0.got_imports.as_slice())
            .field("data_homes", &self.rows.0.data_homes.as_slice())
            .field("tls_symbols", &self.rows.0.tls_symbols.as_slice())
            .field("free_holes", &self.rows.0.free_holes.as_slice())
            .field("stub_homes", &self.rows.0.stub_homes.as_slice())
            .finish()
    }
}

/// Deterministic BLAKE3 digest of a raw `CodeView::bytes()` record for `O(1)` delta diffing.
pub fn hash_raw_record(bytes: &[u8]) -> [u8; 32] {
    let mut h = Hasher::new(DELTA_RAW_RECORD_DOMAIN);
    h.update(&u64::try_from(bytes.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(bytes);
    h.finish().0
}

/// Deterministic BLAKE3 digest of a `bzcode10` [`RecordView`]'s unwind metadata (`unwind_frame`
/// and `unwind_row` rows).
pub(crate) fn hash_record_unwind(record: RecordView<'_>) -> [u8; 32] {
    let mut h = Hasher::new(DELTA_UNWIND_DOMAIN);
    let frame_word = record.unwind_frame().and_then(|f| f.word().ok()).unwrap_or(0);
    h.update(&frame_word.to_le_bytes());
    let rows = record.unwind_rows();
    h.update(&u64::try_from(rows).unwrap_or(u64::MAX).to_le_bytes());
    for i in 0..rows {
        let r = record.unwind_row(i);
        h.update(&r.start.to_le_bytes());
        h.update(&r.len.to_le_bytes());
        h.update(&r.landing.to_le_bytes());
        h.update(&r.action.code().to_le_bytes());
    }
    h.finish().0
}

pub(crate) fn record_has_lsda(record: RecordView<'_>) -> bool {
    record.unwind_frame().is_some()
        && (0..record.unwind_rows()).any(|i| record.unwind_row(i).action != blaze_code::unwind::Action::Continue)
}

pub(crate) fn hash_record_relro(record: RecordView<'_>) -> [u8; 32] {
    fn hash_target(h: &mut Hasher, record: RecordView<'_>, idx: u32) {
        match idx {
            OWN_RELRO => { h.update(&[0]); }
            OWN_CODE => { h.update(&[1]); }
            _ => {
                let target = record.target(to_idx(idx));
                h.update(&[2]);
                h.update(&u64::from(target.space.wire_byte()).to_le_bytes());
                h.update(&target.symbol.0);
            }
        }
    }

    let mut h = Hasher::new("blaze-export delta fn relro 1");
    h.update(&usize_to_u64(record.relro().len()).to_le_bytes());
    h.update(record.relro());
    for i in 0..record.words() {
        let word = record.word(i);
        h.update(&[0]);
        h.update(&word.at.to_le_bytes());
        h.update(&word.addend.to_le_bytes());
        hash_target(&mut h, record, word.target);
    }
    for i in 0..record.relocs() {
        let reloc = record.reloc(i);
        if reloc.in_relro {
            h.update(&[1]);
            h.update(&reloc.at.to_le_bytes());
            h.update(&reloc_kind_tag(reloc.kind).to_le_bytes());
            h.update(&reloc.addend.to_le_bytes());
            hash_target(&mut h, record, reloc.target);
        }
    }
    h.finish().0
}

fn hash_non_text_laid(laid: &Laid<'_, '_>, aux_digest: [u8; 32]) -> [u8; 32] {
    let mut h = Hasher::new(DELTA_NON_TEXT_DOMAIN);
    h.update(&laid.page.to_le_bytes());
    h.update(&laid.const_at.to_le_bytes());
    h.update(&u64::try_from(laid.konst.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(laid.konst.as_slice());
    h.update(&laid.got_at.to_le_bytes());
    h.update(&laid.data_at.to_le_bytes());
    h.update(&u64::try_from(laid.data.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(laid.data.as_slice());
    h.update(&laid.zero_at.to_le_bytes());
    h.update(&laid.zero_len.to_le_bytes());
    h.update(&laid.end.to_le_bytes());
    h.update(&laid.entry.to_le_bytes());
    h.update(&laid.tables_room.to_le_bytes());
    match laid.inits {
        Some((at, len)) => {
            h.update(&[1]);
            h.update(&at.to_le_bytes());
            h.update(&len.to_le_bytes());
        }
        None => {
            h.update(&[0]);
        }
    }
    match laid.native_inits_at {
        Some(at) => {
            h.update(&[1]);
            h.update(&at.to_le_bytes());
        }
        None => {
            h.update(&[0]);
        }
    }
    h.update(&[u8::from(laid.has_tls)]);
    h.update(&laid.tls_count.to_le_bytes());
    h.update(&u64::try_from(laid.imports.len()).unwrap_or(u64::MAX).to_le_bytes());
    for imp in laid.imports.iter() {
        h.update(&imp.symbol.0);
        h.update(&u64::try_from(imp.name.len()).unwrap_or(u64::MAX).to_le_bytes());
        h.update(imp.name.as_bytes());
        h.update(&[u8::from(imp.weak)]);
    }
    h.update(&u64::try_from(laid.fixups.len()).unwrap_or(u64::MAX).to_le_bytes());
    for f in laid.fixups.iter() {
        h.update(&f.at.to_le_bytes());
        match f.to {
            FixTo::Rebase { target } => {
                h.update(&[0]);
                h.update(&target.to_le_bytes());
            }
            FixTo::Bind { import } => {
                h.update(&[1]);
                h.update(&import.to_le_bytes());
            }
        }
    }
    h.update(&aux_digest);
    h.finish().0
}

pub(crate) fn hash_fn_code(code: &[u8]) -> [u8; 32] {
    let mut h = Hasher::new(DELTA_CODE_DOMAIN);
    h.update(&u64::try_from(code.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(code);
    h.finish().0
}

struct SlotReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> SlotReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn take(&mut self, len: usize) -> Result<&'a [u8], SlotTableCodecError> {
        let end = self.pos.checked_add(len).ok_or(SlotTableCodecError::TooLarge { what: "cursor" })?;
        let Some(slice) = self.bytes.get(self.pos..end) else {
            return Err(SlotTableCodecError::Truncated { need: end, have: self.bytes.len() });
        };
        self.pos = end;
        Ok(slice)
    }

    fn u8(&mut self) -> Result<u8, SlotTableCodecError> {
        let s = self.take(1)?;
        s.first().copied().ok_or(SlotTableCodecError::Truncated { need: self.pos, have: self.bytes.len() })
    }

    fn fixed<const N: usize>(&mut self) -> Result<[u8; N], SlotTableCodecError> {
        let mut bytes = [0; N];
        bytes.copy_from_slice(self.take(N)?);
        Ok(bytes)
    }

    fn u32(&mut self) -> Result<u32, SlotTableCodecError> {
        Ok(u32::from_le_bytes(self.fixed()?))
    }

    fn u64(&mut self) -> Result<u64, SlotTableCodecError> {
        Ok(u64::from_le_bytes(self.fixed()?))
    }

    fn i64(&mut self) -> Result<i64, SlotTableCodecError> {
        Ok(i64::from_le_bytes(self.u64()?.to_le_bytes()))
    }

    fn symbol(&mut self) -> Result<Symbol, SlotTableCodecError> {
        Ok(Symbol(self.fixed()?))
    }
}

fn encode_data_space(space: Space) -> Result<u8, SlotTableCodecError> {
    let tag = space.wire_byte();
    match space {
        Space::Static | Space::Vtable => Ok(tag),
        Space::Func | Space::Tls | Space::Outside | Space::WeakOutside => {
            Err(SlotTableCodecError::InvalidSpaceTag { tag })
        }
    }
}

fn decode_data_space(tag: u8) -> Result<Space, SlotTableCodecError> {
    let space = Space::from_wire_byte(tag).ok_or(SlotTableCodecError::InvalidSpaceTag { tag })?;
    encode_data_space(space)?;
    Ok(space)
}

/// Full-export context captured alongside [`Laid`] when building a Mach-O delta [`SlotTable`].
pub(crate) struct SlotExportContext<'a> {
    pub(crate) aux_digest: [u8; 32],
    pub(crate) inputs_digest: [u8; 32],
    pub(crate) uuid_seed: [u8; 32],
    pub(crate) binary_uuid: [u8; 16],
    pub(crate) bound_imports: u32,
    pub(crate) eh_functions: u32,
    pub(crate) tls_indices_at: u64,
    pub(crate) tls_symbols: &'a [Symbol],
    /// Optional per-user-function raw record digests (used by the temporary `CodeView` boundary
    /// adapter so `SlotMeta::record_digest` matches `raw_record_digest(CodeView::bytes())`).
    /// `None` for direct `RecordView` exports, which hash `member.record.bytes()`.
    pub(crate) raw_record_digests: Option<&'a [[u8; 32]]>,
}

fn slot_address_counts(placed: &[Placed]) -> CapVec<(u64, u32)> using alloc: Alloc<'_> {
    let mut addresses = CapVec::with_capacity(placed.len());
    for row in placed {
        addresses.push(row.at);
    }
    addresses.sort_unstable();
    let mut counts = CapVec::<(u64, u32)>::with_capacity(addresses.len());
    for &at in addresses.iter() {
        if let Some(last) = counts.last_mut().filter(|last| last.0 == at) {
            last.1 = last.1.saturating_add(1);
        } else {
            counts.push((at, 1));
        }
    }
    addresses.free();
    counts
}

fn mark_interior_incoming(laid: &Laid<'_, '_>, members: &[Member<'_>], paired: &mut [(SlotEntry, SlotMeta)]) {
    // Compact layouts can interleave folded aliases with distinct homes. Only a unique
    // slot can be patched, so marking one alias is sufficient for a shared address.
    // The mark is serialized, so always select the greatest symbol at that address.
    let key = |(entry, _): &(SlotEntry, SlotMeta)| (entry.at, entry.symbol);
    if paired.iter().zip(paired.iter().skip(1)).any(|(a, b)| key(a) > key(b)) {
        paired.sort_unstable_by_key(key);
    }
    for fixup in laid.fixups.iter() {
        if let FixTo::Rebase { target } = fixup.to {
            let end = paired.partition_point(|(entry, _)| entry.at < target);
            if let Some((entry, meta)) = end.checked_sub(1).and_then(|i| paired.get_mut(i)) {
                if target < entry.at + entry.code_len {
                    meta.has_interior_incoming = true;
                }
            }
        }
    }
    paired.sort_unstable_by_key(|(entry, _)| entry.symbol);
    for member in members {
        let record = member.record;
        for i in 0..record.relocs() {
            let reloc = record.reloc(i);
            let entry_addend = if matches!(reloc.kind, RelocKind::Pc32 | RelocKind::GotPc32) { -4 } else { 0 };
            if reloc.addend != entry_addend {
                if let Some(target) = named(&record, reloc.target).filter(|target| target.space == Space::Func) {
                    if let Ok(i) = paired.binary_search_by_key(&target.symbol, |(entry, _)| entry.symbol) {
                        if let Some((_, meta)) = paired.get_mut(i) {
                            meta.has_interior_incoming = true;
                        }
                    }
                }
            }
        }
    }
}

impl<'a> SlotTable<'a> {
    /// Captures the fixed aligned slot table and non-text digest from a baseline [`Laid`] image.
    /// `aux_digest` covers writer-owned non-text metadata (EH tables, symbol table / names,
    /// code-signature identifier, and merged native image if any).
    pub fn from_laid(laid: &Laid<'_, '_>, aux_digest: [u8; 32], alloc: Alloc<'a>) -> Result<SlotTable<'a>, ExportError> {
        let text_len = u64::try_from(laid.text.len())
            .map_err(|cause| ExportError::Integer { cause, what: "SlotTable __text length", len: u64::MAX })?;
        let text_end = laid.text_at.saturating_add(text_len);

        // Sort unique physical slot addresses so each slot's aligned capacity is exact up to the
        // next placed function (or end of `__text`), and detect folded slots shared by 2+ symbols.
        let unique_ats = with alloc = alloc { slot_address_counts(&laid.placed) };
        let unique_ats = LinearGuard::new(unique_ats, move |values| values.drop_with(alloc));

        let mut rows = with alloc = alloc {
            SlotRows::guarded(laid.placed.len(), 0, laid.imports.len(), laid.placed_data.len(), 0)
        };
        for p in laid.placed.iter() {
            let rel_u64 = p
                .at
                .checked_sub(laid.text_at)
                .ok_or(ExportError::WordOutside { from: p.symbol, at: p.at })?;
            let rel = usize::try_from(rel_u64)
                .map_err(|cause| ExportError::FunctionOffset { symbol: p.symbol, at: p.at, what: "relative offset", cause })?;
            let len_usize = usize::try_from(p.len)
                .map_err(|cause| ExportError::FunctionOffset { symbol: p.symbol, at: p.at, what: "code length", cause })?;
            let end_usize = rel
                .checked_add(len_usize)
                .ok_or(ExportError::WordOutside { from: p.symbol, at: p.at })?;
            let code_slice = laid
                .text
                .get(rel..end_usize)
                .ok_or(ExportError::WordOutside { from: p.symbol, at: p.at })?;

            let idx = unique_ats
                .binary_search_by_key(&p.at, |&(at, _)| at)
                .map_err(|insertion| ExportError::MissingSlot { symbol: p.symbol, at: p.at, insertion })?;
            let count = unique_ats.get(idx).ok_or(ExportError::MissingSlot { symbol: p.symbol, at: p.at, insertion: idx })?.1;
            let next_at = unique_ats
                .get(idx.saturating_add(1))
                .map_or(text_end, |&(at, _)| at);
            // Without the text plan, neither island nor final stub offsets are known.
            let slot_cap = if laid.veneers != 0 || (next_at == text_end && !laid.imports.is_empty()) {
                p.len
            } else {
                next_at.saturating_sub(p.at)
            };

            with alloc = alloc {
                rows.0.slots.push(SlotEntry {
                    symbol: p.symbol,
                    at: p.at,
                    code_len: p.len,
                    slot_cap,
                    home_at: p.at,
                    home_cap: slot_cap,
                    got_at: 0,
                    rela_at: 0,
                    relro_at: 0,
                    folded: p.folded,
                    shared_slot: count > 1,
                    code_digest: hash_fn_code(code_slice),
                    abi_hash: default_symbol_abi_hash(p.symbol, laid.page == crate::elf::PAGE_X86_64),
                });
            }
        }
        rows.0.slots.sort_unstable_by(|a, b| a.symbol.cmp(&b.symbol));

        with alloc = alloc {
            for imp in laid.imports.iter() {
                rows.0.got_imports.push(GotSlot { symbol: imp.symbol, weak: imp.weak });
            }
            rows.0.data_homes.extend_from_slice(laid.placed_data.as_slice());
        }

        Ok(SlotTable {
            text_at: laid.text_at,
            text_len,
            const_at: laid.const_at,
            data_at: laid.data_at,
            zero_at: laid.zero_at,
            zero_len: laid.zero_len,
            end: laid.end,
            entry: laid.entry,
            non_text_digest: hash_non_text_laid(laid, aux_digest),
            got_at: laid.got_at,
            tls_indices_at: 0,
            inputs_digest: [0u8; 32],
            uuid_seed: [0u8; 32],
            binary_uuid: [0u8; 16],
            user_fn_count: 0,
            bound_imports: u32::try_from(laid.imports.len()).unwrap_or(u32::MAX),
            eh_functions: 0,
            incremental: IncrementalSlotState::from_laid(laid),
            rows,
        })
    }

    /// Captures the baseline using bounded reads of relocated function bodies.
    pub(crate) fn from_laid_with_context_and_reader<E>(
        laid: &Laid<'_, '_>,
        members: &[Member<'_>],
        ctx: &SlotExportContext<'_>,
        text_plan: &TextEmitPlan<'_>,
        mut read: impl FnMut(u64, &mut [u8]) -> Result<(), crate::par::EmitError<E>>,
    ) -> Result<SlotTable<'a>, crate::par::EmitError<E>> using alloc: Alloc<'a> {
        let text_len = usize_to_u64(text_plan.total_text_len());
        let mut scratch = [0u8; 16 << 10];
        let text_end = laid.text_at.saturating_add(text_len);
        let functions_end = text_plan.stub_at.iter().copied()
            .filter(|&at| at != NO_STUB)
            .min()
            .unwrap_or(text_end);
        let mut veneer_ats = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        if !text_plan.incremental.independent_slots() {
            for veneer in text_plan.veneers.iter() {
                veneer_ats.push(veneer.at);
            }
            veneer_ats.sort_unstable();
        }

        let unique_ats = slot_address_counts(&laid.placed);
        let unique_ats = LinearGuard::new(unique_ats, move |values| values.drop_with(alloc));
        let paired = CapVec::<(SlotEntry, SlotMeta)>::try_with_capacity(laid.placed.len())
            .map_err(|cause| ExportError::Allocation { what: "slot metadata", cause })?;
        let mut paired = LinearGuard::new(paired, move |values| values.drop_with(alloc));
        let mut user_fn_count = 0u32;
        for (p, &member_idx_u32) in laid.placed.iter().zip(laid.placed_member.iter()) {
            let member_idx = usize::try_from(member_idx_u32)
                .map_err(|cause| ExportError::FunctionOffset { symbol: p.symbol, at: p.at, what: "member index", cause })?;
            let member = members.get(member_idx).ok_or(ExportError::EhNoRecord { symbol: p.symbol })?;
            if p.at < laid.text_at || p.at.checked_add(p.len).map_or(true, |end| end > text_end) {
                return Err(ExportError::WordOutside { from: p.symbol, at: p.at }.into());
            }
            let mut hash = Hasher::new(DELTA_CODE_DOMAIN);
            hash.update(&p.len.to_le_bytes());
            let mut pos = 0;
            while pos < p.len {
                let count = usize::try_from((p.len - pos).min(usize_to_u64(scratch.len())))
                    .map_err(|cause| ExportError::FunctionOffset { symbol: p.symbol, at: p.at, what: "code chunk", cause })?;
                let bytes = scratch.get_mut(..count).ok_or(ExportError::WordOutside { from: p.symbol, at: p.at })?;
                read(p.at + pos, bytes)?;
                hash.update(bytes);
                pos += usize_to_u64(count);
            }
            let code_digest = hash.finish().0;

            let idx = unique_ats
                .binary_search_by_key(&p.at, |&(at, _)| at)
                .map_err(|insertion| ExportError::MissingSlot { symbol: p.symbol, at: p.at, insertion })?;
            let count = unique_ats.get(idx).ok_or(ExportError::MissingSlot { symbol: p.symbol, at: p.at, insertion: idx })?.1;
            let slot_cap = if text_plan.incremental.independent_slots() {
                text_plan.slot_capacity(member.record)
            } else {
                // In compact images, the body may end at an island or an import stub before
                // the next function. Never count that executable island as spare capacity.
                let next_at = unique_ats.get(idx.saturating_add(1)).map_or(text_end, |&(at, _)| at);
                let next_veneer = veneer_ats.get(veneer_ats.partition_point(|&at| at <= p.at))
                    .copied().unwrap_or(text_end);
                next_at.min(next_veneer).min(functions_end).saturating_sub(p.at)
            };

            if p.len > slot_cap || p.at.checked_add(slot_cap).map_or(true, |end| end > text_end) {
                return Err(ExportError::WordOutside { from: p.symbol, at: p.at }.into());
            }
            if slot_cap > u64::from(u32::MAX) {
                return Err(ExportError::TooLarge { what: "function slot", len: slot_cap }.into());
            }
            let is_user_fn = member.tier.is_some();
            if is_user_fn {
                user_fn_count = user_fn_count.saturating_add(1);
            }
            let entry = SlotEntry {
                symbol: p.symbol,
                at: p.at,
                code_len: p.len,
                slot_cap,
                home_at: p.at,
                home_cap: slot_cap,
                got_at: 0,
                rela_at: 0,
                relro_at: *layout_row(&text_plan.relro_at, member_idx, "member RELRO")?,
                folded: p.folded,
                shared_slot: count > 1,
                code_digest,
                abi_hash: compute_record_abi_hash(p.symbol, member.record, None),
            };
            let record_digest = ctx
                .raw_record_digests
                .and_then(|digests| digests.get(member_idx).copied())
                .unwrap_or_else(|| hash_raw_record(member.record.bytes()));
            let meta = SlotMeta {
                reloc_count: u32::try_from(member.record.relocs()).map_err(|cause| ExportError::Integer { cause,
                    what: "slot relocation count", len: usize_to_u64(member.record.relocs()),
                })?,
                record_digest,
                unwind_digest: hash_record_unwind(member.record),
                relro_digest: hash_record_relro(member.record),
                baseline_code_len: p.len,
                has_lsda: record_has_lsda(member.record),
                has_unwind: member.record.unwind_frame().is_some() || member.record.unwind_rows() != 0,
                has_interior_incoming: false,
                is_user_fn,
            };
            paired.push((entry, meta));
        }
        mark_interior_incoming(laid, members, &mut paired);

        let mut rows = SlotRows::guarded(
            paired.len(), paired.len(), laid.imports.len(), laid.placed_data.len(), ctx.tls_symbols.len(),
        );
        for (i, (entry, meta)) in paired.iter().enumerate() {
            let mut entry = *entry;
            if text_plan.fn_got_count != 0 {
                entry.got_at = text_plan.fn_got_at + 8 * usize_to_u64(i);
            }
            rows.0.slots.push(entry);
            rows.0.slot_meta.push(*meta);
        }
        rows.0.index_relocs();
        for imp in laid.imports.iter() {
            rows.0.got_imports.push(GotSlot { symbol: imp.symbol, weak: imp.weak });
        }
        rows.0.data_homes.extend_from_slice(laid.placed_data.as_slice());
        if let Some((symbol, at)) = text_plan.tls_desc {
            let target = Target { space: Space::Static, symbol };
            if let Err(i) = rows.0.data_homes.binary_search_by_key(&target, |row| row.target) {
                rows.0.data_homes.insert_shift(i, PlacedData { target, at });
            }
        }
        for (imp, &at) in laid.imports.iter().zip(text_plan.stub_at.iter()) {
            if at != NO_STUB {
                rows.0.stub_homes.push((imp.symbol, at));
            }
        }
        rows.0.tls_symbols.extend_from_slice(ctx.tls_symbols);
        rows.0.tls_symbols.sort_unstable();
        dedup_by(&mut rows.0.tls_symbols, |a, b| a == b);

        Ok(SlotTable {
            text_at: laid.text_at,
            text_len,
            const_at: laid.const_at,
            data_at: laid.data_at,
            zero_at: laid.zero_at,
            zero_len: laid.zero_len,
            end: laid.end,
            entry: laid.entry,
            non_text_digest: hash_non_text_laid(laid, ctx.aux_digest),
            got_at: laid.got_at,
            tls_indices_at: if rows.0.tls_symbols.is_empty() { 0 } else { ctx.tls_indices_at },
            inputs_digest: ctx.inputs_digest,
            uuid_seed: ctx.uuid_seed,
            binary_uuid: ctx.binary_uuid,
            user_fn_count,
            bound_imports: ctx.bound_imports,
            eh_functions: ctx.eh_functions,
            incremental: IncrementalSlotState::from_laid(laid),
            rows,
        })
    }

    /// Encodes this [`SlotTable`] into the canonical, deterministic, BLAKE3-checksummed `BLZSLT01`
    /// little-endian binary format in `alloc`.
    pub fn encode(&self) -> Result<CapVec<u8>, SlotTableCodecError> using alloc: Alloc<'_> {
        let has_meta = !self.rows.0.slot_meta.is_empty();
        if has_meta && self.rows.0.slot_meta.len() != self.rows.0.slots.len() {
            return Err(SlotTableCodecError::InvalidFlags { what: "slot_meta count", value: 1 });
        }
        let slots_len = u32::try_from(self.rows.0.slots.len()).map_err(|cause| SlotTableCodecError::Integer { cause, what: "slots count" })?;
        let got_len = u32::try_from(self.rows.0.got_imports.len()).map_err(|cause| SlotTableCodecError::Integer { cause, what: "GOT count" })?;
        let data_len = u32::try_from(self.rows.0.data_homes.len()).map_err(|cause| SlotTableCodecError::Integer { cause, what: "data homes count" })?;
        let tls_len = u32::try_from(self.rows.0.tls_symbols.len()).map_err(|cause| SlotTableCodecError::Integer { cause, what: "TLS count" })?;
        let holes_len = u32::try_from(self.rows.0.free_holes.len()).map_err(|cause| SlotTableCodecError::Integer { cause, what: "free holes count" })?;
        let stubs_len = u32::try_from(self.rows.0.stub_homes.len()).map_err(|cause| SlotTableCodecError::Integer { cause, what: "stub homes count" })?;

        let slots_bytes = self.rows.0.slots.len().checked_mul(SLOT_ENTRY_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "slots bytes" })?;
        let meta_bytes = if has_meta {
            self.rows.0.slot_meta.len().checked_mul(SLOT_META_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "slot_meta bytes" })?
        } else {
            0
        };
        let got_bytes = self.rows.0.got_imports.len().checked_mul(GOT_SLOT_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "GOT bytes" })?;
        let data_bytes = self.rows.0.data_homes.len().checked_mul(DATA_HOME_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "data bytes" })?;
        let tls_bytes = self.rows.0.tls_symbols.len().checked_mul(TLS_SYM_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "TLS bytes" })?;
        let holes_bytes = self.rows.0.free_holes.len().checked_mul(FREE_HOLE_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "free holes bytes" })?;
        let stubs_bytes = self.rows.0.stub_homes.len().checked_mul(STUB_HOME_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "stub homes bytes" })?;
        let total = SLOT_TABLE_HEADER_LEN
            .checked_add(slots_bytes)
            .and_then(|n| n.checked_add(meta_bytes))
            .and_then(|n| n.checked_add(got_bytes))
            .and_then(|n| n.checked_add(data_bytes))
            .and_then(|n| n.checked_add(tls_bytes))
            .and_then(|n| n.checked_add(holes_bytes))
            .and_then(|n| n.checked_add(stubs_bytes))
            .and_then(|n| n.checked_add(SLOT_TABLE_CHECKSUM_LEN))
            .ok_or(SlotTableCodecError::TooLarge { what: "total encoded length" })?;

        let mut out = LinearGuard::new(
            CapVec::try_with_capacity(total).map_err(SlotTableCodecError::Alloc)?,
            move |v| v.drop_with(alloc),
        );
        let mut flags: u32 = if has_meta { SLOT_TABLE_FLAG_HAS_META } else { 0 };
        if self.incremental.incremental_padded {
            flags |= SLOT_TABLE_FLAG_INCREMENTAL_PADDED;
        }
        out.extend_from_slice(SLOT_TABLE_MAGIC);
        out.extend_from_slice(&SLOT_TABLE_VERSION.to_le_bytes());
        out.extend_from_slice(&flags.to_le_bytes());
        out.extend_from_slice(&self.text_at.to_le_bytes());
        out.extend_from_slice(&self.text_len.to_le_bytes());
        out.extend_from_slice(&self.const_at.to_le_bytes());
        out.extend_from_slice(&self.data_at.to_le_bytes());
        out.extend_from_slice(&self.zero_at.to_le_bytes());
        out.extend_from_slice(&self.zero_len.to_le_bytes());
        out.extend_from_slice(&self.end.to_le_bytes());
        out.extend_from_slice(&self.entry.to_le_bytes());
        out.extend_from_slice(&self.got_at.to_le_bytes());
        out.extend_from_slice(&self.tls_indices_at.to_le_bytes());
        out.extend_from_slice(&self.non_text_digest);
        out.extend_from_slice(&self.inputs_digest);
        out.extend_from_slice(&self.uuid_seed);
        out.extend_from_slice(&self.binary_uuid);
        out.extend_from_slice(&self.user_fn_count.to_le_bytes());
        out.extend_from_slice(&self.bound_imports.to_le_bytes());
        out.extend_from_slice(&self.eh_functions.to_le_bytes());
        out.extend_from_slice(&slots_len.to_le_bytes());
        out.extend_from_slice(&got_len.to_le_bytes());
        out.extend_from_slice(&data_len.to_le_bytes());
        out.extend_from_slice(&tls_len.to_le_bytes());
        let state = self.incremental;
        let platform: u32 = match state.platform {
            Platform::MacosArm64 => 0,
            Platform::LinuxArm64 => 1,
            Platform::LinuxX86_64 => 2,
            Platform::WindowsX86_64 => 3,
            Platform::WindowsArm64 => 4,
        };
        let commit: u32 = match state.commit_state {
            PatchCommitState::Clean => 0,
            PatchCommitState::InProgress => 1,
        };
        out.extend_from_slice(&platform.to_le_bytes());
        out.extend_from_slice(&commit.to_le_bytes());
        out.extend_from_slice(&state.generation.to_le_bytes());
        out.extend_from_slice(&state.image_len.to_le_bytes());
        let stamp = state.file_stamp;
        out.extend_from_slice(&stamp.dev.to_le_bytes());
        out.extend_from_slice(&stamp.ino.to_le_bytes());
        out.extend_from_slice(&stamp.len.to_le_bytes());
        out.extend_from_slice(&stamp.mtime.to_le_bytes());
        out.extend_from_slice(&stamp.mtime_nsec.to_le_bytes());
        out.extend_from_slice(&stamp.ctime.to_le_bytes());
        out.extend_from_slice(&stamp.ctime_nsec.to_le_bytes());
        out.extend_from_slice(&state.overflow_at.to_le_bytes());
        out.extend_from_slice(&state.overflow_cursor.to_le_bytes());
        out.extend_from_slice(&state.overflow_end.to_le_bytes());
        out.extend_from_slice(&state.fn_got_at.to_le_bytes());
        out.extend_from_slice(&state.fn_got_rela_at.to_le_bytes());
        out.extend_from_slice(&holes_len.to_le_bytes());
        out.extend_from_slice(&stubs_len.to_le_bytes());

        for entry in self.rows.0.slots.iter() {
            let entry_flags: u8 = u8::from(entry.folded) | (u8::from(entry.shared_slot) << 1);
            out.extend_from_slice(&entry.symbol.0);
            out.extend_from_slice(&entry.at.to_le_bytes());
            out.extend_from_slice(&entry.code_len.to_le_bytes());
            out.extend_from_slice(&entry.slot_cap.to_le_bytes());
            out.extend_from_slice(&entry.home_at.to_le_bytes());
            out.extend_from_slice(&entry.home_cap.to_le_bytes());
            out.extend_from_slice(&entry.got_at.to_le_bytes());
            out.extend_from_slice(&entry.rela_at.to_le_bytes());
            out.extend_from_slice(&entry.relro_at.to_le_bytes());
            out.push(entry_flags);
            out.push(0);
            out.extend_from_slice(&entry.code_digest);
            out.extend_from_slice(&entry.abi_hash);
        }

        if has_meta {
            for meta in self.rows.0.slot_meta.iter() {
                let meta_flags: u8 = u8::from(meta.has_lsda)
                    | (u8::from(meta.is_user_fn) << 1)
                    | (u8::from(meta.has_unwind) << 2)
                    | (u8::from(meta.has_interior_incoming) << 3);
                out.extend_from_slice(&meta.record_digest);
                out.extend_from_slice(&meta.unwind_digest);
                out.extend_from_slice(&meta.relro_digest);
                out.extend_from_slice(&meta.baseline_code_len.to_le_bytes());
                out.extend_from_slice(&meta.reloc_count.to_le_bytes());
                out.push(meta_flags);
                out.push(0);
            }
        }

        for got in self.rows.0.got_imports.iter() {
            out.extend_from_slice(&got.symbol.0);
            out.push(u8::from(got.weak));
        }

        for placed in self.rows.0.data_homes.iter() {
            let space_tag = encode_data_space(placed.target.space)?;
            out.push(space_tag);
            out.extend_from_slice(&placed.target.symbol.0);
            out.extend_from_slice(&placed.at.to_le_bytes());
        }

        for sym in self.rows.0.tls_symbols.iter() {
            out.extend_from_slice(&sym.0);
        }
        for hole in self.rows.0.free_holes.iter() {
            out.extend_from_slice(&hole.at.to_le_bytes());
            out.extend_from_slice(&hole.cap.to_le_bytes());
        }
        for &(symbol, at) in self.rows.0.stub_homes.iter() {
            out.extend_from_slice(&symbol.0);
            out.extend_from_slice(&at.to_le_bytes());
        }

        let checksum = Hasher::new(SLOT_TABLE_CHECKSUM_DOMAIN).update(out.as_slice()).finish().0;
        out.extend_from_slice(&checksum);
        Ok(LinearGuard::dismiss(out))
    }

    /// Decodes and validates a canonical `BLZSLT01` [`SlotTable`] binary into `alloc`, verifying
    /// magic, BLAKE3 checksum, version, exact byte length (no truncation or trailing bytes), flags,
    /// and strict ascending table order.
    pub fn decode(bytes: &[u8], alloc: Alloc<'a>) -> Result<SlotTable<'a>, SlotTableCodecError> {
        let min_len = SLOT_TABLE_HEADER_LEN
            .checked_add(SLOT_TABLE_CHECKSUM_LEN)
            .ok_or(SlotTableCodecError::TooLarge { what: "minimum length" })?;
        if bytes.len() < SLOT_TABLE_MAGIC.len() {
            return Err(SlotTableCodecError::Truncated { need: min_len, have: bytes.len() });
        }
        if bytes.get(..SLOT_TABLE_MAGIC.len()) != Some(SLOT_TABLE_MAGIC.as_slice()) {
            return Err(SlotTableCodecError::BadMagic);
        }
        if bytes.len() < min_len {
            return Err(SlotTableCodecError::Truncated { need: min_len, have: bytes.len() });
        }

        let payload_len = bytes.len().saturating_sub(SLOT_TABLE_CHECKSUM_LEN);
        let Some(payload) = bytes.get(..payload_len) else {
            return Err(SlotTableCodecError::Truncated { need: min_len, have: bytes.len() });
        };
        let Some(stored_checksum) = bytes.get(payload_len..) else {
            return Err(SlotTableCodecError::Truncated { need: min_len, have: bytes.len() });
        };
        let expected_checksum = Hasher::new(SLOT_TABLE_CHECKSUM_DOMAIN).update(payload).finish().0;
        if stored_checksum != expected_checksum.as_slice() {
            return Err(SlotTableCodecError::ChecksumMismatch);
        }

        let mut r = SlotReader::new(payload);
        let _magic = r.take(SLOT_TABLE_MAGIC.len())?;
        let version = r.u32()?;
        if version != SLOT_TABLE_VERSION {
            return Err(SlotTableCodecError::UnsupportedVersion { version });
        }
        let flags = r.u32()?;
        if (flags & !(SLOT_TABLE_FLAG_HAS_META | SLOT_TABLE_FLAG_INCREMENTAL_PADDED)) != 0 {
            return Err(SlotTableCodecError::InvalidFlags { what: "header", value: flags });
        }
        let has_meta = (flags & SLOT_TABLE_FLAG_HAS_META) != 0;

        let text_at = r.u64()?;
        let text_len = r.u64()?;
        let const_at = r.u64()?;
        let data_at = r.u64()?;
        let zero_at = r.u64()?;
        let zero_len = r.u64()?;
        let end = r.u64()?;
        let entry = r.u64()?;
        let got_at = r.u64()?;
        let tls_indices_at = r.u64()?;
        let non_text_digest = r.fixed::<32>()?;
        let inputs_digest = r.fixed::<32>()?;
        let uuid_seed = r.fixed::<32>()?;
        let binary_uuid = r.fixed::<16>()?;
        let user_fn_count = r.u32()?;
        let bound_imports = r.u32()?;
        let eh_functions = r.u32()?;
        let slots_len = usize::try_from(r.u32()?).map_err(|cause| SlotTableCodecError::Integer { cause, what: "slots count" })?;
        let got_len = usize::try_from(r.u32()?).map_err(|cause| SlotTableCodecError::Integer { cause, what: "GOT count" })?;
        let data_len = usize::try_from(r.u32()?).map_err(|cause| SlotTableCodecError::Integer { cause, what: "data count" })?;
        let tls_len = usize::try_from(r.u32()?).map_err(|cause| SlotTableCodecError::Integer { cause, what: "TLS count" })?;
        let platform = match r.u32()? {
            0 => Platform::MacosArm64,
            1 => Platform::LinuxArm64,
            2 => Platform::LinuxX86_64,
            3 => Platform::WindowsX86_64,
            4 => Platform::WindowsArm64,
            value => return Err(SlotTableCodecError::InvalidFlags { what: "platform", value }),
        };
        let commit_state = match r.u32()? {
            0 => PatchCommitState::Clean,
            1 => PatchCommitState::InProgress,
            value => return Err(SlotTableCodecError::InvalidFlags { what: "commit state", value }),
        };
        let incremental = IncrementalSlotState {
            platform,
            incremental_padded: (flags & SLOT_TABLE_FLAG_INCREMENTAL_PADDED) != 0,
            commit_state,
            generation: r.u64()?,
            image_len: r.u64()?,
            file_stamp: FileStamp {
                dev: r.u64()?,
                ino: r.u64()?,
                len: r.u64()?,
                mtime: r.i64()?,
                mtime_nsec: r.i64()?,
                ctime: r.i64()?,
                ctime_nsec: r.i64()?,
            },
            overflow_at: r.u64()?,
            overflow_cursor: r.u64()?,
            overflow_end: r.u64()?,
            fn_got_at: r.u64()?,
            fn_got_rela_at: r.u64()?,
        };
        let holes_len = usize::try_from(r.u32()?).map_err(|cause| SlotTableCodecError::Integer { cause, what: "free holes count" })?;
        let stubs_len = usize::try_from(r.u32()?).map_err(|cause| SlotTableCodecError::Integer { cause, what: "stub homes count" })?;
        let text_end = text_at.checked_add(text_len).ok_or(SlotTableCodecError::InvalidRange { what: "text" })?;
        if text_end > IMAGE_LIMIT || (has_meta && !platform.is_windows() && text_end > incremental.image_len) {
            return Err(SlotTableCodecError::InvalidRange { what: "text" });
        }
        if text_end > const_at || const_at > data_at || data_at > zero_at || end > IMAGE_LIMIT
            || zero_at.checked_add(zero_len).map_or(true, |after| after > end)
        {
            return Err(SlotTableCodecError::InvalidRange { what: "image regions" });
        }
        let valid_words = |at: u64, count: usize| {
            count == 0 || (at >= const_at && at % 8 == 0
                && at.checked_add(8 * usize_to_u64(count)).map_or(false, |after| after <= data_at))
        };
        if !valid_words(got_at, got_len) || !valid_words(tls_indices_at, tls_len) {
            return Err(SlotTableCodecError::InvalidRange { what: "GOT or TLS index words" });
        }
        if (has_meta && slots_len == 0) || (incremental.incremental_padded && !has_meta) {
            return Err(SlotTableCodecError::InvalidFlags { what: "slot metadata", value: flags });
        }
        if incremental.incremental_padded {
            if incremental.overflow_at < text_at
                || incremental.overflow_at > incremental.overflow_cursor
                || incremental.overflow_cursor > incremental.overflow_end
                || incremental.overflow_end != text_end
                || (incremental.overflow_at | incremental.overflow_cursor | incremental.overflow_end) % 16 != 0
            {
                return Err(SlotTableCodecError::InvalidRange { what: "overflow arena" });
            }
        } else if incremental.overflow_at != 0 || incremental.overflow_cursor != 0
            || incremental.overflow_end != 0 || incremental.fn_got_at != 0
            || incremental.fn_got_rela_at != 0 || holes_len != 0
        {
            return Err(SlotTableCodecError::InvalidRange { what: "compact overflow metadata" });
        }

        let slots_bytes = slots_len.checked_mul(SLOT_ENTRY_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "slots bytes" })?;
        let meta_bytes = if has_meta {
            slots_len.checked_mul(SLOT_META_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "slot_meta bytes" })?
        } else {
            0
        };
        let got_bytes = got_len.checked_mul(GOT_SLOT_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "GOT bytes" })?;
        let data_bytes = data_len.checked_mul(DATA_HOME_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "data bytes" })?;
        let tls_bytes = tls_len.checked_mul(TLS_SYM_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "TLS bytes" })?;
        let holes_bytes = holes_len.checked_mul(FREE_HOLE_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "free holes bytes" })?;
        let stubs_bytes = stubs_len.checked_mul(STUB_HOME_WIRE_LEN).ok_or(SlotTableCodecError::TooLarge { what: "stub homes bytes" })?;
        let expected_payload = SLOT_TABLE_HEADER_LEN
            .checked_add(slots_bytes)
            .and_then(|n| n.checked_add(meta_bytes))
            .and_then(|n| n.checked_add(got_bytes))
            .and_then(|n| n.checked_add(data_bytes))
            .and_then(|n| n.checked_add(tls_bytes))
            .and_then(|n| n.checked_add(holes_bytes))
            .and_then(|n| n.checked_add(stubs_bytes))
            .ok_or(SlotTableCodecError::TooLarge { what: "payload length" })?;

        if payload_len < expected_payload {
            let need = expected_payload
                .checked_add(SLOT_TABLE_CHECKSUM_LEN)
                .ok_or(SlotTableCodecError::TooLarge { what: "total length" })?;
            return Err(SlotTableCodecError::Truncated { need, have: bytes.len() });
        }
        if payload_len > expected_payload {
            return Err(SlotTableCodecError::TrailingBytes { extra: payload_len.saturating_sub(expected_payload) });
        }

        let mut rows = with alloc = alloc {
            SlotRows::guarded(slots_len, if has_meta { slots_len } else { 0 }, got_len, data_len, tls_len)
        };
        let mut prev_slot_sym: Option<Symbol> = None;
        for i in 0..slots_len {
            let symbol = r.symbol()?;
            if prev_slot_sym.map_or(false, |prev| symbol <= prev) {
                return Err(SlotTableCodecError::UnsortedOrDuplicate { table: "slots" });
            }
            prev_slot_sym = Some(symbol);
            let at = r.u64()?;
            let code_len = r.u64()?;
            let slot_cap = r.u64()?;
            let home_at = r.u64()?;
            let home_cap = r.u64()?;
            let got_at = r.u64()?;
            let rela_at = r.u64()?;
            let relro_at = r.u64()?;
            let valid_slot = |at: u64, cap: u64, start: u64, end: u64| {
                at >= start && at.checked_add(cap).map_or(false, |after| after <= end)
            };
            if (relro_at != 0 && (relro_at < const_at || relro_at >= data_at))
                || code_len > slot_cap || (has_meta && slot_cap.max(home_cap) > u64::from(u32::MAX))
                || (at | home_at) % CODE_ALIGN_BYTES != 0
                || (has_meta && !platform.is_x86_64() && (code_len | slot_cap | home_cap) % 4 != 0)
                || !valid_slot(home_at, home_cap, text_at, text_end)
                || !valid_slot(at, slot_cap, text_at, text_end)
            {
                return Err(SlotTableCodecError::InvalidRange { what: "function slot" });
            }
            if incremental.incremental_padded {
                let expected_got = incremental.fn_got_at.checked_add(8 * usize_to_u64(i));
                let expected_rela = if incremental.fn_got_rela_at == 0 {
                    Some(0)
                } else {
                    incremental.fn_got_rela_at.checked_add(24 * usize_to_u64(i))
                };
                if slot_cap < STUB_LEN || home_cap < STUB_LEN
                    || got_at == 0 || Some(got_at) != expected_got || Some(rela_at) != expected_rela
                    || got_at < const_at || got_at % 8 != 0
                    || got_at.checked_add(8).map_or(true, |end| end > incremental.image_len)
                    || (platform.is_linux() && (rela_at == 0 || rela_at.checked_add(24).map_or(true, |end| end > incremental.image_len)))
                    || (!platform.is_linux() && rela_at != 0)
                    || !valid_slot(home_at, home_cap, text_at, incremental.overflow_at)
                    || (at == home_at && slot_cap != home_cap)
                    || (at != home_at && !valid_slot(at, slot_cap, incremental.overflow_at, incremental.overflow_cursor))
                    || (at | slot_cap | home_at | home_cap) % 16 != 0
                {
                    return Err(SlotTableCodecError::InvalidRange { what: "incremental function slot" });
                }
            } else if at != home_at || slot_cap != home_cap || got_at != 0 || rela_at != 0 {
                return Err(SlotTableCodecError::InvalidRange { what: "compact function slot" });
            }
            let entry_flags = r.u8()?;
            let reserved = r.u8()?;
            if (entry_flags & !0b11) != 0 || entry_flags == 0b01 || reserved != 0 {
                return Err(SlotTableCodecError::InvalidFlags {
                    what: "slot entry",
                    value: u32::from(entry_flags) | (u32::from(reserved) << 8),
                });
            }
            let code_digest = r.fixed::<32>()?;
            let abi_hash = r.fixed::<32>()?;
            with alloc = alloc {
                rows.0.slots.push(SlotEntry {
                    symbol,
                    at,
                    code_len,
                    slot_cap,
                    home_at,
                    home_cap,
                    got_at,
                    rela_at,
                    relro_at,
                    folded: (entry_flags & 0b01) != 0,
                    shared_slot: (entry_flags & 0b10) != 0,
                    code_digest,
                    abi_hash,
                });
            }
        }

        if has_meta {
            let mut users = 0u32;
            for i in 0..slots_len {
                let record_digest = r.fixed::<32>()?;
                let unwind_digest = r.fixed::<32>()?;
                let relro_digest = r.fixed::<32>()?;
                let baseline_code_len = r.u64()?;
                if baseline_code_len > rows.0.slots.get(i).ok_or(SlotTableCodecError::InvalidRange { what: "baseline slot" })?.home_cap
                    || (!platform.is_x86_64() && baseline_code_len % 4 != 0)
                {
                    return Err(SlotTableCodecError::InvalidRange { what: "baseline code length" });
                }
                let reloc_count = r.u32()?;
                let meta_flags = r.u8()?;
                let reserved = r.u8()?;
                if (meta_flags & !0b1111) != 0 || reserved != 0 {
                    return Err(SlotTableCodecError::InvalidFlags {
                        what: "slot meta",
                        value: u32::from(meta_flags) | (u32::from(reserved) << 8),
                    });
                }
                users += u32::from(meta_flags & 0b10 != 0);
                with alloc = alloc {
                    rows.0.slot_meta.push(SlotMeta {
                        reloc_count,
                        record_digest,
                        unwind_digest,
                        relro_digest,
                        baseline_code_len,
                        has_lsda: (meta_flags & 0b01) != 0,
                        is_user_fn: (meta_flags & 0b10) != 0,
                        has_unwind: (meta_flags & 0b0100) != 0,
                        has_interior_incoming: (meta_flags & 0b1000) != 0,
                    });
                }
            }
            if users != user_fn_count {
                return Err(SlotTableCodecError::InvalidRange { what: "user function count" });
            }
        }

        with alloc = alloc { rows.0.index_relocs(); }

        let mut prev_got: Option<Symbol> = None;
        for _ in 0..got_len {
            let symbol = r.symbol()?;
            if prev_got.map_or(false, |prev| symbol <= prev) {
                return Err(SlotTableCodecError::UnsortedOrDuplicate { table: "got_imports" });
            }
            prev_got = Some(symbol);
            let weak_byte = r.u8()?;
            let weak = match weak_byte {
                0 => false,
                1 => true,
                other => return Err(SlotTableCodecError::InvalidFlags { what: "GOT weak", value: u32::from(other) }),
            };
            with alloc = alloc { rows.0.got_imports.push(GotSlot { symbol, weak }); }
        }

        let mut prev_target: Option<Target> = None;
        for _ in 0..data_len {
            let space = decode_data_space(r.u8()?)?;
            let symbol = r.symbol()?;
            let target = Target { space, symbol };
            if prev_target.map_or(false, |prev| target <= prev) {
                return Err(SlotTableCodecError::UnsortedOrDuplicate { table: "data_homes" });
            }
            prev_target = Some(target);
            let at = r.u64()?;
            if at < const_at || at > end {
                return Err(SlotTableCodecError::InvalidRange { what: "data home" });
            }
            with alloc = alloc { rows.0.data_homes.push(PlacedData { target, at }); }
        }

        let mut prev_tls: Option<Symbol> = None;
        for _ in 0..tls_len {
            let symbol = r.symbol()?;
            if prev_tls.map_or(false, |prev| symbol <= prev) {
                return Err(SlotTableCodecError::UnsortedOrDuplicate { table: "tls_symbols" });
            }
            prev_tls = Some(symbol);
            with alloc = alloc { rows.0.tls_symbols.push(symbol); }
        }

        with alloc = alloc {
            rows.0.free_holes.reserve_exact(holes_len);
            rows.0.stub_homes.reserve_exact(stubs_len);
        }
        let mut previous_end = None;
        for _ in 0..holes_len {
            let at = r.u64()?;
            let cap = r.u64()?;
            let end = at.checked_add(cap).ok_or(SlotTableCodecError::InvalidRange { what: "free hole" })?;
            if cap == 0 || (at | cap) % 16 != 0
                || at < incremental.overflow_at || end > incremental.overflow_cursor
                || previous_end.map_or(false, |previous| at <= previous)
            {
                return Err(SlotTableCodecError::InvalidRange { what: "free hole" });
            }
            previous_end = Some(end);
            with alloc = alloc { rows.0.free_holes.push(FreeHole { at, cap }); }
        }
        let mut previous_stub = None;
        for _ in 0..stubs_len {
            let symbol = r.symbol()?;
            let at = r.u64()?;
            if previous_stub.map_or(false, |previous| symbol <= previous) {
                return Err(SlotTableCodecError::UnsortedOrDuplicate { table: "stub homes" });
            }
            if at < text_at || at % STUB_LEN != 0 || !at.checked_add(STUB_LEN).map_or(false, |end| end <= text_end)
                || rows.0.got_imports.binary_search_by_key(&symbol, |got| got.symbol).is_err()
            {
                return Err(SlotTableCodecError::InvalidRange { what: "stub home" });
            }
            previous_stub = Some(symbol);
            with alloc = alloc { rows.0.stub_homes.push((symbol, at)); }
        }

        // Validate once at decode, never by scanning the table on the sparse patch path.
        // Only matching, explicitly shared homes may overlap (compact folding).
        with alloc = alloc {
            let mut ranges = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
            for slot in rows.0.slots.iter() {
                if incremental.incremental_padded && (slot.folded || slot.shared_slot) {
                    return Err(SlotTableCodecError::InvalidRange { what: "incremental function home" });
                }
                ranges.push((slot.home_at, slot.home_at + slot.home_cap, slot.shared_slot));
                if slot.at != slot.home_at {
                    ranges.push((slot.at, slot.at + slot.slot_cap, false));
                }
            }
            for hole in rows.0.free_holes.iter() {
                ranges.push((hole.at, hole.at + hole.cap, false));
            }
            for &(_, at) in rows.0.stub_homes.iter() {
                if incremental.incremental_padded && at + STUB_LEN > incremental.overflow_at {
                    return Err(SlotTableCodecError::InvalidRange { what: "incremental stub home" });
                }
                ranges.push((at, at + STUB_LEN, false));
            }
            ranges.sort_unstable();
            if ranges.iter().zip(ranges.iter().skip(1)).any(|(a, b)| a.1 > b.0 && !(a.2 && a == b)) {
                return Err(SlotTableCodecError::InvalidRange { what: "overlapping incremental ranges" });
            }
        }

        Ok(SlotTable {
            text_at,
            text_len,
            const_at,
            data_at,
            zero_at,
            zero_len,
            end,
            entry,
            non_text_digest,
            got_at,
            tls_indices_at,
            inputs_digest,
            uuid_seed,
            binary_uuid,
            user_fn_count,
            bound_imports,
            eh_functions,
            incremental,
            rows,
        })
    }

    /// Deep-copies this [`SlotTable`] into `alloc`.
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> SlotTable<'b> {
        let source = &self.rows.0;
        let mut rows = with alloc = alloc {
            SlotRows::guarded(source.slots.len(), source.slot_meta.len(), source.got_imports.len(), source.data_homes.len(), source.tls_symbols.len())
        };
        with alloc = alloc {
            rows.0.slots.extend_from_slice(source.slots.as_slice());
            rows.0.slot_meta.extend_from_slice(source.slot_meta.as_slice());
            rows.0.reloc_sums.extend_from_slice(source.reloc_sums.as_slice());
            rows.0.got_imports.extend_from_slice(source.got_imports.as_slice());
            rows.0.data_homes.extend_from_slice(source.data_homes.as_slice());
            rows.0.tls_symbols.extend_from_slice(source.tls_symbols.as_slice());
            rows.0.free_holes.extend_from_slice(source.free_holes.as_slice());
            rows.0.stub_homes.extend_from_slice(source.stub_homes.as_slice());
        }
        SlotTable {
            text_at: self.text_at,
            text_len: self.text_len,
            const_at: self.const_at,
            data_at: self.data_at,
            zero_at: self.zero_at,
            zero_len: self.zero_len,
            end: self.end,
            entry: self.entry,
            non_text_digest: self.non_text_digest,
            got_at: self.got_at,
            tls_indices_at: self.tls_indices_at,
            inputs_digest: self.inputs_digest,
            uuid_seed: self.uuid_seed,
            binary_uuid: self.binary_uuid,
            user_fn_count: self.user_fn_count,
            bound_imports: self.bound_imports,
            eh_functions: self.eh_functions,
            incremental: self.incremental,
            rows,
        }
    }

    /// All placed slots, sorted ascending by [`Symbol`].
    pub fn slots(&self) -> &[SlotEntry] {
        self.rows.0.slots.as_slice()
    }

    /// Stamps an explicit caller-computed `abi_hash` onto one slot entry.
    pub fn set_slot_abi_hash(&mut self, symbol: Symbol, abi_hash: [u8; 32]) -> bool {
        let Some(idx) = self.slot_index(symbol) else {
            return false;
        };
        if let Some(slot) = self.rows.0.slots.get_mut(idx) {
            slot.abi_hash = abi_hash;
            true
        } else {
            false
        }
    }

    /// Stamps explicit caller-computed `abi_hash` digests onto matching slot entries.
    pub fn set_abi_hashes(&mut self, abi_hashes: &[(Symbol, [u8; 32])]) {
        for &(symbol, abi_hash) in abi_hashes {
            let _ = self.set_slot_abi_hash(symbol, abi_hash);
        }
    }

    /// Image offset of the local function GOT table, or `0` in compact (non-incremental) builds.
    pub fn fn_got_at(&self) -> u64 {
        self.incremental.fn_got_at
    }

    /// Unslid virtual base address of the executable image (`0x1_0000_0000` on Mach-O ARM64,
    /// `0` on Linux ELF PIE, `0x1_4000_0000` on Windows PE32+).
    pub fn image_base_vaddr(&self) -> u64 {
        match self.incremental.platform {
            Platform::MacosArm64 => crate::macho::BASE,
            Platform::LinuxArm64 | Platform::LinuxX86_64 => 0,
            Platform::WindowsX86_64 | Platform::WindowsArm64 => crate::pe::DEFAULT_EXE_IMAGE_BASE,
        }
    }

    /// Image-relative GOT virtual offset of `entry` (equal to `entry.got_at` in both Mach-O and ELF).
    pub fn got_vm_offset(&self, entry: &SlotEntry) -> u64 {
        entry.got_at
    }

    /// Resolves an image-relative offset (such as `entry.got_at` or `entry.at`) into a runtime
    /// virtual address given the OS ASLR slide (`_dyld_get_image_vmaddr_slide(0)` on macOS,
    /// `dlpi_addr` from `dl_iterate_phdr` on Linux).
    pub fn runtime_vaddr(&self, image_offset: u64, slide: u64) -> u64 {
        self.image_base_vaddr().wrapping_add(slide).wrapping_add(image_offset)
    }

    pub fn platform(&self) -> Platform {
        self.incremental.platform
    }

    pub fn is_incremental_padded(&self) -> bool {
        self.incremental.incremental_padded
    }

    pub fn commit_state(&self) -> PatchCommitState {
        self.incremental.commit_state
    }

    pub fn set_commit_state(&mut self, state: PatchCommitState) {
        self.incremental.commit_state = state;
    }

    pub fn generation(&self) -> u64 {
        self.incremental.generation
    }

    #[must_use]
    pub fn bump_generation(&mut self) -> bool {
        let Some(next) = self.incremental.generation.checked_add(1) else {
            return false;
        };
        self.incremental.generation = next;
        true
    }

    pub fn file_stamp(&self) -> FileStamp {
        self.incremental.file_stamp
    }

    pub fn set_file_stamp(&mut self, stamp: FileStamp) {
        self.incremental.file_stamp = stamp;
    }

    pub fn image_len(&self) -> u64 {
        self.incremental.image_len
    }

    pub fn overflow_range(&self) -> core::ops::Range<u64> {
        self.incremental.overflow_at..self.incremental.overflow_end
    }

    pub fn overflow_remaining(&self) -> u64 {
        let unallocated = self.incremental.overflow_end - self.incremental.overflow_cursor;
        unallocated + self.free_holes().iter().map(|hole| hole.cap).sum::<u64>()
    }

    pub fn free_holes(&self) -> &[FreeHole] {
        self.rows.0.free_holes.as_slice()
    }

    pub fn stub_at(&self, symbol: Symbol) -> Option<u64> {
        self.view().stub_at(symbol)
    }

    pub(crate) fn replace_free_holes(&mut self, holes: impl Iterator<Item = FreeHole>) {
        let alloc = self.rows.1;
        let dest = &mut self.rows.0.free_holes;
        dest.clear();
        with alloc = alloc {
            for hole in holes {
                dest.push(hole);
            }
        }
    }

    /// Allocates a 16-byte aligned slot from the first fitting hole or the unallocated arena tail.
    pub fn alloc_overflow_or_hole(&mut self, need: u64, min_cap: u64) -> Option<(u64, u64)> {
        let cap = pow2_capacity(need, min_cap)?;
        if cap > u64::from(u32::MAX) {
            return None;
        }
        let holes = &mut self.rows.0.free_holes;
        if let Some(i) = holes.iter().position(|hole| hole.cap >= cap) {
            let hole = *holes.get(i)?;
            if hole.cap == cap {
                let _ = holes.remove_shift(i);
            } else {
                *holes.get_mut(i)? = FreeHole { at: hole.at.checked_add(cap)?, cap: hole.cap - cap };
            }
            return Some((hole.at, cap));
        }
        let at = self.incremental.overflow_cursor;
        let end = at.checked_add(cap)?;
        if end > self.incremental.overflow_end {
            return None;
        }
        self.incremental.overflow_cursor = end;
        Some((at, cap))
    }

    /// Returns an active overflow allocation to the sorted hole list and coalesces its neighbors.
    #[must_use]
    pub fn free_relocated_slot(&mut self, at: u64, cap: u64) -> bool {
        let Some(end) = at.checked_add(cap) else { return false };
        if cap == 0 || (at | cap) % 16 != 0
            || at < self.incremental.overflow_at || end > self.incremental.overflow_cursor
        {
            return false;
        }
        let (_, alloc) = &*self.rows;
        let alloc = *alloc;
        let holes = &mut self.rows.0.free_holes;
        let i = holes.partition_point(|hole| hole.at < at);
        let prev = i.checked_sub(1).and_then(|j| holes.get(j)).copied();
        let next = holes.get(i).copied();
        if prev.map_or(false, |hole| hole.at + hole.cap > at) || next.map_or(false, |hole| hole.at < end) {
            return false;
        }
        let left = prev.filter(|hole| hole.at + hole.cap == at);
        let right = next.filter(|hole| hole.at == end);
        let merged = FreeHole {
            at: left.map_or(at, |hole| hole.at),
            cap: cap + left.map_or(0, |hole| hole.cap) + right.map_or(0, |hole| hole.cap),
        };
        match (left, right) {
            (Some(_), neighbor) => {
                let Some(slot) = i.checked_sub(1).and_then(|j| holes.get_mut(j)) else { return false };
                *slot = merged;
                if neighbor.is_some() {
                    let _ = holes.remove_shift(i);
                }
            }
            (None, Some(_)) => {
                let Some(slot) = holes.get_mut(i) else { return false };
                *slot = merged;
            }
            (None, None) => {
                with alloc = alloc { holes.insert_shift(i, merged); }
            }
        }
        true
    }

    pub(crate) fn set_image_metadata(
        &mut self,
        platform: Platform,
        incremental_padded: bool,
        image_len: u64,
        identity: [u8; 16],
        fn_got_rela_at: u64,
    ) -> Result<(), ExportError> {
        let count = usize_to_u64(self.rows.0.slots.len());
        if platform.is_linux() && incremental_padded && count != 0 {
            if fn_got_rela_at == 0 || fn_got_rela_at.checked_add(24 * count).map_or(true, |end| end > image_len) {
                return Err(ExportError::TooLarge { what: "local GOT RELA table", len: fn_got_rela_at });
            }
            for (i, slot) in self.rows.0.slots.iter_mut().enumerate() {
                slot.rela_at = fn_got_rela_at + 24 * usize_to_u64(i);
            }
        }
        self.incremental.platform = platform;
        self.incremental.incremental_padded = incremental_padded;
        self.incremental.image_len = image_len;
        self.incremental.fn_got_rela_at = fn_got_rela_at;
        self.binary_uuid = identity;
        Ok(())
    }

    /// Looks up `symbol`'s index in [`SlotTable::slots`] in `O(log N)`.
    pub fn slot_index(&self, symbol: Symbol) -> Option<usize> {
        self.rows.0.slots.binary_search_by_key(&symbol, |s| s.symbol).ok()
    }

    /// Looks up `symbol`'s baseline slot in `O(log N)`.
    pub fn slot_of(&self, symbol: Symbol) -> Option<&SlotEntry> {
        let idx = self.slot_index(symbol)?;
        self.rows.0.slots.get(idx)
    }

    pub(crate) fn slot_mut(&mut self, idx: usize) -> Option<&mut SlotEntry> {
        self.rows.0.slots.get_mut(idx)
    }

    pub(crate) fn mark_interior_incoming(&mut self, symbol: Symbol) {
        if let Some(idx) = self.slot_index(symbol) {
            if let Some(meta) = self.rows.0.slot_meta.get_mut(idx) {
                meta.has_interior_incoming = true;
            }
        }
    }

    /// Returns `true` iff per-slot [`SlotMeta`] (raw record + unwind digests) was captured.
    pub fn has_full_meta(&self) -> bool {
        self.rows.0.slot_meta.len() == self.rows.0.slots.len() && !self.rows.0.slots.is_empty()
    }

    /// Returns the [`SlotMeta`] corresponding 1:1 with `self.slots()[idx]`.
    pub fn slot_meta(&self, idx: usize) -> Option<&SlotMeta> {
        self.rows.0.slot_meta.get(idx)
    }

    /// Prefix of the logical, symbol-ordered relocation stream. The one-past-last
    /// index gives the total count. No span is truncated to the directory's u32.
    pub(crate) fn reloc_first(&self, mut idx: usize) -> Option<u32> {
        let mut total = 0u64;
        while idx != 0 {
            total += *self.rows.0.reloc_sums.get(idx - 1)?;
            idx &= idx - 1;
        }
        u32::try_from(total).ok()
    }

    /// Looks up a GOT cell's `(image_offset, weak)` for an outside C symbol in `O(log N)`.
    pub fn got_of(&self, symbol: Symbol) -> Option<(u64, bool)> {
        self.view().got_of(symbol)
    }

    /// Looks up a placed static or vtable datum's image offset by `target` in `O(log N)`.
    pub fn data_home(&self, target: Target) -> Option<u64> {
        self.view().data_home(target)
    }

    /// Looks up a thread-local variable's index word image offset in `O(log N)`.
    pub fn tls_index_word_of(&self, symbol: Symbol) -> Option<u64> {
        self.view().tls_index_word_of(symbol)
    }

    /// Digest of all non-function-body `ProgramIn` inputs captured at full export.
    pub fn inputs_digest(&self) -> [u8; 32] {
        self.inputs_digest
    }

    /// Profile seed digest used to compute `LC_UUID` identically to full `write_native_par`.
    pub fn uuid_seed(&self) -> [u8; 32] {
        self.uuid_seed
    }

    /// The matching image's baseline `LC_UUID` or the first 16 bytes of its ELF build ID.
    pub fn binary_uuid(&self) -> [u8; 16] {
        self.binary_uuid
    }

    /// Count of user functions (`tier.is_some()`) placed in the baseline image.
    pub fn user_fn_count(&self) -> u32 {
        self.user_fn_count
    }

    /// Bound C import count reported by `Exported::imports`.
    pub fn bound_imports(&self) -> u32 {
        self.bound_imports
    }

    /// Unwind-covered function count reported by `Exported::panics`.
    pub fn eh_functions(&self) -> u32 {
        self.eh_functions
    }

    /// Returns a `Copy + Sync` borrowed lookup view for parallel relocation workers.
    pub(crate) fn view(&self) -> SlotTableView<'_> {
        SlotTableView {
            slots: self.rows.0.slots.as_slice(),
            got_at: self.got_at,
            got_imports: self.rows.0.got_imports.as_slice(),
            data_homes: self.rows.0.data_homes.as_slice(),
            tls_indices_at: self.tls_indices_at,
            tls_symbols: self.rows.0.tls_symbols.as_slice(),
            stub_homes: self.rows.0.stub_homes.as_slice(),
        }
    }

    /// Updates one patched slot's active length and digests after a successful delta patch.
    pub(crate) fn update_slot(
        &mut self,
        idx: usize,
        new_code_len: u64,
        new_code_digest: [u8; 32],
        new_record_digest: [u8; 32],
        reloc_count: u32,
    ) {
        if let Some(entry) = self.rows.0.slots.get_mut(idx) {
            entry.code_len = new_code_len;
            entry.code_digest = new_code_digest;
        }
        if let Some(meta) = self.rows.0.slot_meta.get_mut(idx) {
            meta.record_digest = new_record_digest;
            let old = core::mem::replace(&mut meta.reloc_count, reloc_count);
            if old != reloc_count {
                let mut i = idx;
                while let Some(sum) = self.rows.0.reloc_sums.get_mut(i) {
                    *sum = *sum - u64::from(old) + u64::from(reloc_count);
                    i |= i + 1;
                }
            }
        }
    }

    /// Updates the stored `LC_UUID` after a successful delta patch refreshes the binary's UUID.
    pub(crate) fn set_binary_uuid(&mut self, uuid: [u8; 16]) {
        self.binary_uuid = uuid;
    }
}

/// One replacement in the output image and the corresponding slice of the patch bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PatchSpan {
    pub file_offset: u64,
    pub data_offset: u32,
    pub data_len: u32,
}

impl PatchSpan {
    pub(crate) fn ranges(self) -> Option<(core::ops::Range<usize>, core::ops::Range<usize>)> {
        let dst = usize::try_from(self.file_offset).ok()?;
        let src = usize::try_from(self.data_offset).ok()?;
        let len = usize::try_from(self.data_len).ok()?;
        if len == 0 {
            return None;
        }
        Some((dst..dst.checked_add(len)?, src..src.checked_add(len)?))
    }
}

#[blaze::linear]
struct PatchBuffers {
    spans: CapVec<PatchSpan>,
    bytes: CapVec<u8>,
}

type PatchBuffersGuard<'a> = LinearGuard<(PatchBuffers, Alloc<'a>), fn((PatchBuffers, Alloc<'a>))>;

impl PatchBuffers {
    fn release(#[blaze::consumes] owned: (Self, Alloc<'_>)) {
        let (Self { spans, bytes }, alloc) = owned;
        with alloc = alloc {
            spans.free();
            bytes.free();
        }
    }
}

/// Disjoint image replacements and the slot table describing the image after applying them.
pub struct PatchBatch<'a> {
    pub(crate) writes: PatchWrites<'a>,
    pub patched_atoms: usize,
    pub relocated_atoms: usize,
    pub rehashed_pages: usize,
    pub updated_slots: SlotTable<'a>,
    pub link_times: ExportLinkTimes,
}

impl PatchBatch<'_> {
    pub fn spans(&self) -> &[PatchSpan] {
        self.writes.spans()
    }

    pub fn bytes(&self) -> &[u8] {
        self.writes.bytes()
    }
}

pub(crate) struct PatchWrites<'a> {
    buffers: PatchBuffersGuard<'a>,
}

struct PatchIter<'a> {
    spans: core::slice::Iter<'a, PatchSpan>,
    bytes: &'a [u8],
}

impl<'a> Iterator for PatchIter<'a> {
    type Item = (u64, &'a [u8]);

    fn next(&mut self) -> Option<Self::Item> {
        let span = self.spans.next()?;
        let (_, source) = span.ranges()?;
        Some((span.file_offset, self.bytes.get(source)?))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.spans.size_hint()
    }
}

// append_span publishes only complete, checked ranges into the private buffer.
impl ExactSizeIterator for PatchIter<'_> {}

impl<'a> PatchWrites<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> Self {
        let buffers = PatchBuffers { spans: CapVec::new(), bytes: CapVec::new() };
        let release: fn((PatchBuffers, Alloc<'a>)) = PatchBuffers::release;
        Self {
            buffers: LinearGuard::new((buffers, alloc), release),
        }
    }

    pub fn spans(&self) -> &[PatchSpan] {
        self.buffers.0.spans.as_slice()
    }

    pub fn bytes(&self) -> &[u8] {
        self.buffers.0.bytes.as_slice()
    }

    /// Only append_span creates these spans. It checks both endpoints against
    /// the staging buffer before publishing them, and sorting preserves the ranges.
    pub(crate) fn iter(&self) -> impl ExactSizeIterator<Item = (u64, &[u8])> + '_ {
        PatchIter { spans: self.spans().iter(), bytes: self.bytes() }
    }

    pub(crate) fn buffers_mut(&mut self) -> (&mut CapVec<PatchSpan>, &mut CapVec<u8>) {
        let buffers = &mut self.buffers.0;
        (&mut buffers.spans, &mut buffers.bytes)
    }
}

pub enum IncrementalPatchResult<'a> {
    Patched(PatchBatch<'a>),
    RequiresFullLink(crate::export::DeltaRefusal),
}

/// Applies a planned patch only after validating every destination and source span.
pub fn apply_patch_batch_to_slice(image: &mut [u8], batch: &PatchBatch<'_>) -> Result<(), ExportError> {
    apply_patch_writes(image, &batch.writes, batch.updated_slots.image_len())
}

pub(crate) fn apply_patch_writes(image: &mut [u8], batch: &PatchWrites<'_>, expected_len: u64) -> Result<(), ExportError> {
    let image_len = usize_to_u64(image.len());
    if image_len != expected_len {
        return Err(ExportError::Remeasured {
            what: "incremental patch image",
            measured: expected_len,
            written: image_len,
        });
    }
    let mut previous_end = 0;
    for &span in batch.spans() {
        let error = ExportError::TooLarge { what: "incremental patch span", len: span.file_offset };
        let (dst, src) = span.ranges().ok_or(error)?;
        if dst.start < previous_end || dst.end > image.len() || src.end > batch.bytes().len() {
            return Err(error);
        }
        previous_end = dst.end;
    }
    for &span in batch.spans() {
        let error = ExportError::TooLarge { what: "incremental patch span", len: span.file_offset };
        let (dst, src) = span.ranges().ok_or(error)?;
        // Both ranges have exactly span.data_len bytes by construction.
        image.get_mut(dst).ok_or(error)?.copy_from_slice(batch.bytes().get(src).ok_or(error)?);
    }
    Ok(())
}

/// One changed function slot ready to be written into `__TEXT,__text` by the Mach-O delta patcher.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PatchedSlot {
    pub symbol: Symbol,
    /// Exact file/image offset in `__TEXT,__text`.
    pub file_offset: u64,
    /// New function's active code byte length (excluding any trailing ARM64 `NOP` padding).
    pub code_len: u64,
    /// Aligned slot capacity in the baseline image.
    pub slot_cap: u64,
    bytes_offset: u32,
    bytes_len: u32,
}

/// Verified delta patch plan over an existing Mach-O image's `__TEXT,__text` section.
///
/// Every patch is guaranteed to fit inside its baseline aligned slot, have ARM64 4-byte
/// alignment, pad shrunk trailing bytes with ARM64 `NOP` (`0xD503_201F`), and leave all other
/// sections, fixups, unwind tables, and symbol addresses untouched.
#[blaze::linear]
pub struct DeltaPlan<'a> {
    pub text_at: u64,
    pub text_len: u64,
    patches: CapVec<PatchedSlot>,
    patch_bytes: CapVec<u8>,
    allocator_scope: core::marker::PhantomData<Alloc<'a>>,
}

impl<'a> DeltaPlan<'a> {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { patches, patch_bytes, .. } = self;
        patches.free();
        patch_bytes.free();
    }

    /// Number of changed function slots to overwrite.
    pub fn patches_len(&self) -> usize {
        self.patches.len()
    }

    /// `true` iff zero function bytes changed relative to the baseline [`SlotTable`].
    pub fn is_empty(&self) -> bool {
        self.patches.is_empty()
    }

    /// Returns the `idx`-th [`PatchedSlot`] together with the exact bytes to write at
    /// `slot.file_offset`.
    pub fn patch(&self, idx: usize) -> Option<(PatchedSlot, &[u8])> {
        let slot = *self.patches.get(idx)?;
        let start = usize::try_from(slot.bytes_offset).ok()?;
        let len = usize::try_from(slot.bytes_len).ok()?;
        let end = start.checked_add(len)?;
        let bytes = self.patch_bytes.get(start..end)?;
        Some((slot, bytes))
    }

    /// Compares a newly laid-out [`Laid`] against the baseline [`SlotTable`], returning a
    /// verified [`DeltaPlan`] containing ONLY changed functions, or an explicit
    /// [`PatchSkipReason`] requiring a full link (Rule 3).
    pub fn plan_from_laid(
        prev: &SlotTable<'_>,
        next: &Laid<'_, '_>,
        next_aux_digest: [u8; 32],
        alloc: Alloc<'a>,
    ) -> Result<DeltaPlan<'a>, PatchSkipReason> {
        // 1. Verify exact function set and check whether any function outgrew its baseline slot
        //    BEFORE checking aggregate `text_len` so growth reports `FunctionGrewPastSlot`.
        if next.veneers != 0 {
            // Body-only deltas cannot replace island instructions.
            return Err(PatchSkipReason::RelocLayoutChanged);
        }
        if next.placed.len() != prev.slots().len() {
            return Err(PatchSkipReason::FunctionSetChanged);
        }
        for p in next.placed.iter() {
            let Some(prev_slot) = prev.slot_of(p.symbol) else {
                return Err(PatchSkipReason::FunctionSetChanged);
            };
            if p.len > prev_slot.slot_cap {
                return Err(PatchSkipReason::FunctionGrewPastSlot {
                    symbol: p.symbol,
                    need: p.len,
                    have: prev_slot.slot_cap,
                });
            }
        }

        // 2. Verify `__TEXT,__text` geometry and non-text region/symtab/EH digest match exactly.
        let next_text_len = u64::try_from(next.text.len())
            .map_err(|cause| PatchSkipReason::Integer { what: "next text length", cause })?;
        if next.text_at != prev.text_at || next_text_len != prev.text_len {
            return Err(PatchSkipReason::TextOffsetMismatch);
        }
        if next.const_at != prev.const_at
            || next.data_at != prev.data_at
            || next.zero_at != prev.zero_at
            || next.zero_len != prev.zero_len
            || next.end != prev.end
            || next.entry != prev.entry
        {
            return Err(PatchSkipReason::DataOrSymtabChanged);
        }
        if hash_non_text_laid(next, next_aux_digest) != prev.non_text_digest {
            return Err(PatchSkipReason::DataOrSymtabChanged);
        }

        // 3. Collect every changed function slot, verifying address stability, exclusive ownership
        //    (not folded onto another symbol), and ARM64 4-byte instruction alignment.
        let mut patches = LinearGuard::new(CapVec::<PatchedSlot>::new(), move |values| values.drop_with(alloc));
        let mut patch_bytes = LinearGuard::new(CapVec::<u8>::new(), move |values| values.drop_with(alloc));
        let nop_le = NOP.to_le_bytes();

        for p in next.placed.iter() {
            let Some(prev_slot) = prev.slot_of(p.symbol) else {
                return Err(PatchSkipReason::FunctionSetChanged);
            };
            if p.at != prev_slot.at {
                return Err(PatchSkipReason::RelocLayoutChanged);
            }
            let Some(rel_u64) = p.at.checked_sub(next.text_at) else {
                return Err(PatchSkipReason::TextOffsetMismatch);
            };
            let (Ok(rel), Ok(len_usize)) = (usize::try_from(rel_u64), usize::try_from(p.len)) else {
                return Err(PatchSkipReason::TextOffsetMismatch);
            };
            let Some(end_usize) = rel.checked_add(len_usize) else {
                return Err(PatchSkipReason::TextOffsetMismatch);
            };
            let Some(new_code) = next.text.get(rel..end_usize) else {
                return Err(PatchSkipReason::TextOffsetMismatch);
            };
            if p.len == prev_slot.code_len && hash_fn_code(new_code) == prev_slot.code_digest {
                continue;
            }
            if prev_slot.shared_slot {
                return Err(PatchSkipReason::RelocLayoutChanged);
            }
            if p.len % 4 != 0 || prev_slot.code_len % 4 != 0 {
                return Err(PatchSkipReason::RelocLayoutChanged);
            }
            let write_len = p.len.max(prev_slot.code_len);
            if write_len > prev_slot.slot_cap {
                return Err(PatchSkipReason::FunctionGrewPastSlot {
                    symbol: p.symbol,
                    need: write_len,
                    have: prev_slot.slot_cap,
                });
            }
            let bytes_offset = u32::try_from(patch_bytes.len())
                .map_err(|cause| PatchSkipReason::Integer { what: "patch byte offset", cause })?;
            let bytes_len = u32::try_from(write_len)
                .map_err(|cause| PatchSkipReason::Integer { what: "patch byte length", cause })?;
            with alloc = alloc {
                patch_bytes.extend_from_slice(new_code);
                let pad_bytes = write_len.saturating_sub(p.len);
                for _ in 0..(pad_bytes / 4) {
                    patch_bytes.extend_from_slice(&nop_le);
                }
                patches.push(PatchedSlot {
                    symbol: p.symbol,
                    file_offset: prev_slot.at,
                    code_len: p.len,
                    slot_cap: prev_slot.slot_cap,
                    bytes_offset,
                    bytes_len,
                });
            }
        }

        patches.sort_unstable_by_key(|p| p.file_offset);
        for win in patches.as_slice().windows(2) {
            if let [a, b] = win {
                if a.file_offset == b.file_offset {
                    return Err(PatchSkipReason::RelocLayoutChanged);
                }
            }
        }

        Ok(Self::from_parts(prev.text_at, prev.text_len, LinearGuard::dismiss(patches), LinearGuard::dismiss(patch_bytes)))
    }

    /// Relocates ONLY `changed` `bzcode10` [`Member`] records directly into their fixed baseline
    /// slots in `prev` without re-laying out the rest of the program (`O(|changed|)`), padding any
    /// shrunk trailing bytes in a slot with ARM64 `NOP` (`0xD503_201F`) and verifying every
    /// relocation target resolves cleanly against the baseline image.
    pub fn plan_changed_members(
        prev: &SlotTable<'_>,
        changed: &[Member<'_>],
        resolve_target: impl Fn(Target) -> Option<u64>,
        resolve_got: impl Fn(Symbol) -> Option<u64>,
        resolve_tls_index: impl Fn(Symbol) -> Option<u64>,
        alloc: Alloc<'a>,
    ) -> Result<DeltaPlan<'a>, PatchSkipReason> {
        let patches = with alloc = alloc { CapVec::<PatchedSlot>::with_capacity(changed.len()) };
        let mut patches = LinearGuard::new(patches, move |values| values.drop_with(alloc));
        let mut patch_bytes = LinearGuard::new(CapVec::<u8>::new(), move |values| values.drop_with(alloc));

        for m in changed.iter() {
            let Some(prev_slot) = prev.slot_of(m.symbol) else {
                return Err(PatchSkipReason::FunctionSetChanged);
            };
            if prev_slot.shared_slot || !m.record.relro().is_empty() || m.record.words() != 0 {
                return Err(PatchSkipReason::RelocLayoutChanged);
            }
            let raw_code = m.record.code();
            let new_len = u64::try_from(raw_code.len())
                .map_err(|cause| PatchSkipReason::Integer { what: "new code length", cause })?;
            if new_len > prev_slot.slot_cap {
                return Err(PatchSkipReason::FunctionGrewPastSlot {
                    symbol: m.symbol,
                    need: new_len,
                    have: prev_slot.slot_cap,
                });
            }
            if new_len % 4 != 0 || prev_slot.code_len % 4 != 0 {
                return Err(PatchSkipReason::RelocLayoutChanged);
            }
            let write_len = new_len.max(prev_slot.code_len);
            if write_len > prev_slot.slot_cap {
                return Err(PatchSkipReason::FunctionGrewPastSlot {
                    symbol: m.symbol,
                    need: write_len,
                    have: prev_slot.slot_cap,
                });
            }
            let write_usize = usize::try_from(write_len)
                .map_err(|cause| PatchSkipReason::Integer { what: "slot write length", cause })?;
            let relocated = with alloc = alloc { CapVec::from_elem(0u8, write_usize) };
            let mut relocated = LinearGuard::new(relocated, move |values| values.drop_with(alloc));
            let code_digest = relocate_a64_record_in_slot(
                m.symbol,
                m.record,
                prev_slot.at,
                relocated.as_mut_slice(),
                |sym| prev.slot_of(sym).map(|slot| slot.at),
                &resolve_target,
                |sym| resolve_got(sym).map(|word| (word, false)),
                &resolve_tls_index,
            )
            .map_err(PatchSkipReason::Relocation)?;

            if new_len == prev_slot.code_len && code_digest == prev_slot.code_digest {
                continue;
            }
            let bytes_offset = u32::try_from(patch_bytes.len())
                .map_err(|cause| PatchSkipReason::Integer { what: "patch byte offset", cause })?;
            let bytes_len = u32::try_from(relocated.len())
                .map_err(|cause| PatchSkipReason::Integer { what: "patch byte length", cause })?;
            with alloc = alloc {
                patch_bytes.extend_from_slice(relocated.as_slice());
                patches.push(PatchedSlot {
                    symbol: m.symbol,
                    file_offset: prev_slot.at,
                    code_len: new_len,
                    slot_cap: prev_slot.slot_cap,
                    bytes_offset,
                    bytes_len,
                });
            }
        }

        patches.sort_unstable_by_key(|p| p.file_offset);
        for win in patches.as_slice().windows(2) {
            if let [a, b] = win {
                if a.file_offset == b.file_offset {
                    return Err(PatchSkipReason::RelocLayoutChanged);
                }
            }
        }

        Ok(Self::from_parts(prev.text_at, prev.text_len, LinearGuard::dismiss(patches), LinearGuard::dismiss(patch_bytes)))
    }

    /// Constructs a [`DeltaPlan`] from pre-validated, pre-relocated slots and their packed bytes.
    pub(crate) fn from_parts(
        text_at: u64,
        text_len: u64,
        #[blaze::consumes] patches: CapVec<PatchedSlot>,
        #[blaze::consumes] patch_bytes: CapVec<u8>,
    ) -> DeltaPlan<'a> {
        DeltaPlan { text_at, text_len, patches, patch_bytes, allocator_scope: core::marker::PhantomData }
    }
}

/// `Copy + Sync` borrowed lookup view over a [`SlotTable`] for parallel relocation workers.
#[derive(Clone, Copy)]
pub(crate) struct SlotTableView<'a> {
    slots: &'a [SlotEntry],
    got_at: u64,
    got_imports: &'a [GotSlot],
    data_homes: &'a [PlacedData],
    tls_indices_at: u64,
    tls_symbols: &'a [Symbol],
    stub_homes: &'a [(Symbol, u64)],
}

impl SlotTableView<'_> {
    pub(crate) fn slot_of(&self, symbol: Symbol) -> Option<&SlotEntry> {
        let idx = self.slots.binary_search_by_key(&symbol, |s| s.symbol).ok()?;
        self.slots.get(idx)
    }

    pub(crate) fn got_of(&self, symbol: Symbol) -> Option<(u64, bool)> {
        let idx = self.got_imports.binary_search_by_key(&symbol, |g| g.symbol).ok()?;
        let got = self.got_imports.get(idx)?;
        let idx_u64 = u64::try_from(idx).ok()?;
        let off = self.got_at.checked_add(idx_u64.checked_mul(8)?)?;
        Some((off, got.weak))
    }

    pub(crate) fn data_home(&self, target: Target) -> Option<u64> {
        let idx = self.data_homes.binary_search_by_key(&target, |p| p.target).ok()?;
        self.data_homes.get(idx).map(|p| p.at)
    }

    pub(crate) fn tls_index_word_of(&self, symbol: Symbol) -> Option<u64> {
        if self.tls_symbols.is_empty() {
            return None;
        }
        let idx = self.tls_symbols.binary_search(&symbol).ok()?;
        let idx_u64 = u64::try_from(idx).ok()?;
        self.tls_indices_at.checked_add(idx_u64.checked_mul(8)?)
    }

    pub(crate) fn stub_at(&self, symbol: Symbol) -> Option<u64> {
        let i = self.stub_homes.binary_search_by_key(&symbol, |&(symbol, _)| symbol).ok()?;
        self.stub_homes.get(i).map(|&(_, at)| at)
    }
}

/// Specific relocation refusal returned by [`relocate_delta_slot_bytes`] so
/// `export_records_par_macho_delta` can emit exact [`crate::DeltaRefusal`] variants.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeltaSlotRelocError {
    RelroSite,
    FunctionMissing { symbol: Symbol },
    ImportChanged { symbol: Symbol },
    DataMissing { target: Target },
    TlsMissing { symbol: Symbol },
    Encoding(ExportError),
    BadInstructionOrSite,
}

/// Single home for ARM64 `bzcode10` in-slot delta relocation (shared by
/// [`DeltaPlan::plan_changed_members`] and [`relocate_delta_slot_bytes`], Rule 30): copies
/// `record.code()` into `dst`, pads trailing bytes with ARM64 `NOP`, applies all ARM64
/// relocations (`Branch26`, `Page21`, `PageOff12`, `GotPage21`, `GotPageOff12`) and loop poll
/// NOP-ing in place, and returns the BLAKE3 digest of the active relocated code slice.
fn relocate_a64_record_in_slot(
    symbol: Symbol,
    record: RecordView<'_>,
    at_home: u64,
    dst: &mut [u8],
    resolve_fn: impl Fn(Symbol) -> Option<u64>,
    resolve_data: impl Fn(Target) -> Option<u64>,
    resolve_got: impl Fn(Symbol) -> Option<(u64, bool)>,
    resolve_tls_index: impl Fn(Symbol) -> Option<u64>,
) -> Result<[u8; 32], DeltaSlotRelocError> {
    let raw_code = record.code();
    if record.is_x86_64() || 1u64.checked_shl(u32::from(record.code_align())).map_or(true, |align| at_home % align != 0)
        || at_home.checked_add(usize_to_u64(raw_code.len())).is_none()
    {
        return Err(DeltaSlotRelocError::BadInstructionOrSite);
    }
    let Some(code_dst) = dst.get_mut(..raw_code.len()) else {
        return Err(DeltaSlotRelocError::BadInstructionOrSite);
    };
    code_dst.copy_from_slice(raw_code);
    let nop_le = NOP.to_le_bytes();
    if let Some(pad_dst) = dst.get_mut(raw_code.len()..) {
        if pad_dst.len() % 4 != 0 {
            return Err(DeltaSlotRelocError::BadInstructionOrSite);
        }
        for chunk in pad_dst.chunks_exact_mut(4) {
            chunk.copy_from_slice(&nop_le);
        }
    }

    let resolve_in_image = |t: Target| -> Result<u64, DeltaSlotRelocError> {
        match t.space {
            Space::Func => resolve_fn(t.symbol).ok_or(DeltaSlotRelocError::FunctionMissing { symbol: t.symbol }),
            Space::Static | Space::Vtable => resolve_data(t).ok_or(DeltaSlotRelocError::DataMissing { target: t }),
            Space::Tls | Space::Outside | Space::WeakOutside => Err(DeltaSlotRelocError::BadInstructionOrSite),
        }
    };

    let resolve_address = |reloc: Reloc| -> Result<u64, DeltaSlotRelocError> {
        let base = match reloc.target {
            OWN_CODE => at_home,
            OWN_RELRO => return Err(DeltaSlotRelocError::RelroSite),
            index => {
                let Some(t) = named(&record, index) else {
                    return Err(DeltaSlotRelocError::BadInstructionOrSite);
                };
                resolve_in_image(t)?
            }
        };
        base.checked_add_signed(reloc.addend).ok_or(DeltaSlotRelocError::BadInstructionOrSite)
    };

    for k in 0..record.relocs() {
        let reloc = record.reloc(k);
        if reloc.kind == RelocKind::Abs64 || reloc.in_relro {
            return Err(DeltaSlotRelocError::RelroSite);
        }
        if in_poll(&record, reloc.at) {
            continue;
        }
        let x = u64::from(reloc.at);
        let pc = at_home + x;
        match reloc.kind {
            RelocKind::Branch26 => {
                let inst = expect(dst, x, B_OR_BL, symbol, "b or bl")
                    .map_err(ExportError::Patch).map_err(DeltaSlotRelocError::Encoding)?;
                let to = match named(&record, reloc.target) {
                    None if reloc.target == OWN_RELRO => return Err(DeltaSlotRelocError::RelroSite),
                    None => resolve_address(reloc)?,
                    Some(t) => match t.space {
                        Space::Func => resolve_address(reloc)?,
                        Space::Outside | Space::WeakOutside => {
                            // Direct branch to a C import requires a PLT stub in `__text`.
                            return Err(DeltaSlotRelocError::ImportChanged { symbol: t.symbol });
                        }
                        Space::Static | Space::Vtable | Space::Tls => return Err(DeltaSlotRelocError::BadInstructionOrSite),
                    },
                };
                let patched = branch(inst, pc, to, symbol)
                    .map_err(DeltaSlotRelocError::Encoding)?;
                write32(dst, x, patched);
            }
            RelocKind::Page21 => {
                let inst = expect(dst, x, ADRP, symbol, "adrp")
                    .map_err(ExportError::Patch).map_err(DeltaSlotRelocError::Encoding)?;
                let to = resolve_address(reloc)?;
                let patched = adrp(inst, pc, to, symbol)
                    .map_err(ExportError::Patch).map_err(DeltaSlotRelocError::Encoding)?;
                write32(dst, x, patched);
            }
            RelocKind::PageOff12 { scale } => {
                let inst = read32(dst, x);
                let to = resolve_address(reloc)?;
                let patched = page_offset(inst, scale, to, u64::from(reloc.at), symbol)
                    .map_err(ExportError::Place).map_err(DeltaSlotRelocError::Encoding)?;
                write32(dst, x, patched);
            }
            RelocKind::GotPage21 => {
                let inst = expect(dst, x, ADRP, symbol, "adrp")
                    .map_err(ExportError::Patch).map_err(DeltaSlotRelocError::Encoding)?;
                let Some(t) = named(&record, reloc.target) else {
                    return Err(DeltaSlotRelocError::BadInstructionOrSite);
                };
                let triple = call_triple(&record, k);
                let to = match t.space {
                    Space::Outside | Space::WeakOutside => {
                        let Some((word, was_weak)) = resolve_got(t.symbol) else {
                            return Err(DeltaSlotRelocError::ImportChanged { symbol: t.symbol });
                        };
                        if was_weak && t.space == Space::Outside {
                            return Err(DeltaSlotRelocError::ImportChanged { symbol: t.symbol });
                        }
                        word
                    }
                    Space::Tls => {
                        if triple {
                            return Err(DeltaSlotRelocError::BadInstructionOrSite);
                        }
                        let Some(word) = resolve_tls_index(t.symbol) else {
                            return Err(DeltaSlotRelocError::TlsMissing { symbol: t.symbol });
                        };
                        word
                    }
                    Space::Func if triple => {
                        let to = resolve_in_image(t)?;
                        if branch_in_reach(pc + 8, to) {
                            write32(dst, x, NOP);
                        } else {
                            let enc_adrp = adrp(inst, pc, to, symbol)
                                .map_err(ExportError::Patch).map_err(DeltaSlotRelocError::Encoding)?;
                            write32(dst, x, enc_adrp);
                        }
                        continue;
                    }
                    Space::Static | Space::Vtable if triple => {
                        return Err(DeltaSlotRelocError::BadInstructionOrSite);
                    }
                    Space::Func | Space::Static | Space::Vtable => resolve_in_image(t)?,
                };
                let enc_adrp = adrp(inst, pc, to, symbol)
                    .map_err(ExportError::Patch).map_err(DeltaSlotRelocError::Encoding)?;
                write32(dst, x, enc_adrp);
            }
            RelocKind::GotPageOff12 => {
                let inst = expect(dst, x, LDR64, symbol, "ldr")
                    .map_err(ExportError::Patch).map_err(DeltaSlotRelocError::Encoding)?;
                let Some(t) = named(&record, reloc.target) else {
                    return Err(DeltaSlotRelocError::BadInstructionOrSite);
                };
                let is_call = calls(raw_code, reloc.at);
                match t.space {
                    Space::Outside | Space::WeakOutside => {
                        let Some((word, was_weak)) = resolve_got(t.symbol) else {
                            return Err(DeltaSlotRelocError::ImportChanged { symbol: t.symbol });
                        };
                        if was_weak && t.space == Space::Outside {
                            return Err(DeltaSlotRelocError::ImportChanged { symbol: t.symbol });
                        }
                        if word % 8 != 0 {
                            return Err(DeltaSlotRelocError::BadInstructionOrSite);
                        }
                        write32(dst, x, ldr_lo12(inst, word));
                    }
                    Space::Tls => {
                        if is_call {
                            return Err(DeltaSlotRelocError::BadInstructionOrSite);
                        }
                        let Some(word) = resolve_tls_index(t.symbol) else {
                            return Err(DeltaSlotRelocError::TlsMissing { symbol: t.symbol });
                        };
                        if word % 8 != 0 {
                            return Err(DeltaSlotRelocError::BadInstructionOrSite);
                        }
                        write32(dst, x, ldr_lo12(inst, word));
                    }
                    Space::Func | Space::Static | Space::Vtable => {
                        let to = resolve_in_image(t)?;
                        match is_call {
                            true if t.space == Space::Func => {
                                expect(dst, x.saturating_add(4), BLR, symbol, "blr")
                                    .map_err(ExportError::Patch).map_err(DeltaSlotRelocError::Encoding)?;
                                if let Ok(branch_word) = branch(a64::BL.1, pc + 4, to, symbol) {
                                    write32(dst, x, NOP);
                                    write32(dst, x.saturating_add(4), branch_word);
                                } else {
                                    write32(dst, x, add_lo12(inst, to));
                                }
                            }
                            true => return Err(DeltaSlotRelocError::BadInstructionOrSite),
                            false => write32(dst, x, add_lo12(inst, to)),
                        }
                    }
                }
            }
            RelocKind::Pc32 | RelocKind::GotPc32 | RelocKind::Abs64 => {
                return Err(DeltaSlotRelocError::BadInstructionOrSite);
            }
        }
    }

    for p in 0..record.polls() {
        let px = u64::from(record.poll(p).at);
        expect(dst, px, ADRP_X16_FORM, symbol, "adrp x16")
            .map_err(ExportError::Patch).map_err(DeltaSlotRelocError::Encoding)?;
        expect(dst, px.saturating_add(4), LDR_XZR_X16_FORM, symbol, "ldr xzr, [x16]")
            .map_err(ExportError::Patch).map_err(DeltaSlotRelocError::Encoding)?;
        write32(dst, px, NOP);
        write32(dst, px.saturating_add(4), NOP);
    }

    let Some(active_code) = dst.get(..raw_code.len()) else {
        return Err(DeltaSlotRelocError::BadInstructionOrSite);
    };
    Ok(hash_fn_code(active_code))
}

/// Copies `record.code()` into `dst` (which must have length `write_len >= record.code().len()`,
/// 4-byte aligned), pads `record.code().len()..write_len` with ARM64 `NOP` (`0xD503_201F`), and
/// applies every ARM64 `bzcode10` relocation and poll NOP-ing against `prev` (`SlotTableView`).
pub(crate) fn relocate_delta_slot_bytes(
    prev: SlotTableView<'_>,
    symbol: Symbol,
    record: RecordView<'_>,
    at_home: u64,
    dst: &mut [u8],
) -> Result<[u8; 32], DeltaSlotRelocError> {
    relocate_a64_record_in_slot(
        symbol,
        record,
        at_home,
        dst,
        |sym| prev.slot_of(sym).map(|slot| slot.at),
        |target| prev.data_home(target),
        |sym| prev.got_of(sym),
        |sym| prev.tls_index_word_of(sym),
    )
}

impl PatchedSlot {
    pub(crate) fn new(
        symbol: Symbol,
        file_offset: u64,
        code_len: u64,
        slot_cap: u64,
        bytes_offset: u32,
        bytes_len: u32,
    ) -> PatchedSlot {
        PatchedSlot { symbol, file_offset, code_len, slot_cap, bytes_offset, bytes_len }
    }
}

#[cfg(test)]
mod bolt_tests {
    use blaze_code::record::{Space, Symbol, Target, Word};
    use blaze_own::{Alloc, DropWith, LinearGuard};
    use blaze_tier::record::{
        BasicDeclares, Emitted, RecordBytes, Reloc, RelocKind, declare, encoded,
        read as read_v2, seal,
    };

    use super::{Member, lay_out};
    use crate::macho::PAGE as APPLE_PAGE_BYTES;
    use crate::input::{Profile, Tier};
    use crate::{TestResult, elf, macho};

    use blaze_code::a64::{self, BLR_X16, LDP_FP_LR, MOV_FP_SP, NOP, RET, Reg, STP_FP_LR};

    const ADRP_X16: u32 = 0x9000_0010;
    const LDR_X16: u32 = 0xF940_0210;
    const ADRP_X0: u32 = 0x9000_0000;
    const LDR_X0: u32 = 0xF940_0000;
    const BRK_1: u32 = a64::brk(1);

    #[test]
    fn layout_limits_reject_invalid_rounding_before_allocation() {
        assert_eq!(super::table_cap(0), Ok(0));
        assert_eq!(super::table_cap(5), Ok(16));
        assert!(super::table_cap(usize::MAX).is_err());
        assert!(super::table_cap(usize::MAX / 2).is_err());
        assert!(super::image_end(0, 1, 0).is_err());
        assert!(super::image_end(0, 1, 3).is_err());
        assert!(super::image_end(u64::MAX, 0, 16).is_err());
        assert!(super::image_end(super::IMAGE_LIMIT, 1, 16).is_err());
    }

    #[test]
    fn arm64_stub_and_branch_require_aligned_addresses() {
        let symbol = sym("stub");
        let cause = a64::OutOfReach { what: "b/bl (128 MiB)", from: 1, to: 5 };
        let error = crate::ExportError::Patch(blaze_code::image::ImageError::A64Reach { symbol, cause });
        assert_eq!(super::branch(a64::BL.1, 1, 5, symbol), Err(error));
        assert_eq!(error.relocation_range(), Some((symbol, cause.from, cause.what)));
        assert_eq!(
            crate::RelinkRequired::from(crate::DeltaRefusal::Relocation { symbol, error }),
            crate::RelinkRequired::RelocationOutOfRange { error },
        );
        let mut stub = [0u8; 12];
        assert!(super::emit_got_stub(&mut stub, 0, 0, 9, symbol, false).is_err());
        assert_eq!(stub, [0; 12]);
        assert!(super::emit_got_stub(&mut stub, 0, 0, 16, symbol, false).is_ok());
    }

    fn sym(name: &str) -> Symbol {
        Symbol::of_name(name)
    }

    fn func(name: &str) -> Target {
        Target { space: Space::Func, symbol: sym(name) }
    }

    fn mov_w0(imm: u16) -> u32 {
        a64::movz_w(Reg::new(0), imm, 0)
    }

    /// Builds a distinct sealed `bzcode10` record with direct calls, code loads, relro function
    /// pointer words, optional noreturn `brk` trap epilogue, and `NOP` padding to `target_bytes`.
    fn make_fn<'a>(
        name: &'static str,
        tag: u16,
        calls: &[&str],
        loads: &[&str],
        relro_refs: &[&str],
        trap_stub: bool,
        target_bytes: usize,
    ) -> TestResult<(&'static str, RecordBytes<'a>)> using alloc: Alloc<'a> {
        let mut r = Emitted::new_in(alloc);
        let push_inst = |record: &mut Emitted<'_>, inst: u32| {
            with alloc = alloc { record.code.extend_from_slice(&inst.to_le_bytes()); }
        };
        push_inst(&mut r, STP_FP_LR);
        push_inst(&mut r, MOV_FP_SP);
        push_inst(&mut r, mov_w0(tag));
        for &callee in calls {
            let at = u32::try_from(r.code.len())?;
            push_inst(&mut r, ADRP_X16);
            push_inst(&mut r, LDR_X16);
            push_inst(&mut r, BLR_X16);
            let target = r.target(func(callee));
            r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
            r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
        }
        for &loaded in loads {
            let at = u32::try_from(r.code.len())?;
            push_inst(&mut r, ADRP_X0);
            push_inst(&mut r, LDR_X0);
            let target = r.target(func(loaded));
            r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
            r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
        }
        let epilogue_bytes = if trap_stub { 4 } else { 8 };
        while r.code.len() + epilogue_bytes < target_bytes {
            push_inst(&mut r, NOP);
        }
        if trap_stub {
            push_inst(&mut r, BRK_1);
        } else {
            push_inst(&mut r, LDP_FP_LR);
            push_inst(&mut r, RET);
        }
        if !relro_refs.is_empty() {
            r.relro.resize(relro_refs.len() * 8, 0);
            for (k, &name) in relro_refs.iter().enumerate() {
                let target = r.target(func(name));
                r.words.push(Word { at: u32::try_from(k * 8)?, target, addend: 0 });
            }
        }
        declare(&mut r, &BasicDeclares)?;
        Ok((name, encoded(&seal(r)?, alloc)))
    }

    #[test]
    fn windows_arm64_tls_template_preserves_alignment_indices_and_rebases() -> TestResult {
        use crate::input::{Data, DataPlace, DataWord, Platform};
        use super::{FixTo, InitPlan, TlsPlan};

        let alloc = blaze_own::testing::heap().alloc();
        let (_, code) = with alloc = alloc { make_fn("entry", 1, &[], &[], &[], false, 0)? };
        let entry = sym("entry");
        let members = [Member { symbol: entry, record: read_v2(code.as_slice())?, tier: Some(Tier::Fast) }];
        let descriptor = blaze_code::tls::windows_descriptor();
        let tls = Some(TlsPlan { descriptor, initial_root: 0 });
        let init = InitPlan { platform: Platform::WindowsArm64, ..InitPlan::default() };
        let zero = Data {
            target: Target { space: Space::Tls, symbol: Symbol([1; 32]) },
            bytes: &[], align: 1, words: &[], outside: &[], place: DataPlace::Zeroed { len: 3 },
        };
        let words = [DataWord { at: 0, target: Some(func("entry")), addend: 0 }];
        let value = Data {
            target: Target { space: Space::Tls, symbol: Symbol([2; 32]) },
            bytes: &[0, 0, 0, 0, 0, 0, 0, 0, 42], align: 16, words: &words, outside: &[], place: DataPlace::Writable,
        };
        let data = [value, zero];
        let laid = with alloc = alloc {
            super::lay_out_with_tls_par(
                &members, &data, entry, None, crate::pe::plan_for(), 0, tls, init,
                false, &super::SequentialExportRunner, &mut super::ExportLinkTimes::default(),
            )?
        };
        let rebase = |at| -> TestResult<u64> {
            match laid.fixups.iter().find(|f| f.at == at).ok_or("missing TLS fixup")?.to {
                FixTo::Rebase { target } => Ok(target),
                FixTo::Bind { .. } => Err("expected an image-relative pointer".into()),
            }
        };
        let key = laid.data_home(Target { space: Space::Static, symbol: descriptor }).ok_or("missing TLS descriptor")?;
        let directory = key + 16;
        let start = rebase(directory)?;
        let end = rebase(directory + 8)?;
        assert_eq!(rebase(directory + 16)?, key);
        let dir = usize::try_from(directory - laid.data_at)?;
        assert_eq!(&laid.data[dir + 24..dir + 36], &[0; 12]);
        assert_eq!(&laid.data[dir + 36..dir + 40], &0x0050_0000u32.to_le_bytes());
        assert_eq!(start % 16, 0);
        assert_eq!(end - start, 25);
        assert_eq!(rebase(start + 16)?, laid.entry);
        let rows = usize::try_from(rebase(key + 8)? - laid.const_at)?;
        assert_eq!(&laid.konst[rows..rows + 8], &0u64.to_le_bytes());
        assert_eq!(&laid.konst[rows + 8..rows + 16], &16u64.to_le_bytes());
        let offset = usize::try_from(start - laid.data_at)?;
        assert_eq!(&laid.data[offset..offset + 16], &[0; 16]);
        assert_eq!(laid.data[offset + 24], 42);
        with alloc = alloc { laid.free(); }

        let aligned = [Data { align: 8192, ..value }, zero];
        let laid = with alloc = alloc {
            super::lay_out_with_tls_par(
                &members, &aligned, entry, None, crate::pe::plan_for(), 0, tls, init,
                false, &super::SequentialExportRunner, &mut super::ExportLinkTimes::default(),
            )?
        };
        let key = laid.data_home(Target { space: Space::Static, symbol: descriptor }).ok_or("missing TLS descriptor")?;
        let dir = usize::try_from(key + 16 - laid.data_at)?;
        assert_eq!(&laid.data[dir + 36..dir + 40], &0x00e0_0000u32.to_le_bytes());
        let start = match laid.fixups.iter().find(|f| f.at == key + 16).ok_or("missing TLS template")?.to {
            FixTo::Rebase { target } => target,
            FixTo::Bind { .. } => panic!("expected a rebased template"),
        };
        assert_eq!(start % 8192, 0);
        assert!(laid.fixups.iter().any(|f| f.at == start + 8192));
        let offset = usize::try_from(start - laid.data_at)?;
        assert_eq!(laid.data[offset + 8192 + 8], 42);
        with alloc = alloc { laid.free(); }

        let invalid = [Data { align: 16384, ..value }];
        let result = with alloc = alloc {
            super::lay_out_with_tls_par(
                &members, &invalid, entry, None, crate::pe::plan_for(), 0, tls, init,
                false, &super::SequentialExportRunner, &mut super::ExportLinkTimes::default(),
            )
        };
        match result {
            Err(super::ExportError::DataAlign { align: 16384, .. }) => {}
            Err(error) => panic!("unexpected Windows TLS error {error}"),
            Ok(laid) => {
                with alloc = alloc { laid.free(); }
                panic!("accepted Windows TLS alignment greater than 8192");
            }
        }
        Ok(())
    }

    type SynthGraph<'a> = [(&'static str, RecordBytes<'a>); 20];

    /// Builds a 20-function synthetic call graph:
    /// - `entry` (128 B): calls `cold_panic_0` FIRST, then `hot_loop`.
    /// - 6 hot functions (`hot_loop`, `hot_a..hot_e`, 1_536 B each -> 9 KiB total <= 16 KB page):
    ///   `hot_loop` calls `cold_panic_1` FIRST, references 4 cold vtable fns in relro, then calls
    ///   `hot_a` (3x), `hot_b` (3x), `hot_c` (2x); `hot_a` calls `cold_panic_2` FIRST then `hot_d`
    ///   (3x); `hot_b` calls `hot_e` (2x).
    /// - 3 noreturn panic trap stubs (`cold_panic_0`, `cold_panic_1`, `cold_panic_2`) calling
    ///   `cold_fmt_0 -> cold_fmt_1 -> cold_fmt_2`, `cold_err_0 -> cold_err_1`, and `cold_err_2`
    ///   (16 KiB per cold chain, scattering naive DFS hot functions across 3 distinct 16 KB pages).
    /// - 4 relro/vtable-only cold functions (`cold_vtable_0..3`, 4_096 B each).
    fn synth_20_graph<'a>() -> TestResult<SynthGraph<'a>> using alloc: Alloc<'a> {
        // Interleave hot and cold definitions in the input slice.
        Ok([
            make_fn("entry", 1, &["cold_panic_0", "hot_loop"], &[], &[], false, 128)?,
            make_fn("cold_panic_0", 2, &["cold_fmt_0"], &[], &[], true, 4_096)?,
            make_fn("cold_fmt_0", 3, &["cold_fmt_1"], &[], &[], false, 4_096)?,
            make_fn("cold_vtable_0", 4, &[], &[], &[], false, 4_096)?,
            make_fn(
                "hot_loop",
                5,
                &["cold_panic_1", "hot_a", "hot_a", "hot_a", "hot_b", "hot_b", "hot_b", "hot_c", "hot_c"],
                &[],
                &["cold_vtable_0", "cold_vtable_1", "cold_vtable_2", "cold_vtable_3"],
                false,
                1_536,
            )?,
            make_fn("cold_fmt_1", 6, &["cold_fmt_2"], &[], &[], false, 4_096)?,
            make_fn("cold_vtable_1", 7, &[], &[], &[], false, 4_096)?,
            make_fn("hot_a", 8, &["cold_panic_2", "hot_d", "hot_d", "hot_d"], &[], &[], false, 1_536)?,
            make_fn("cold_fmt_2", 9, &[], &[], &[], false, 4_096)?,
            make_fn("cold_panic_1", 10, &["cold_err_0"], &[], &[], true, 4_096)?,
            make_fn("cold_vtable_2", 11, &[], &[], &[], false, 4_096)?,
            make_fn("hot_b", 12, &["hot_e", "hot_e"], &[], &[], false, 1_536)?,
            make_fn("cold_err_0", 13, &["cold_err_1"], &[], &[], false, 6_144)?,
            make_fn("cold_vtable_3", 14, &[], &[], &[], false, 4_096)?,
            make_fn("hot_c", 15, &[], &[], &[], false, 1_536)?,
            make_fn("cold_err_1", 16, &[], &[], &[], false, 6_144)?,
            make_fn("hot_d", 17, &[], &[], &[], false, 1_536)?,
            make_fn("cold_panic_2", 18, &["cold_err_2"], &[], &[], true, 8_192)?,
            make_fn("cold_err_2", 19, &[], &[], &[], false, 8_192)?,
            make_fn("hot_e", 20, &[], &[], &[], false, 1_536)?,
        ])
    }

    fn members_of<'r>(graph: &'r SynthGraph<'_>, perm: &[usize; 20]) -> TestResult<[Member<'r>; 20]> {
        let member = |i: usize| -> TestResult<Member<'r>> {
            let (name, record) = graph.get(i).ok_or("invalid graph permutation")?;
            Ok(Member {
                symbol: sym(name),
                record: read_v2(record.as_slice())?,
                tier: Some(Tier::Fast),
            })
        };
        let [first, rest @ ..] = perm;
        let mut members = [member(*first)?; 20];
        for (slot, &i) in members.iter_mut().skip(1).zip(rest) {
            *slot = member(i)?;
        }
        Ok(members)
    }

    /// Naive DFS walk from `entry` (pre-BOLT baseline) to measure how many 16 KB pages the hot
    /// call graph would span without 16 KB page packing.
    fn naive_dfs_pages(members: &[Member<'_>], entry: Symbol, hot_syms: &[Symbol], text_at: u64) -> TestResult<usize> using alloc: Alloc<'_> {
        let n = members.len();
        let find = |s: Symbol| members.iter().position(|m| m.symbol == s);
        let mut visited = LinearGuard::new(super::CapVec::from_elem(false, n), move |v| v.drop_with(alloc));
        let mut order = LinearGuard::new(super::CapVec::with_capacity(n), move |v| v.drop_with(alloc));
        let mut stack = LinearGuard::new(super::CapVec::new(), move |v| v.drop_with(alloc));
        let entry_idx = find(entry).ok_or("missing entry")?;
        for root in core::iter::once(entry_idx).chain(0..n) {
            if visited[root] {
                continue;
            }
            stack.push(root);
            while let Some(i) = stack.pop() {
                if visited[i] {
                    continue;
                }
                visited[i] = true;
                order.push(i);
                let r = members[i].record;
                for w in (0..r.words()).rev() {
                    let word = r.word(w);
                    if word.target != super::OWN_CODE && word.target != super::OWN_RELRO {
                        let t = r.target(usize::try_from(word.target)?);
                        if t.space == Space::Func {
                            if let Some(j) = find(t.symbol).filter(|&j| !visited[j]) {
                                stack.push(j);
                            }
                        }
                    }
                }
                for k in (0..r.relocs()).rev() {
                    let reloc = r.reloc(k);
                    if let Some(t) = super::named(&r, reloc.target).filter(|t| t.space == Space::Func) {
                        if let Some(j) = find(t.symbol).filter(|&j| !visited[j]) {
                            stack.push(j);
                        }
                    }
                }
            }
        }
        let mut cur = text_at;
        let mut pages = LinearGuard::new(super::CapVec::new(), move |v| v.drop_with(alloc));
        for &i in order.iter() {
            cur = super::image_end(cur, 0, 16)?;
            let start = cur;
            let len = u64::try_from(members[i].record.code().len())?;
            let end = start + len.saturating_sub(1);
            if hot_syms.contains(&members[i].symbol) {
                for pg in (start / APPLE_PAGE_BYTES)..=(end / APPLE_PAGE_BYTES) {
                    if !pages.contains(&pg) {
                        pages.push(pg);
                    }
                }
            }
            cur = start + len;
        }
        Ok(pages.len())
    }

    fn hot_pages_of(placed: &[super::Placed], hot_syms: &[Symbol]) -> usize using alloc: Alloc<'_> {
        let mut pages = super::CapVec::new();
        for p in placed {
            if hot_syms.contains(&p.symbol) {
                let end = p.at + p.len.saturating_sub(1);
                for pg in (p.at / APPLE_PAGE_BYTES)..=(end / APPLE_PAGE_BYTES) {
                    if !pages.contains(&pg) {
                        pages.push(pg);
                    }
                }
            }
        }
        let count = pages.len();
        pages.free();
        count
    }

    #[test]
    fn flat_pic_honors_a_complete_order_even_when_the_callee_is_first() -> TestResult {
        let alloc = blaze_own::testing::heap().alloc();
        let graph = with alloc = alloc { synth_20_graph() }?;
        let members = members_of(&graph, &core::array::from_fn(|i| i))?;
        let hot: [Symbol; 20] = core::array::from_fn(|i| members[19 - i].symbol);
        let profile = Profile { digest: [0; 32], hot: &hot };
        let plan = super::Plan {
            page: crate::flat_pic::FLAT_PIC_PAGE,
            text_at: crate::flat_pic::ENTRY_STUB_LEN,
            const_head: 0,
        };
        // Flat-PIC uses a 4 KiB page on both architectures. Pass the explicit
        // AArch64 selection just as export_flat_pic does.
        let mut times = crate::par::ExportLinkTimes::default();
        let laid = with alloc = alloc {
            super::lay_out_with_tls_par(
                &members, &[], sym("entry"), Some(profile), plan, 0, None,
                super::InitPlan::default(), false, &super::SequentialExportRunner, &mut times,
            )?
        };
        assert_eq!(laid.placed.len(), hot.len());
        for (placed, &symbol) in laid.placed.iter().zip(hot.iter()) {
            assert_eq!(placed.symbol, symbol);
        }
        assert_eq!(laid.entry, laid.placed[19].at);
        with alloc = alloc { laid.free(); }
        Ok(())
    }

    #[test]
    fn exttsp_preserves_entry_member_indices_and_relaxed_calls() -> TestResult {
        let alloc = blaze_own::testing::heap().alloc();
        let graph = with alloc = alloc { synth_20_graph() }?;
        let members = members_of(&graph, &core::array::from_fn(|i| 19 - i))?;
        let hot = [sym("hot_loop"), sym("hot_a"), sym("hot_loop"), sym("missing")];
        let profile = Profile { digest: [0x37; 32], hot: &hot };
        for plan in [macho::plan(), elf::plan()] {
            let laid = LinearGuard::new(lay_out(&members, &[], sym("entry"), Some(profile), plan, 0, alloc)?, move |v| { with alloc = alloc { v.free(); } });
            let again = LinearGuard::new(lay_out(&members, &[], sym("entry"), Some(profile), plan, 0, alloc)?, move |v| { with alloc = alloc { v.free(); } });
            assert_eq!(laid.placed.as_slice(), again.placed.as_slice());
            assert_eq!(laid.text.as_slice(), again.text.as_slice());
            assert_eq!(laid.placed.len(), members.len());
            assert_eq!(laid.placed_member.len(), members.len());
            let home = |s| laid.placed.iter().find(|p| p.symbol == s).map(|p| p.at).ok_or("missing placed symbol");
            assert_eq!(laid.entry, home(sym("entry"))?);
            assert_eq!(laid.placed[0].symbol, hot[0]);
            assert_eq!(laid.placed[1].symbol, hot[1]);
            // The first hot function calls a trap and has four relro references.
            // Traverse the trap's exclusive callees before the relro targets.
            let cold = ["cold_panic_1", "cold_err_0", "cold_err_1", "cold_vtable_0"];
            for (i, &name) in cold.iter().enumerate() {
                assert_eq!(laid.placed[7 + i].symbol, sym(name));
            }
            let end = home(hot[1])? + laid.placed[1].len;
            assert_eq!(home(hot[0])? + laid.placed[0].len, home(hot[1])?);
            assert!(end < 2 * 1024 * 1024);
            assert!(laid.placed.iter().skip(2).all(|p| p.at >= end));
            let mut seen = [false; 20];
            for (placed, &index) in laid.placed.iter().zip(laid.placed_member.iter()) {
                let i = super::to_idx(index);
                assert!(!seen[i]);
                seen[i] = true;
                assert_eq!(placed.symbol, members[i].symbol);
                assert_eq!(placed.at % 16, 0);
                // make_fn emits one GOT pair per call. Relaxation changes
                // the BLR at the second relocation + 4 into a direct BL.
                let record = members[i].record;
                for k in 0..record.relocs() {
                    let reloc = record.reloc(k);
                    if reloc.kind == RelocKind::GotPageOff12 && super::calls(record.code(), reloc.at) {
                        let pc = placed.at + u64::from(reloc.at) + 4;
                        let target = record.target(super::to_idx(reloc.target));
                        let word = a64::read32(&laid.text, pc - laid.text_at);
                        assert_eq!(a64::bl_target(word, pc), Some(home(target.symbol)?));
                    }
                }
            }
            assert!(seen.iter().all(|&present| present));
        }
        Ok(())
    }

    #[test]
    fn bolt_order_is_deterministic_across_input_permutations() -> TestResult {
        let alloc = blaze_own::testing::heap().alloc();
        let graph = with alloc = alloc { synth_20_graph() }?;
        let id_perm: [usize; 20] = core::array::from_fn(|i| i);
        let rev_perm: [usize; 20] = core::array::from_fn(|i| 19 - i);
        let rot_perm: [usize; 20] = core::array::from_fn(|i| (i * 7 + 3) % 20);
        let hot = [sym("hot_loop"), sym("hot_a"), sym("hot_b"), sym("hot_c"), sym("hot_d"), sym("hot_e")];
        let profile = Profile { digest: [0x42; 32], hot: &hot };

        for prof in [None, Some(profile)] {
            let m0 = members_of(&graph, &id_perm)?;
            let m1 = members_of(&graph, &rev_perm)?;
            let m2 = members_of(&graph, &rot_perm)?;
            let l0 = LinearGuard::new(lay_out(&m0, &[], sym("entry"), prof, macho::plan(), 0, alloc)?, move |v| { with alloc = alloc { v.free(); } });
            let l1 = LinearGuard::new(lay_out(&m1, &[], sym("entry"), prof, macho::plan(), 0, alloc)?, move |v| { with alloc = alloc { v.free(); } });
            let l2 = LinearGuard::new(lay_out(&m2, &[], sym("entry"), prof, macho::plan(), 0, alloc)?, move |v| { with alloc = alloc { v.free(); } });
            assert_eq!(l0.placed.as_slice(), l1.placed.as_slice(), "reversed input permutation must yield identical placement");
            assert_eq!(l0.placed.as_slice(), l2.placed.as_slice(), "rotated input permutation must yield identical placement");
            assert_eq!(l0.text.as_slice(), l1.text.as_slice(), "reversed input permutation must yield identical text bytes");
            assert_eq!(l0.text.as_slice(), l2.text.as_slice(), "rotated input permutation must yield identical text bytes");
            assert_eq!(l0.konst.as_slice(), l1.konst.as_slice());
            assert_eq!(l0.fixups.as_slice(), l2.fixups.as_slice());
        }
        Ok(())
    }

    #[test]
    fn bolt_packs_hot_call_graph_into_fewer_16kb_pages_and_sinks_cold_tail() -> TestResult {
        let alloc = blaze_own::testing::heap().alloc();
        let graph = with alloc = alloc { synth_20_graph() }?;
        let perm: [usize; 20] = core::array::from_fn(|i| i);
        let members = members_of(&graph, &perm)?;
        let plan = macho::plan();

        let hot_syms = [sym("hot_loop"), sym("hot_a"), sym("hot_b"), sym("hot_c"), sym("hot_d"), sym("hot_e")];
        let cold_syms = [
            sym("cold_panic_0"),
            sym("cold_fmt_0"),
            sym("cold_fmt_1"),
            sym("cold_fmt_2"),
            sym("cold_panic_1"),
            sym("cold_err_0"),
            sym("cold_err_1"),
            sym("cold_panic_2"),
            sym("cold_err_2"),
            sym("cold_vtable_0"),
            sym("cold_vtable_1"),
            sym("cold_vtable_2"),
            sym("cold_vtable_3"),
        ];

        let baseline_pages = with alloc = alloc { naive_dfs_pages(&members, sym("entry"), &hot_syms, plan.text_at) }?;
        assert!(baseline_pages >= 3, "naive DFS scatters hot call graph across >= 3 16KB pages (got {baseline_pages})");

        let profile = Profile { digest: [0x99; 32], hot: &hot_syms };
        for prof in [None, Some(profile)] {
            let laid = LinearGuard::new(lay_out(&members, &[], sym("entry"), prof, plan, 0, alloc)?, move |v| { with alloc = alloc { v.free(); } });
            assert_eq!(laid.placed.len(), 20);
            let packed_pages = with alloc = alloc { hot_pages_of(&laid.placed, &hot_syms) };
            assert_eq!(packed_pages, 1, "BOLT 16KB packing must fit all 6 hot functions onto 1 single 16KB page");
            assert!(
                packed_pages < baseline_pages,
                "BOLT packing ({packed_pages} pages) must strictly beat naive DFS ({baseline_pages} pages)"
            );

            // Every hot function ends strictly before every cold function begins.
            let max_hot_end = laid
                .placed
                .iter()
                .filter(|p| hot_syms.contains(&p.symbol))
                .map(|p| p.at + p.len)
                .max()
                .ok_or("missing hot functions")?;
            let min_cold_start = laid
                .placed
                .iter()
                .filter(|p| cold_syms.contains(&p.symbol))
                .map(|p| p.at)
                .min()
                .ok_or("missing cold functions")?;
            assert!(
                max_hot_end <= min_cold_start,
                "every cold function ({min_cold_start:#x}) must sink to the cold tail after all hot functions ({max_hot_end:#x})"
            );
        }
        Ok(())
    }

    #[test]
    fn bolt_layout_is_byte_identical_across_serial_and_parallel_runners() -> TestResult {
        let alloc = blaze_own::testing::heap().alloc();
        let graph = with alloc = alloc { synth_20_graph() }?;
        let perm: [usize; 20] = core::array::from_fn(|i| i);
        let members = members_of(&graph, &perm)?;

        let hot = [sym("hot_loop"), sym("hot_a"), sym("hot_b"), sym("hot_c"), sym("hot_d"), sym("hot_e")];
        let profile = Profile { digest: [0xAB; 32], hot: &hot };

        for plan in [macho::plan(), elf::plan()] {
            for prof in [None, Some(profile)] {
                let laid_seq = LinearGuard::new(lay_out(&members, &[], sym("entry"), prof, plan, 0, alloc)?, move |v| { with alloc = alloc { v.free(); } });
                let mut times = crate::par::ExportLinkTimes::default();
                let runner = crate::tests::ThreadExportRunner::new_forced(4);
                let laid_par = with alloc = alloc {
                    super::lay_out_with_tls_par(
                        &members,
                        &[],
                        sym("entry"),
                        prof,
                        plan,
                        0,
                        None,
                        super::InitPlan::default(),
                        false,
                        &runner,
                        &mut times,
                    )?
                };
                assert_eq!(laid_seq.placed.as_slice(), laid_par.placed.as_slice());
                assert_eq!(laid_seq.text.as_slice(), laid_par.text.as_slice());
                assert_eq!(laid_seq.konst.as_slice(), laid_par.konst.as_slice());
                assert_eq!(laid_seq.data.as_slice(), laid_par.data.as_slice());
                assert_eq!(laid_seq.fixups.as_slice(), laid_par.fixups.as_slice());
                assert_eq!(laid_seq.entry, laid_par.entry);
                assert_eq!(laid_seq.const_at, laid_par.const_at);
                assert_eq!(laid_seq.data_at, laid_par.data_at);
                assert_eq!(laid_seq.end, laid_par.end);
                with alloc = alloc {
                    laid_par.free();
                }
            }
        }
        Ok(())
    }
}
