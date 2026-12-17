//! The program's native library in the launcher (port27/tempo-run/NATIVE.md 3.4, 3.6, 3.7;
//! piece W8): the C, C++ and assembly a program's build scripts compiled, laid out as one shared
//! library record (W7 makes it, W4 writes it), loaded by the launcher before the entry runs.
//!
//! The parent sends `Down::Native { library, words }` once, first, before any `Declare` of the
//! entry. Then, in this order:
//!
//! 1. every pair's slot is stubbed ([`crate::run_mode::Memory::stub`]): its entry thunk exists
//!    and leads to its stub, so C may call it before its body is placed;
//! 2. the record is opened (`dlopen(<store>/<64 hex>, RTLD_NOW | RTLD_LOCAL)`): dyld or ld.so
//!    maps it, binds its imports by flat lookup among the libraries it loads, and runs only
//!    those libraries' initializers (the image's own are in `__blaze_inits`, not
//!    `__mod_init_func`);
//! 3. the descriptor `__blaze_native_v1` is read and checked ([`Descriptor`], tag `BNL2`);
//! 4. word `i` gets the entry thunk of `words[i]`'s slot, then each pointer row's cell gets the
//!    entry thunk of its word's slot: a function has one address, its slot's thunk, whether code
//!    takes it or C data holds it (the coordinator's ruling, 2026-11-16: rule 4, a data pointer
//!    and a code pointer to one function compare equal);
//! 5. the first thread, after the entry is numbered and before it is called, runs the init list
//!    in order ([`run_inits`]): initializers before `main`, as an executable has them.
//!
//! From then on a C name a code record calls or reads is bound by [`bind`] through the handle
//! (`dlsym(handle, name)`: the image, then the libraries it loaded), never `RTLD_DEFAULT`: a name
//! resolves against the program's declared libraries, not against what the launcher process
//! happened to load. A C name before the library is loaded is [`RunModeError::NoNativeLibrary`].
//!
//! Two parts, as run mode has them: the sans-IO part ([`NativeLoad`], [`bind`],
//! [`record_path`], the [`Natives`] seam), tested with a fake (tests/native_lib.rs, no dylib),
//! and the driver ([`DlNatives`], [`run_inits`]), which only performs the effects.
//!
//! macOS private APIs (rule 45): none. `dlopen`, `dlsym`, `dlerror` are POSIX; `_NSGetArgc`,
//! `_NSGetArgv`, `_NSGetEnviron` are declared in the SDK's public `<crt_externs.h>` (the test
//! `ns_get_args_exist` still checks they answer, since this file leans on them).

use core::ffi::c_void;
use core::fmt;

use blaze_code::record::Symbol as CodeSymbol;
use blaze_launch::wire::RecordId;
use blaze_native::descriptor::DescriptorError;
use blaze_run::SlotId;
#[cfg(unix)]
use blaze_sys::posix::thread as dyld;
#[cfg(target_os = "macos")]
use blaze_sys::posix::thread::RtldFlags;

use crate::run_mode::{CName, Memory, RunModeError};

/// The descriptor's form has one home, blaze-native's descriptor.rs (BNL2: words, pointer rows,
/// the names table; BNL1 refused by its tag, never read beside it).
pub use blaze_native::descriptor::{Descriptor, LEN as DESCRIPTOR_LEN, MAGIC, MAGIC_BNL1, POINTER_ROW_LEN, PointerRow};
/// The descriptor's name as `dlsym` takes it (it adds Mach-O's leading `_` itself).
pub const DESCRIPTOR_NAME: &core::ffi::CStr = c"__blaze_native_v1";
/// The longest path a record's file has, its NUL included.
pub const PATH_MOST: usize = 1024;
/// The longest C name bound, its NUL included.
pub const NAME_MOST: usize = 512;
/// The longest `dlerror` text kept for the driver's message.
const SAID_MOST: usize = 512;

/// Why the native library could not be loaded, naming the record and the rule (NATIVE.md 3.7).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NativeError {
    /// `dlopen` refused the record; its `dlerror` text is [`DlNatives::said`], printed by the
    /// driver beside this, not kept here.
    Open { record: RecordId },
    /// The store's folder with the record's name is `len` bytes, past [`PATH_MOST`].
    Path { record: RecordId, len: usize },
    /// The image exports no `__blaze_native_v1`: not a native library record.
    NoDescriptor { record: RecordId },
    /// The descriptor's tag is `got`, neither BNL2 nor BNL1.
    Magic { record: RecordId, got: u32 },
    /// The descriptor is BNL1, made before C data could hold a Rust function's address: an old
    /// record, rebuilt, never read (rule 26).
    Old { record: RecordId, tag: u32 },
    /// The image has `image` words; the parent declared `declared` (word i is pair i).
    Words { record: RecordId, image: u32, declared: u32 },
    /// Pointer row `row` names word `word`, past the image's `words`.
    PointerWord { record: RecordId, row: u32, word: u32, words: u32 },
    /// Pointer row `row`'s reserved field is not zero: written by another form than this
    /// reader's.
    Reserved { record: RecordId, row: u32 },
    /// An image-relative range wraps, is null, is misaligned or aliases another table.
    Range { record: RecordId, what: &'static str, base: u64, offset: u64, len: u64 },
    /// The parent sent a second `Native` (this one naming `record`): a run has one library.
    Twice { record: RecordId },
    /// The parent sent no `Native` within `bound_ms` of the launcher's start, or ended first:
    /// the entry cannot run before the library's initializers (NATIVE.md 3.7).
    NotSent { bound_ms: u64 },
    /// Init cell `index` of `record` holds address 0: nothing to call, and calling it would
    /// fault at 0.
    NullInit { record: RecordId, index: u32 },
    /// `dlopen` refused `record` because `symbol`, an import of its C, is defined by none of
    /// the libraries it loads (`RTLD_NOW` binds every import at the load; [`open_refused`]).
    Unresolved { record: RecordId, symbol: CName },
    /// `dlopen` refused `record` for another reason: `said` is dlerror's words after the path,
    /// whole (rule 19: dyld's "tried: '<path>' (missing code signature in <uuid> '<path>'), ..."
    /// names the cause only past its first hundred bytes).
    Refused { record: RecordId, said: Said },
}

/// The loader's words, kept whole up to [`SAID_MOST`] bytes (a C name's [`CName::MOST`] cut
/// dyld's refusal to its path): a longer text is cut at a character boundary and printed with
/// `...`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Said {
    bytes: [u8; SAID_MOST],
    len: u16,
    cut: bool,
}

impl Said {
    /// `text`'s first [`SAID_MOST`] bytes, cut back to a character boundary.
    pub fn new(text: &str) -> Said {
        let mut len = text.len().min(SAID_MOST);
        while !text.is_char_boundary(len) {
            len -= 1;
        }
        let mut bytes = [0u8; SAID_MOST];
        const { assert!(SAID_MOST <= blaze_own::blaze_int::Cast::<u16, usize>::widen(u16::MAX)) };
        let mut copied = 0u16;
        for (dst, &src) in bytes.iter_mut().zip(text.as_bytes()).take(len) {
            *dst = src;
            copied += 1;
        }
        Said { bytes, len: copied, cut: len < text.len() }
    }
}

impl fmt::Display for Said {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // The bytes are a prefix of a `&str` cut at a character boundary (`Said::new`).
        let text = core::str::from_utf8(self.bytes.get(..usize::from(self.len)).ok_or(fmt::Error)?).map_err(|_| fmt::Error)?;
        write!(f, "`{text}{}`", if self.cut { "..." } else { "" })
    }
}

/// The typed refusal of a `dlopen` of `record` from dyld's (or ld.so's) `said` text: the name
/// dyld could not bind when it says one (macOS: "symbol not found in flat namespace '_x'" or
/// "Symbol not found: _x"; glibc: "undefined symbol: x"), else its words after the path.
pub fn open_refused(record: RecordId, said: &str) -> NativeError {
    for (lead, end) in [("symbol not found in flat namespace '", '\''), ("Symbol not found: ", '\n'), ("undefined symbol: ", ' ')] {
        if let Some((_, rest)) = said.split_once(lead) {
            let name = rest.split(end).next().unwrap_or(rest).trim_end_matches(['\'', ')', ' ', '\n']);
            return NativeError::Unresolved { record, symbol: CName::new(name) };
        }
    }
    let words = said.split_once("): ").map_or(said, |(_, words)| words);
    NativeError::Refused { record, said: Said::new(words) }
}

impl fmt::Display for NativeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let hex = |f: &mut fmt::Formatter<'_>, record: &RecordId| -> fmt::Result { fmt::Display::fmt(&blaze_hex::Hex(&record.0[..6]), f) };
        match self {
            NativeError::Open { record } => {
                f.write_str("the native library record ")?;
                hex(f, record)?;
                f.write_str(" did not load (`dlopen`, NATIVE.md 3.7)")
            }
            NativeError::Path { record, len } => {
                f.write_str("the native library record ")?;
                hex(f, record)?;
                write!(f, "'s file path is {len} bytes, longer than the {PATH_MOST} a path holds here")
            }
            NativeError::NoDescriptor { record } => {
                f.write_str("the native library record ")?;
                hex(f, record)?;
                f.write_str(" exports no `__blaze_native_v1` (NATIVE.md 3.4)")
            }
            NativeError::Magic { record, got } => {
                f.write_str("the native library record ")?;
                hex(f, record)?;
                write!(f, "'s descriptor has tag {got:#010x}, not BNL2 (NATIVE.md 3.4)")
            }
            NativeError::Old { record, tag } => {
                f.write_str("the native library record ")?;
                hex(f, record)?;
                write!(f, " has the old descriptor {tag:#010x} (BNL1, no pointer list): an old record, rebuilt (rule 26)")
            }
            NativeError::Words { record, image, declared } => {
                f.write_str("the native library record ")?;
                hex(f, record)?;
                write!(f, " has {image} Rust words; the parent declared {declared} (NATIVE.md 3.7)")
            }
            NativeError::PointerWord { record, row, word, words } => {
                f.write_str("the native library record ")?;
                hex(f, record)?;
                write!(f, "'s pointer row {row} names word {word} of {words} (NATIVE.md 3.4)")
            }
            NativeError::Reserved { record, row } => {
                f.write_str("the native library record ")?;
                hex(f, record)?;
                write!(f, "'s pointer row {row} has a non-zero reserved field (blaze-native descriptor.rs, BNL2)")
            }
            NativeError::Range { record, what, base, offset, len } => {
                f.write_str("the native library record ")?;
                hex(f, record)?;
                write!(f, " has an invalid {what} range at {base:#x} + {offset:#x} ({len} bytes)")
            }
            NativeError::Twice { record } => {
                f.write_str("the parent sent a second native library, ")?;
                hex(f, record)?;
                f.write_str(": a run has one (NATIVE.md 3.7)")
            }
            NativeError::NotSent { bound_ms } => write!(
                f,
                "the parent sent no native library within {bound_ms} ms: the entry cannot run before its initializers (NATIVE.md 3.7, rule 18)"
            ),
            NativeError::NullInit { record, index } => {
                f.write_str("the native library record ")?;
                hex(f, record)?;
                write!(f, "'s initializer {index} is address 0 (NATIVE.md 3.4)")
            }
            NativeError::Unresolved { record, symbol } => {
                f.write_str("the program did not start: its native library record ")?;
                hex(f, record)?;
                write!(f, " imports {symbol}, which none of the libraries it links defines (`dlopen`, NATIVE.md 3.7)")
            }
            NativeError::Refused { record, said } => {
                f.write_str("the program did not start: its native library record ")?;
                hex(f, record)?;
                write!(f, " did not load: {said} (`dlopen`, NATIVE.md 3.7)")
            }
        }
    }
}

/// The effects the sans-IO part asks for; the driver ([`DlNatives`]) does them with
/// `dlopen`/`dlsym`, a test with a fake.
pub trait Natives {
    /// Opens `record`: the image's base address.
    fn open(&mut self, record: RecordId) -> Result<u64, NativeError>;
    /// The opened image's descriptor.
    fn descriptor(&mut self, record: RecordId) -> Result<Descriptor, NativeError>;
    /// Pointer row `row` of the opened image, at `address` (`base + pointer_at + 16 * row`).
    fn pointer_row(&mut self, address: u64) -> PointerRow;
    /// Stores `value` in the 8-byte cell at `address` (a word or a pointer row's cell).
    fn write_word(&mut self, address: u64, value: u64);
    /// The address of C name `name` in the image or a library it loaded; `None` when none has
    /// it. `name` is shorter than [`NAME_MOST`] and holds no NUL ([`bind`] checks).
    fn lookup(&mut self, name: &str) -> Option<u64>;
}

/// What run mode keeps once the library is loaded: the base and the init list the first thread
/// runs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Loaded {
    pub record: RecordId,
    pub base: u64,
    /// The first init cell's address (`base + init_at`).
    pub inits_at: u64,
    pub inits: u32,
}

/// One declared native word slot paired with whether `Down::Native` newly numbered it.
/// Newly numbered slots must be stubbed before their thunks are written into the image;
/// slots declared earlier in the run (during lazy loading) already have a stub or published
/// body and must NOT be re-stubbed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NativeWordSlot {
    pub slot: SlotId,
    pub is_new: bool,
}

/// The load's order (the module's steps 1 to 4).
pub struct NativeLoad;

// The loader supplies the mapped image. Check the entire address calculation before
// indexing it, including the final cell. C data in packed structs can be unaligned.
fn native_range(record: RecordId, what: &'static str, base: u64, offset: u64, len: u64, align: u64)
    -> Result<u64, RunModeError>
{
    let invalid = || RunModeError::Native(NativeError::Range { record, what, base, offset, len });
    let start = base.checked_add(offset).ok_or_else(invalid)?;
    if len != 0 && (start == 0 || start % align != 0 || start.checked_add(len).is_none()) {
        return Err(invalid());
    }
    Ok(start)
}

impl NativeLoad {
    /// Stubs each newly declared slot through `memory`, opens the record, checks the descriptor,
    /// fills word i with `memory.thunk(slot_i)`, then each pointer row's cell with its word's
    /// thunk. `slots[i]` is the local slot of the parent's pair i.
    pub fn start<N: Natives, M: Memory>(
        record: RecordId,
        slots: &[NativeWordSlot],
        natives: &mut N,
        memory: &mut M,
    ) -> Result<Loaded, RunModeError> {
        for &word in slots {
            if word.is_new {
                memory.stub(word.slot)?;
            }
        }
        let base = natives.open(record).map_err(RunModeError::Native)?;
        let d = natives.descriptor(record).map_err(RunModeError::Native)?;
        let refuse = |why| Err(RunModeError::Native(why));
        match d.check() {
            Ok(()) => {}
            Err(DescriptorError::Old { tag }) => return refuse(NativeError::Old { record, tag }),
            Err(DescriptorError::Magic { got }) => return refuse(NativeError::Magic { record, got }),
            Err(DescriptorError::NotDylib | DescriptorError::ElfField { .. } | DescriptorError::NoData
                | DescriptorError::Truncated { .. } | DescriptorError::Unmapped { .. }) => {
                return refuse(NativeError::NoDescriptor { record });
            }
        }
        if blaze_own::blaze_int::idx(d.words) != slots.len() {
            let declared = u32::try_from(slots.len()).unwrap_or(u32::MAX);
            return refuse(NativeError::Words { record, image: d.words, declared });
        }
        let words_len = 8 * u64::from(d.words);
        let words = native_range(record, "word", base, d.word_at, words_len, 8)?;
        let inits_len = 8 * u64::from(d.inits);
        let inits_at = native_range(record, "initializer", base, d.init_at, inits_len, 8)?;
        let rows_len = POINTER_ROW_LEN * u64::from(d.pointers);
        let rows = native_range(record, "pointer table", base, d.pointer_at, rows_len, 8)?;
        if words_len != 0 && rows_len != 0 && words < rows + rows_len && rows < words + words_len {
            return refuse(NativeError::Range {
                record, what: "words overlapping rows", base, offset: d.word_at, len: words_len,
            });
        }
        let overlaps_inits = |start: u64, len: u64| {
            inits_len != 0 && len != 0 && start < inits_at + inits_len && inits_at < start + len
        };
        if overlaps_inits(words, words_len) || overlaps_inits(rows, rows_len) {
            return refuse(NativeError::Range {
                record, what: "initializers overlapping words or rows", base, offset: d.init_at, len: inits_len,
            });
        }
        let relocation = |row: u32, r: PointerRow| -> Result<(u64, SlotId), RunModeError> {
            if r.pad != 0 {
                return Err(RunModeError::Native(NativeError::Reserved { record, row }));
            }
            let Some(word) = slots.get(blaze_own::blaze_int::idx(r.word)) else {
                return Err(RunModeError::Native(NativeError::PointerWord { record, row, word: r.word, words: d.words }));
            };
            let cell = native_range(record, "pointer cell", base, r.at, 8, 1)?;
            // A cell must never change a later row between validation and use.
            if cell < rows + rows_len && rows < cell + 8 {
                return Err(RunModeError::Native(NativeError::Range {
                    record, what: "pointer cell overlapping rows", base, offset: r.at, len: 8,
                }));
            }
            if overlaps_inits(cell, 8) || (cell < words + words_len && words < cell + 8) {
                return Err(RunModeError::Native(NativeError::Range {
                    record, what: "pointer cell overlapping initializers or words", base, offset: r.at, len: 8,
                }));
            }
            Ok((cell, word.slot))
        };
        // Validate the entire table before writing, then check each row again
        // at the point of use since Natives need not return identical reads.
        for row in 0..d.pointers {
            relocation(row, natives.pointer_row(rows + POINTER_ROW_LEN * u64::from(row)))?;
        }
        for (index, &word) in slots.iter().enumerate() {
            natives.write_word(words + 8 * crate::wide(index), memory.thunk(word.slot));
        }
        for row in 0..d.pointers {
            let r = natives.pointer_row(rows + POINTER_ROW_LEN * u64::from(row));
            let (cell, slot) = relocation(row, r)?;
            natives.write_word(cell, memory.thunk(slot));
        }
        Ok(Loaded { record, base, inits_at, inits: d.inits })
    }
}

/// Binds C name `name` (code record symbol `symbol`, named by record `record`) through the
/// loaded library: its address (or 0 when `weak` is true and no library defines it). `natives`
/// is `None` before the parent's `Native` was loaded.
pub fn bind<N: Natives>(natives: Option<&mut N>, record: RecordId, symbol: CodeSymbol, name: &str, weak: bool) -> Result<u64, RunModeError> {
    let Some(natives) = natives else {
        return Err(RunModeError::NoNativeLibrary { symbol });
    };
    if name.len() >= NAME_MOST || name.as_bytes().contains(&0) {
        return Err(RunModeError::Outside { record, symbol, name: CName::new(name), why: "its name is longer than 511 bytes or holds a NUL" });
    }
    match natives.lookup(name) {
        Some(address) => Ok(address),
        None if weak => Ok(0),
        None => Err(RunModeError::Outside {
            record,
            symbol,
            name: CName::new(name),
            why: "neither the program's native library nor a library it loads defines it (`dlsym` on its handle)",
        }),
    }
}

/// The store's file of `id` under `folder` (no trailing `/`), NUL-terminated, in `out`: its
/// length without the NUL. The one place a record's file name is made (run_mode's `Folder`
/// reads through it too).
pub fn record_path(folder: &[u8], id: RecordId, out: &mut [u8; PATH_MOST]) -> Result<usize, RunModeError> {
    let len = folder.len() + 1 + 64;
    if len + 1 > PATH_MOST || folder.contains(&0) {
        return Err(RunModeError::StorePath { len: len + 1 });
    }
    use std::io::Write as _;
    let digest = blaze_hex::encode_array::<32, 64>(&id.0);
    let mut dst = out.as_mut_slice();
    for part in [folder, b"/", &digest, b"\0"] {
        dst.write_all(part).map_err(|_| RunModeError::StorePath { len: len + 1 })?;
    }
    Ok(len)
}

/// A record source that keeps records as files of one folder: the driver `dlopen`s the native
/// library's file in place.
pub trait RecordFiles {
    /// The folder, without a trailing `/`.
    fn folder(&self) -> &[u8];
}

/// Maximum auxiliary embedded dynamic libraries held beside the primary `BNL2` image.
pub const MAX_AUX_HANDLES: usize = blaze_launch::bundle_archive::MOST_EMBEDDED_NATIVES;

/// The driver's [`Natives`]: `dlopen` of the store's file (or extracted bundle native library),
/// `dlsym` on its handle (then any auxiliary bundle dynamic library handles in declared order).
/// It owns a copy of the folder's path (no borrow), so run mode's memory can keep it for the
/// process's life.
pub struct DlNatives {
    folder: [u8; PATH_MOST],
    folder_len: usize,
    /// The open primary `BNL2` image, once [`Natives::open`] succeeded. Never closed: the
    /// program's code runs from it until the process ends.
    handle: *mut c_void,
    /// Auxiliary embedded dynamic library handles opened in declared bundle order (never closed).
    extra_handles: [*mut c_void; MAX_AUX_HANDLES],
    extra_len: usize,
    /// On Linux, retain sealed memfd descriptors for the process's life so `/proc/self/fd/<N>`
    /// pathnames are never reused across multiple `dlopen` calls (preventing glibc handle aliasing).
    #[cfg(target_os = "linux")]
    primary_memfd: Option<blaze_sys::posix::io::OwnedFd>,
    #[cfg(target_os = "linux")]
    auxiliary_memfds: [Option<blaze_sys::posix::io::OwnedFd>; MAX_AUX_HANDLES],
    /// Load base address (`dli_fbase`) of the opened native image, matching its `__dso_handle`
    /// (`Synthetic::DsoHandle`, ELF/Mach-O header at offset 0).
    base: Option<u64>,
    // Pin the exact export used to determine the base, even for resolver symbols.
    descriptor_at: *const Descriptor,
    // The real driver only accepts addresses from this image. A packed cell is
    // authorized by the immediately preceding row read, never by a caller's u64.
    layout: Option<Descriptor>,
    pointer_cell: Option<u64>,
    /// Set by [`DlNatives::open_record`] / [`DlNatives::open_path`] / [`DlNatives::open_memfd`]
    /// when the initial thread pre-opened the image so `DT_NEEDED` constructors ran on the initial
    /// thread before `main`.
    opened: Option<(RecordId, u64)>,
    said: [u8; SAID_MOST],
    said_len: usize,
}

// SAFETY: `dlopen` returns an opaque process-global handle valid for `dlsym` from any thread, and
// ownership of `DlNatives` transfers exclusively once from the initial thread to the control thread.
unsafe impl Send for DlNatives {}

impl DlNatives {
    /// `folder` is the store's folder, without a trailing `/`; refused when a record's path
    /// under it would not fit [`PATH_MOST`] or an interior NUL would truncate it.
    pub fn new(folder: &[u8]) -> Result<DlNatives, RunModeError> {
        let len = folder.len() + 1 + 64 + 1;
        if len > PATH_MOST || folder.contains(&0) {
            return Err(RunModeError::StorePath { len });
        }
        let mut copy = [0u8; PATH_MOST];
        copy.get_mut(..folder.len()).ok_or(RunModeError::StorePath { len })?.copy_from_slice(folder);
        Ok(DlNatives {
            folder: copy,
            folder_len: folder.len(),
            handle: core::ptr::null_mut(),
            extra_handles: [core::ptr::null_mut(); MAX_AUX_HANDLES],
            extra_len: 0,
            #[cfg(target_os = "linux")]
            primary_memfd: None,
            #[cfg(target_os = "linux")]
            auxiliary_memfds: [const { None }; MAX_AUX_HANDLES],
            base: None,
            descriptor_at: core::ptr::null(),
            layout: None,
            pointer_cell: None,
            opened: None,
            said: [0; SAID_MOST],
            said_len: 0,
        })
    }

    /// Empty native library table for a standalone bundle before opening its embedded libraries.
    pub fn empty_for_bundle() -> DlNatives {
        DlNatives {
            folder: [0; PATH_MOST],
            folder_len: 0,
            handle: core::ptr::null_mut(),
            extra_handles: [core::ptr::null_mut(); MAX_AUX_HANDLES],
            extra_len: 0,
            #[cfg(target_os = "linux")]
            primary_memfd: None,
            #[cfg(target_os = "linux")]
            auxiliary_memfds: [const { None }; MAX_AUX_HANDLES],
            base: None,
            descriptor_at: core::ptr::null(),
            layout: None,
            pointer_cell: None,
            opened: None,
            said: [0; SAID_MOST],
            said_len: 0,
        }
    }

    /// The load base address (`dli_fbase`) of the opened native library, once loaded; `None`
    /// before [`Natives::open`] succeeds. Matches the guest image's `__dso_handle`.
    pub fn base(&self) -> Option<u64> {
        self.base
    }

    /// Opens `record` from `folder` immediately on the calling thread (so any `DT_NEEDED` library
    /// constructors execute on the process's initial thread before `main`), returning a `DlNatives`
    /// whose subsequent [`Natives::open`] for `record` reuses the already-open handle.
    pub fn open_record(folder: &[u8], record: RecordId) -> Result<DlNatives, RunModeError> {
        let mut natives = DlNatives::new(folder)?;
        match natives.open(record) {
            Ok(base) => {
                natives.opened = Some((record, base));
                Ok(natives)
            }
            Err(NativeError::Open { record }) => Err(RunModeError::Native(open_refused(record, natives.said()))),
            Err(why) => Err(RunModeError::Native(why)),
        }
    }

    /// Opens a primary `BNL2` native library from an explicit verified path (no NUL inside `path`)
    /// on the calling thread, recording `(record, base)` so a subsequent [`Natives::open`] reuses
    /// the handle without a duplicate `dlopen`.
    pub fn open_path(&mut self, path: &[u8], record: RecordId) -> Result<u64, RunModeError> {
        let mut cpath = [0u8; PATH_MOST];
        if path.is_empty() || path.len() >= PATH_MOST || path.contains(&0) {
            return Err(RunModeError::Native(NativeError::Path { record, len: path.len() + 1 }));
        }
        cpath.get_mut(..path.len())
            .ok_or(RunModeError::Native(NativeError::Path { record, len: path.len() + 1 }))?
            .copy_from_slice(path);
        match self.open_primary_cstr(&cpath, record) {
            Ok(base) => {
                self.opened = Some((record, base));
                Ok(base)
            }
            Err(NativeError::Open { record }) => Err(RunModeError::Native(open_refused(record, self.said()))),
            Err(why) => Err(RunModeError::Native(why)),
        }
    }

    /// Opens an auxiliary embedded dynamic library (`.dylib` / `.so`, no `BNL2` descriptor) from
    /// an explicit verified path and appends its handle in exact declared lookup order.
    pub fn open_auxiliary_path(&mut self, path: &[u8], record: RecordId) -> Result<(), RunModeError> {
        if self.extra_len >= MAX_AUX_HANDLES {
            return Err(RunModeError::Native(NativeError::Refused {
                record,
                said: Said::new("too many auxiliary embedded native libraries"),
            }));
        }
        let mut cpath = [0u8; PATH_MOST];
        if path.is_empty() || path.len() >= PATH_MOST || path.contains(&0) {
            return Err(RunModeError::Native(NativeError::Path { record, len: path.len() + 1 }));
        }
        cpath.get_mut(..path.len())
            .ok_or(RunModeError::Native(NativeError::Path { record, len: path.len() + 1 }))?
            .copy_from_slice(path);
        match self.dlopen_cstr(&cpath, record) {
            Ok(handle) => {
                let slot = self.extra_handles.get_mut(self.extra_len).ok_or_else(|| {
                    RunModeError::Native(NativeError::Refused {
                        record, said: Said::new("too many auxiliary embedded native libraries"),
                    })
                })?;
                *slot = handle;
                self.extra_len += 1;
                Ok(())
            }
            Err(NativeError::Open { record }) => Err(RunModeError::Native(open_refused(record, self.said()))),
            Err(why) => Err(RunModeError::Native(why)),
        }
    }

    /// Opens a primary `BNL2` native library from a sealed Linux executable memfd via
    /// `/proc/self/fd/<fd>` without touching the filesystem. Retains `fd` for the lifetime of
    /// `self` so the fd number is never reused by subsequent `dlopen` calls.
    #[cfg(target_os = "linux")]
    pub fn open_memfd(&mut self, fd: blaze_sys::posix::io::OwnedFd, record: RecordId) -> Result<u64, RunModeError> {
        let mut proc_path = [0u8; 48];
        let path = format_proc_fd_path(fd.fd().raw(), &mut proc_path)
            .ok_or(RunModeError::Native(NativeError::Path { record, len: 48 }))?;
        let was_closed = self.handle.is_null();
        let result = self.open_path(path, record);
        // dlopen commits the handle before dlsym and dladdr can refuse the
        // descriptor. Pin its path even on those errors, never on a retry.
        if was_closed && !self.handle.is_null() {
            self.primary_memfd = Some(fd);
        }
        result
    }

    /// Opens an auxiliary embedded dynamic library from a sealed Linux executable memfd via
    /// `/proc/self/fd/<fd>` without touching the filesystem. Retains `fd` for the lifetime of
    /// `self` so the fd number is never reused by subsequent `dlopen` calls.
    #[cfg(target_os = "linux")]
    pub fn open_auxiliary_memfd(&mut self, fd: blaze_sys::posix::io::OwnedFd, record: RecordId) -> Result<(), RunModeError> {
        let mut proc_path = [0u8; 48];
        let path = format_proc_fd_path(fd.fd().raw(), &mut proc_path)
            .ok_or(RunModeError::Native(NativeError::Path { record, len: 48 }))?;
        let index = self.extra_len;
        self.open_auxiliary_path(path, record)?;
        let slot = self.auxiliary_memfds.get_mut(index).ok_or_else(|| {
            RunModeError::Native(NativeError::Refused {
                record, said: Said::new("too many embedded native memfds"),
            })
        })?;
        *slot = Some(fd);
        Ok(())
    }

    /// The `dlerror` text of the last failed `dlopen`, for the driver's message.
    pub fn said(&self) -> &str {
        let Some(bytes) = self.said.get(..self.said_len) else {
            return "(invalid dlerror length)";
        };
        core::str::from_utf8(bytes).unwrap_or("(dlerror's text is not UTF-8)")
    }

    #[cfg(unix)]
    fn keep_dlerror(&mut self) {
        // SAFETY: `dlerror` returns null or a NUL-terminated string owned by the dynamic loader,
        // valid until the next dl* call on this thread; it is copied out before any.
        let text = unsafe { dyld::dlerror() };
        self.said_len = 0;
        if text.is_null() {
            return;
        }
        // SAFETY: as above: a NUL-terminated string.
        let bytes = unsafe { core::ffi::CStr::from_ptr(text) }.to_bytes();
        let n = bytes.len().min(SAID_MOST);
        for (dst, &src) in self.said.iter_mut().zip(bytes) {
            *dst = src;
        }
        self.said_len = n;
    }

    #[cfg(target_os = "windows")]
    fn keep_win_error(&mut self, err: blaze_sys::windows::WinError) {
        struct Buf<'a> {
            dst: &'a mut [u8],
            len: usize,
        }
        impl fmt::Write for Buf<'_> {
            fn write_str(&mut self, s: &str) -> fmt::Result {
                let take = s.len().min(self.dst.len().saturating_sub(self.len));
                self.dst.get_mut(self.len..self.len + take).ok_or(fmt::Error)?
                    .copy_from_slice(s.as_bytes().get(..take).ok_or(fmt::Error)?);
                self.len += take;
                Ok(())
            }
        }
        let mut buf = Buf { dst: &mut self.said, len: 0 };
        // There is no second diagnostic channel. Preserve the operation and any part of
        // the OS error written before a formatter failure, even in this fixed buffer.
        let _ = fmt::Write::write_fmt(&mut buf, format_args!("LoadLibraryW failed: {err}"));
        self.said_len = buf.len;
    }

    fn dlopen_cstr(&mut self, cpath: &[u8; PATH_MOST], record: RecordId) -> Result<*mut c_void, NativeError> {
        #[cfg(unix)]
        {
            // `cpath` is NUL-terminated. Assumptions this load rests on:
            // (1) the file is immutable once published (written via temp + exclusive rename, or a
            //     sealed memfd on Linux): dyld/ld.so maps its pages and checks code-signing hashes as
            //     they fault in, so a file changed under the mapping would kill the process;
            // (2) it is ad hoc signed (W4, `sign::sign`) and the launcher runs without the
            //     hardened runtime's library validation (run_mode's "ad hoc signed runs"), so dyld
            //     accepts a library signed by no team;
            // (3) its initializers are not `__mod_init_func` (W4 writes none), so this call runs
            //     only the libraries' own initializers, before any Rust word is filled;
            // (4) its imports bind by flat lookup among the libraries it loads (`RTLD_NOW`: every
            //     one now, so a missing name fails here, named by dlerror, not at a later call);
            // (5) `RTLD_LOCAL`: its names do not join the process's global lookup, so nothing
            //     loaded later binds against the program's C code by accident.
            #[cfg(target_os = "macos")]
            let flags = (RtldFlags::NOW | RtldFlags::LOCAL).bits();
            #[cfg(target_os = "linux")]
            let flags = dyld::RTLD_NOW | dyld::RTLD_LOCAL;
            // SAFETY: `cpath` is NUL-terminated and names the verified library file described above.
            let handle = unsafe { dyld::dlopen(cpath.as_ptr().cast(), flags) };
            if handle.is_null() {
                self.keep_dlerror();
                return Err(NativeError::Open { record });
            }
            Ok(handle)
        }
        #[cfg(target_os = "windows")]
        {
            let Ok(cstr) = core::ffi::CStr::from_bytes_until_nul(cpath) else {
                return Err(NativeError::Path { record, len: PATH_MOST });
            };
            let Ok(text) = cstr.to_str() else {
                return Err(NativeError::Path { record, len: cstr.to_bytes().len() });
            };
            let mut wide = [0u16; PATH_MOST];
            // UTF-16 code unit count cannot exceed the UTF-8 byte count.
            let mut wlen = 1usize;
            for (dst, unit) in wide.iter_mut().zip(text.encode_utf16()) {
                *dst = unit;
                wlen += 1;
            }
            let path = wide.get(..wlen).ok_or(NativeError::Path { record, len: wlen })?;
            // SAFETY: the final zero follows the encoded, verified library path.
            match unsafe { blaze_sys::windows::system::load_library_w(path) } {
                Ok(handle) => Ok(handle),
                Err(err) => {
                    self.keep_win_error(err);
                    Err(NativeError::Open { record })
                }
            }
        }
    }

    fn open_primary_cstr(&mut self, cpath: &[u8; PATH_MOST], record: RecordId) -> Result<u64, NativeError> {
        if !self.handle.is_null() {
            return Err(NativeError::Twice { record });
        }
        let handle = self.dlopen_cstr(cpath, record)?;
        self.handle = handle;
        #[cfg(unix)]
        {
            // The base: the descriptor's image-relative addresses are from the image's first byte,
            // where its Mach-O header (or ELF header) is. `dladdr` of the descriptor names that
            // image's load address.
            // SAFETY: a lookup on a live handle by a NUL-terminated name.
            let descriptor = unsafe { dyld::dlsym(handle, DESCRIPTOR_NAME.as_ptr()) };
            if descriptor.is_null() {
                return Err(NativeError::NoDescriptor { record });
            }
            #[cfg(target_os = "macos")]
            let info = dyld::address_info(descriptor).ok_or(NativeError::NoDescriptor { record })?;
            #[cfg(target_os = "linux")]
            let info = {
                let mut info = dyld::Dl_info::ZERO;
                // SAFETY: `descriptor` is an address inside the image just loaded; `info` a live local.
                let found = unsafe { dyld::dladdr(descriptor, &mut info) };
                if found == 0 {
                    return Err(NativeError::NoDescriptor { record });
                }
                info
            };
            if info.dli_fbase.is_null() {
                return Err(NativeError::NoDescriptor { record });
            }
            self.descriptor_at = descriptor.cast();
            let base = crate::wide(info.dli_fbase.expose_provenance());
            self.base = Some(base);
            Ok(base)
        }
        #[cfg(target_os = "windows")]
        {
            // SAFETY: `handle` is a live `HMODULE` returned by `LoadLibraryW` and `DESCRIPTOR_NAME`
            // is a NUL-terminated static CStr.
            let descriptor = unsafe {
                blaze_sys::windows::system::GetProcAddress(handle, DESCRIPTOR_NAME.as_ptr().cast::<u8>())
            };
            let Some(export) = descriptor else {
                return Err(NativeError::NoDescriptor { record });
            };
            // SAFETY: a present FARPROC is a thin system function pointer.
            self.descriptor_at = unsafe { crate::fn_raw_ptr(export) }.cast();
            // On Windows, HMODULE is the mapped PE image base address.
            let base = crate::wide(handle.expose_provenance());
            self.base = Some(base);
            Ok(base)
        }
    }
}

#[cfg(target_os = "linux")]
pub(crate) fn format_proc_fd_path(fd: core::ffi::c_int, out: &mut [u8; 48]) -> Option<&[u8]> {
    use std::io::Write as _;
    let capacity = out.len();
    let mut dst = out.as_mut_slice();
    if write!(dst, "/proc/self/fd/{fd}").is_err() {
        return None;
    }
    let written = capacity - dst.len();
    out.get(..written)
}

impl Natives for DlNatives {
    fn open(&mut self, record: RecordId) -> Result<u64, NativeError> {
        if let Some((preopened, base)) = self.opened.take() {
            if preopened == record {
                return Ok(base);
            }
            return Err(NativeError::Twice { record });
        }
        if !self.handle.is_null() {
            return Err(NativeError::Twice { record });
        }
        let mut path = [0u8; PATH_MOST];
        let folder = self.folder.get(..self.folder_len)
            .ok_or(NativeError::Path { record, len: self.folder_len + 66 })?;
        if record_path(folder, record, &mut path).is_err() {
            // `new` checked the length; kept named all the same.
            return Err(NativeError::Path { record, len: self.folder_len + 66 });
        }
        self.open_primary_cstr(&path, record)
    }

    fn descriptor(&mut self, record: RecordId) -> Result<Descriptor, NativeError> {
        if self.handle.is_null() {
            return Err(NativeError::Open { record });
        }
        let at = self.descriptor_at;
        if at.is_null() {
            return Err(NativeError::NoDescriptor { record });
        }
        if let Some(layout) = self.layout {
            return Ok(layout);
        }
        // SAFETY: the retained image exports at least the four-byte format tag.
        // Older records can be shorter than BNL2. Never read their missing tail.
        let tag = unsafe { at.cast::<u32>().read_unaligned() };
        if tag == MAGIC_BNL1 {
            return Err(NativeError::Old { record, tag });
        }
        if tag != MAGIC {
            return Err(NativeError::Magic { record, got: tag });
        }
        // SAFETY: the trusted BNL2 producer exports DESCRIPTOR_LEN readable bytes
        // with only integer fields. The image is retained and no alignment is assumed.
        let layout = unsafe { at.read_unaligned() };
        self.layout = Some(layout);
        Ok(layout)
    }

    fn pointer_row(&mut self, address: u64) -> PointerRow {
        let base = self.base.expect("native image must be open");
        let d = self.layout.expect("missing BNL2 descriptor");
        let rows = base.checked_add(d.pointer_at).expect("native row base overflow");
        let offset = address.checked_sub(rows).expect("address precedes native rows");
        assert!(rows != 0 && offset % POINTER_ROW_LEN == 0 && offset / POINTER_ROW_LEN < u64::from(d.pointers));
        assert!(address.checked_add(POINTER_ROW_LEN).is_some());
        // SAFETY: the trusted image maps its complete BNL2 row array for its
        // lifetime. The checks above select one complete row, even for direct
        // callers of the public trait. PointerRow has only integer fields.
        let row = unsafe { core::ptr::with_exposed_provenance::<PointerRow>(usize::from_ne_bytes(address.to_ne_bytes())).read_unaligned() };
        self.pointer_cell = if row.pad == 0 && row.word < d.words { base.checked_add(row.at) } else { None };
        row
    }

    fn write_word(&mut self, address: u64, value: u64) {
        let base = self.base.expect("native image must be open");
        let d = self.layout.expect("missing BNL2 descriptor");
        let word = address.checked_sub(base).and_then(|offset| offset.checked_sub(d.word_at))
            .is_some_and(|offset| offset % 8 == 0 && offset / 8 < u64::from(d.words));
        let cell = self.pointer_cell.take();
        assert!(address != 0 && address.checked_add(8).is_some() && (word || cell == Some(address)));
        // SAFETY: the trusted BNL2 image supplies writable words and packed
        // relocation cells. Only a word index or the last row's own destination
        // is accepted. Placement requires exclusive access before guest startup.
        unsafe { write_native_cell(address, value) }
    }

    fn lookup(&mut self, name: &str) -> Option<u64> {
        if (self.handle.is_null() && self.extra_len == 0) || name.len() >= NAME_MOST || name.as_bytes().contains(&0) {
            // `bind` refused a long or NUL-holding name first, and binds only once loaded.
            return None;
        }
        let mut cname = [0u8; NAME_MOST];
        cname.get_mut(..name.len())?.copy_from_slice(name.as_bytes());
        #[cfg(unix)]
        {
            if !self.handle.is_null() {
                // SAFETY: a lookup on the live handle by a NUL-terminated name: the image, then the
                // libraries it loaded, in load order (dlsym(3) with a handle). On Linux, `blaze-native`
                // links DSO-bound `libc_nonshared.a` stubs (`pthread_atfork`, `atexit`, `at_quick_exit`,
                // `__stack_chk_fail_local`) directly into the guest image with its own `__dso_handle`.
                let address = unsafe { dyld::dlsym(self.handle, cname.as_ptr().cast()) };
                if let Some(found) = dlsym_addr(address) {
                    return Some(found);
                }
            }
            for &aux in self.extra_handles.iter().take(self.extra_len) {
                // SAFETY: each auxiliary handle came from a live `dlopen` call in declared bundle
                // order and is never closed for the process's life; `cname` is NUL-terminated.
                let address = unsafe { dyld::dlsym(aux, cname.as_ptr().cast()) };
                if let Some(found) = dlsym_addr(address) {
                    return Some(found);
                }
            }
        }
        #[cfg(target_os = "windows")]
        {
            if !self.handle.is_null() {
                // SAFETY: `self.handle` is a live `HMODULE` and `cname` is NUL-terminated.
                if let Some(proc_fn) = unsafe {
                    blaze_sys::windows::system::GetProcAddress(self.handle, cname.as_ptr())
                } {
                    // SAFETY: Some(FARPROC's payload) supplies a thin system function pointer.
                    return Some(unsafe { crate::fn_address(proc_fn) });
                }
            }
            for &aux in self.extra_handles.iter().take(self.extra_len) {
                // SAFETY: `aux` is a live `HMODULE` and `cname` is NUL-terminated.
                if let Some(proc_fn) = unsafe {
                    blaze_sys::windows::system::GetProcAddress(aux, cname.as_ptr())
                } {
                    // SAFETY: Some(FARPROC's payload) supplies a thin system function pointer.
                    return Some(unsafe { crate::fn_address(proc_fn) });
                }
            }
        }
        None
    }
}

/// # Safety
/// The exposed address must name eight exclusively writable bytes, possibly packed.
pub(crate) unsafe fn write_native_cell(address: u64, value: u64) {
    // SAFETY: the caller supplies the entire writable cell. Byte arrays have alignment one.
    unsafe { core::ptr::with_exposed_provenance_mut::<[u8; 8]>(usize::from_ne_bytes(address.to_ne_bytes())).write_volatile(value.to_ne_bytes()) }
}

/// The placed JIT program's synthetic `__dso_handle` when running directly inside the launcher
/// process without a separate guest native shared object. Shared by `LauncherOwn`, `signals::own`,
/// and [`jit_glibc_nonshared`] so guest `__cxa_finalize(__dso_handle)` / `__unregister_atfork`
/// target the guest's own registrations rather than the launcher's.
pub(crate) static GUEST_DSO_HANDLE: u8 = 0;

/// Converts a non-null `dlsym` pointer into a `u64` address without an integer `as` cast.
#[cfg(unix)]
#[inline]
pub(crate) fn dlsym_addr(ptr: *mut c_void) -> Option<u64> {
    if ptr.is_null() {
        return None;
    }
    Some(crate::wide(ptr.expose_provenance()))
}

/// Fallback for glibc `libc_nonshared.a` symbols on pure-JIT runs without a guest native `.so`
/// (`Dlsym::address` and `records::Loaded::outside` on Linux GNU).
///
/// When a guest native `.so` IS loaded, `blaze-native` synthesizes DSO-bound stubs directly into
/// the guest `.so` (using the guest `.so`'s own `__dso_handle`) and `DlNatives::lookup` uses
/// `dlsym(self.handle, ...)` exclusively. On pure-JIT runs with no guest `.so`, there is no guest
/// DSO to hold stubs, so these wrappers bind against [`GUEST_DSO_HANDLE`] (matching what guest
/// JIT code receives for `__dso_handle`) rather than the launcher's own `__dso_handle`.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
pub(crate) fn jit_glibc_nonshared(name: &str) -> Option<u64> {
    // SAFETY: These glibc registration interfaces take nullable C function
    // pointers and an opaque DSO identity. Registration can outlive this call.
    unsafe extern "C" {
        fn __register_atfork(
            prepare: Option<unsafe extern "C" fn()>,
            parent: Option<unsafe extern "C" fn()>,
            child: Option<unsafe extern "C" fn()>,
            dso_handle: *mut c_void,
        ) -> core::ffi::c_int;
        fn __cxa_at_quick_exit(
            func: Option<unsafe extern "C" fn()>,
            dso_handle: *mut c_void,
        ) -> core::ffi::c_int;
    }

    // SAFETY: The guest must keep each supplied callback callable without
    // unwinding for every fork while registered, including in the child.
    unsafe extern "C" fn jit_pthread_atfork(
        prepare: Option<unsafe extern "C" fn()>,
        parent: Option<unsafe extern "C" fn()>,
        child: Option<unsafe extern "C" fn()>,
    ) -> core::ffi::c_int {
        // SAFETY: forwards to glibc's `__register_atfork` with the JIT guest's own
        // `GUEST_DSO_HANDLE` (never the launcher's `__dso_handle`).
        unsafe { __register_atfork(prepare, parent, child, (&raw const GUEST_DSO_HANDLE).cast_mut().cast()) }
    }

    // SAFETY: only registered below, with the guest's no-argument atexit callback
    // as context. Linux x86_64 and arm64 use one address for code and data pointers.
    unsafe extern "C" fn run_atexit(context: *mut c_void) {
        // SAFETY: registration stores a non-null C callback with this exact signature.
        let callback: unsafe extern "C" fn() = unsafe { core::mem::transmute(context) };
        // SAFETY: the guest keeps the callback callable until exit or DSO finalization.
        unsafe { callback() }
    }

    // SAFETY: the guest must keep its non-unwinding void(void) callback live
    // through finalization. The destructor itself has the distinct void(void*) ABI.
    unsafe extern "C" fn jit_atexit(func: Option<unsafe extern "C" fn()>) -> core::ffi::c_int {
        let Some(callback) = func else { return -1 };
        // SAFETY: the adapter and DSO identity are static. The context is the
        // thin C function pointer, passed through unchanged and never dereferenced as data.
        unsafe {
            crate::libc_interpose::__cxa_atexit(
                Some(run_atexit),
                crate::fn_raw_ptr(callback).cast_mut().cast(),
                (&raw const GUEST_DSO_HANDLE).cast_mut().cast(),
            )
        }
    }

    // SAFETY: The guest must supply a non-null C callback that remains
    // callable without unwinding through quick-exit processing.
    unsafe extern "C" fn jit_at_quick_exit(func: Option<unsafe extern "C" fn()>) -> core::ffi::c_int {
        // SAFETY: forwards to glibc's `__cxa_at_quick_exit` with the JIT guest's own
        // `GUEST_DSO_HANDLE` (never the launcher's `__dso_handle`).
        unsafe { __cxa_at_quick_exit(func, (&raw const GUEST_DSO_HANDLE).cast_mut().cast()) }
    }

    if name == "__stack_chk_fail_local" {
        // SAFETY: `RTLD_DEFAULT` searches loaded images and the CStr is NUL-terminated.
        let backing = unsafe { blaze_sys::posix::thread::dlsym(blaze_sys::posix::thread::RTLD_DEFAULT, c"__stack_chk_fail".as_ptr()) };
        return dlsym_addr(backing);
    }

    // SAFETY: each explicit signature coerces its wrapper to a thin C function pointer.
    match name {
        "pthread_atfork" | "__pthread_atfork" => Some(unsafe { crate::fn_address::<unsafe extern "C" fn(_, _, _) -> _>(jit_pthread_atfork) }),
        "atexit" => Some(unsafe { crate::fn_address::<unsafe extern "C" fn(_) -> _>(jit_atexit) }),
        "at_quick_exit" => Some(unsafe { crate::fn_address::<unsafe extern "C" fn(_) -> _>(jit_at_quick_exit) }),
        _ => None,
    }
}

/// Runs the library's initializers in order on the calling thread with the pre-captured process
/// `argc`/`argv`. The launcher must keep the image and arguments live throughout initialization
/// and exclude concurrent environment mutation, including during lazy resolution.
#[cfg(any(target_os = "macos", target_os = "linux"))]
pub fn run_inits_with(loaded: Loaded, argc: core::ffi::c_int, argv: *const *const core::ffi::c_char) -> Result<(), RunModeError> {
    if loaded.inits == 0 {
        return Ok(());
    }
    native_range(loaded.record, "initializer", loaded.inits_at, 0, 8 * u64::from(loaded.inits), 8)?;
    use core::ffi::{c_char, c_int};
    type Init = unsafe extern "C" fn(c_int, *const *const c_char, *const *const c_char);
    #[cfg(target_os = "macos")]
    let (argc, argv) = if argv.is_null() {
        use blaze_sys::posix::proc::{_NSGetArgc, _NSGetArgv};
        // SAFETY: dyld initializes these process argument slots before launch.
        unsafe { (*_NSGetArgc(), (*_NSGetArgv()).cast_const().cast()) }
    } else {
        (argc, argv)
    };
    #[cfg(target_os = "linux")]
    let empty_argv: [*const c_char; 1] = [core::ptr::null()];
    #[cfg(target_os = "linux")]
    let (argc, argv) = if argv.is_null() { (0, empty_argv.as_ptr()) } else { (argc, argv) };
    for index in 0..loaded.inits {
        let cell = loaded.inits_at + 8 * u64::from(index);
        // SAFETY: init cell `index < inits` of the image's `__blaze_inits` / `.data.blaze_inits`,
        // 8-aligned and readable for the image's life; dyld (rebase fixup) or ld.so
        // (`R_AARCH64_RELATIVE`, native_so.rs) rebased it at `dlopen`, so it holds an absolute
        // address in the image's text.
        let address = unsafe { core::ptr::with_exposed_provenance::<*const ()>(usize::from_ne_bytes(cell.to_ne_bytes())).read_volatile() };
        if address.is_null() {
            return Err(RunModeError::Native(NativeError::NullInit { record: loaded.record, index }));
        }
        // SAFETY: a C initializer of a member the program's link pulled (`__mod_init_func` on
        // macOS, `.init_array` on Linux, moved to the image's inits region). Both dyld and glibc
        // call these as `void (int argc, char **argv, char **envp, ...)`; an initializer declared
        // `void (void)` ignores the arguments (AAPCS64: arguments are registers the callee may
        // ignore).
        let init: Init = unsafe { core::mem::transmute(address) };
        // A preceding initializer can call setenv and replace the entire vector.
        #[cfg(target_os = "macos")]
        // SAFETY: dyld provides a live slot. Startup must exclude concurrent environment mutation.
        let envp: *const *const c_char = unsafe { (*blaze_sys::posix::proc::_NSGetEnviron()).cast_const().cast() };
        #[cfg(target_os = "linux")]
        let envp = {
            // SAFETY: libc exports a mutable char ** slot, including across setenv calls.
            unsafe extern "C" {
                static mut environ: *mut *mut c_char;
            }
            // SAFETY: startup must exclude concurrent environment mutation during the call.
            unsafe { environ.cast_const().cast::<*const c_char>() }
        };
        // SAFETY: the trusted native image supplies the initializer ABI above.
        // The launcher keeps its argument vector live through all initializers.
        unsafe { init(argc, argv, envp) }
    }
    Ok(())
}

/// Runs the library's initializers in order on the calling thread: the process's first thread,
/// after the entry is numbered and before it is called (NATIVE.md 3.4, 3.7).
#[cfg(any(target_os = "macos", target_os = "linux"))]
pub fn run_inits(loaded: Loaded) -> Result<(), RunModeError> {
    run_inits_with(loaded, 0, core::ptr::null())
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
pub fn run_inits_with(loaded: Loaded, _argc: core::ffi::c_int, _argv: *const *const core::ffi::c_char) -> Result<(), RunModeError> {
    match loaded.inits {
        0 => Ok(()),
        _ => Err(RunModeError::NotBuilt { what: "a native library's initializers on this platform (NATIVE.md W5)" }),
    }
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
pub fn run_inits(loaded: Loaded) -> Result<(), RunModeError> {
    run_inits_with(loaded, 0, core::ptr::null())
}
