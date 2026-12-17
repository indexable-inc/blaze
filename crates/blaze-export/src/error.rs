//! Why an export was refused: each error names the function or datum it is about, where in it,
//! and the rule that refused it. Nothing is guessed and nothing is skipped (rule 3).

use core::fmt;

use blaze_code::eh::EhError;
use blaze_code::image::ImageError;
use blaze_code::place::PlaceError;
use blaze_code::record::{Symbol, Target};
use blaze_code::unwind::UnwindError;
use blaze_tier::record::FormError;
use blaze_unwind::UnwindInfoError;

use crate::input::Platform;
#[cfg(feature = "native")]
use crate::native_merge::MergeError;

/// Task failure independent of the host's threading runtime.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RunnerError {
    pub scope: &'static str,
    pub task: &'static str,
    pub kind: RunnerErrorKind,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RunnerErrorKind {
    Failed,
    Panicked,
    OutOfMemory,
    Unended,
    Cancelled,
}

impl fmt::Display for RunnerErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Failed => "failed",
            Self::Panicked => "panicked",
            Self::OutOfMemory => "ran out of memory",
            Self::Unended => "did not end",
            Self::Cancelled => "was cancelled",
        })
    }
}

impl fmt::Display for RunnerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "task {} in scope {} {}", self.task, self.scope, self.kind)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExportError {
    Integer { what: &'static str, len: u64, cause: core::num::TryFromIntError },
    Allocation { what: &'static str, cause: blaze_own::AllocFailure },
    Displacement { symbol: Symbol, at: u64, what: &'static str, cause: core::num::TryFromIntError },
    FunctionOffset { symbol: Symbol, at: u64, what: &'static str, cause: core::num::TryFromIntError },
    /// A placed function has no entry in the sorted slot offsets.
    MissingSlot { symbol: Symbol, at: u64, insertion: usize },
    /// The chosen output platform cannot represent this input.
    UnsupportedPlatform,
    /// The source line table could not describe the placed code.
    DebugLine(crate::dwarf::DwarfError),
    /// A site of a placed function could not be completed (its instruction is not the one its
    /// site says, or its target is past the instruction's reach): blaze-code's own error.
    Patch(ImageError),
    /// One function is given twice.
    TwoRecords { symbol: Symbol },
    /// One static or vtable is given twice.
    TwoData { target: Target },
    /// A datum is given under a space that is not a static's, a vtable's, or a thread-local's.
    DataSpace { target: Target },
    /// A datum's alignment is not a power of two of at most a page.
    DataAlign { target: Target, align: u32 },
    /// A datum's word is not 8-aligned or runs past its bytes.
    DataWordOutside { target: Target, at: u32 },
    /// A zeroed datum is given bytes or words.
    ZeroedWithBytes { target: Target },
    /// The entry's function is not among the functions given.
    NoEntry { symbol: Symbol },
    /// bstd's hosted entry needs the launcher's host table, which an exported file has none of.
    Hosted { start: Symbol },
    /// A function's site or word names a target that no function or datum given places: an
    /// export never leaves a hole (no stub, no lazy binding).
    OutOfReach { from: Symbol, target: Target },
    /// A datum's word names a target that nothing given places.
    DataOutOfReach { from: Target, target: Target },
    /// A datum's word names a thread-local: a thread-local has no single address across threads.
    DataTlsTarget { from: Target, target: Target },
    /// A function or datum names a Rust thread-local (`Space::Tls`), and the program names no
    /// [`crate::TlsRuntime`] (`descriptor` and `ender`).
    NoTlsRuntime { target: Target },
    /// `TlsRuntime::ender` is not among the program's functions.
    TlsEnderNotPlaced { ender: Symbol },
    /// An [`crate::InitStatic`] names no `Space::Static` datum in `ProgramIn::data`.
    InitNotPlaced { symbol: Symbol },
    /// An [`crate::InitStatic`]'s datum cannot form an initializer table entry (zeroed, empty, or
    /// not an 8-byte multiple).
    InitBadDatum { symbol: Symbol, why: &'static str },
    /// A [`crate::SectionStatic`] names no `Space::Static` datum in `ProgramIn::data`.
    SectionNotPlaced { symbol: Symbol },
    /// A [`crate::SectionStatic`] has an invalid `#[link_section]` name or conflicting assignment.
    SectionBadDatum { symbol: Symbol, why: &'static str },
    /// `ProgramIn::bootstrap_init` is not among the program's functions.
    BootstrapInitNotPlaced { symbol: Symbol },
    /// An address relocation (`Page21`, `PageOff12`) names a thread-local: a thread-local is
    /// reached through its index word (`GotPage21`/`GotPageOff12`) or relro `Abs64`.
    TlsAddress { from: Symbol, at: u32 },
    /// A call site names something that is not a function (a static, a vtable).
    CallOfData { from: Symbol, at: u32 },
    /// A record names an outside (C) symbol whose name text it does not hold.
    OutsideNameMissing { from: Symbol, target: Target },
    /// A word names an outside symbol plus an offset: the loader binds a name, not a name plus
    /// an offset.
    OutsideAddend { from: Symbol, target: Target },
    /// A word's address (its target's place plus its addend) is outside the image.
    WordOutside { from: Symbol, at: u64 },
    /// A function's unwind rows broke blaze-code's rules (unwind.rs `read`).
    UnwindRows { symbol: Symbol, error: UnwindError },
    /// A function's LSDA could not be written (blaze-code eh.rs `lsda_table`).
    Lsda { symbol: Symbol, error: EhError },
    /// A function's row lands, and the program names no personality routine to land it.
    NoPersonality { symbol: Symbol },
    /// The personality routine the program names is not among the functions placed.
    PersonalityNotPlaced { personality: Symbol },
    /// A placed function has no record among those the unwind tables were given: a bug here.
    EhNoRecord { symbol: Symbol },
    /// The unwind tables outgrew the room `eh_room` measured for them (`Laid::tables_room`, not
    /// the page the layout rounded it to): a bug in the measure, refused in every build.
    EhRoom { need: u64, room: u64 },
    /// A second pass wrote `what` at `written` bytes where its first pass measured `measured`:
    /// a bug in the writer, refused in every build (never a debug assertion).
    Remeasured { what: &'static str, measured: u64, written: u64 },
    Runner { what: &'static str, error: RunnerError },
    /// The parallel runner returned before reporting every result.
    IncompleteWorker { what: &'static str },
    /// The image grew past what one of its encodings can say (`what`).
    TooLarge { what: &'static str, len: u64 },
    /// `what`'s header and load commands need `need` bytes and the layout kept `room` before the
    /// code (macho.rs `command_room`, computed from the same commands): refused in every build.
    HeaderRoom { what: &'static str, need: u64, room: u64 },
    /// A `bzcode10` record of `symbol` broke the form's rules (blaze-tier record/form.rs).
    Record { symbol: Symbol, error: FormError },
    /// A relocation of a `bzcode02` record could not be completed by blaze-tier's placer rules
    /// (a page offset's instruction or alignment, an x86-64 kind): its error, naming the
    /// function and the record offset.
    Place(PlaceError),
    /// An address relocation (`Page21`, `PageOff12`, `Branch26` aside) names a C name: only the
    /// loader knows its address, through its GOT word.
    AddressOfOutside { from: Symbol, target: Target, at: u32 },
    /// The program's native image could not be merged (native_merge.rs, NATIVE.md W9).
#[cfg(feature = "native")]
    Native(MergeError),
    /// The file's one `__unwind_info` (Rust rows and the native image's) was refused by its
    /// writer in `blaze-unwind`.
    NativeUnwind { error: UnwindInfoError },
    /// An exported symbol requested for a dylib (`export_dylib`) is neither a placed function nor
    /// a placed static/vtable.
    ExportNotPlaced { symbol: Symbol },
    /// A dylib export name or install name is invalid (empty, holds a NUL byte, or is duplicated).
    InvalidExportName { what: &'static str },
    /// `ElfLinkMode::StaticPie` was requested for a non-Linux platform.
    StaticPieUnsupportedPlatform { platform: Platform },
    /// A `StaticPie` ELF cannot reference an unresolved external symbol: zero `PT_INTERP` / zero
    /// `DT_NEEDED` provides no dynamic loader to bind it (rule 3: no-fallback).
    StaticPieUnresolvedImport { symbol: Symbol, name: [u8; 64], name_len: u8 },
    /// A `StaticPie` ELF cannot declare a `DT_NEEDED` dynamic library dependency.
    StaticPieDynamicLibrary { name: [u8; 64], name_len: u8 },
    /// A `StaticPie` ELF cannot carry non-`RELATIVE` dynamic relocations (e.g. `TLSDESC` / `TPREL`).
    StaticPieUnsupportedReloc { at: u64 },
    /// Windows PE32+ image emission failed with a typed [`crate::pe::PeEmitError`].
    PeEmit(crate::pe::PeEmitError),
    /// Rust `TlsRuntime` startup synthesis is not yet supported on Windows PE32+ (uses FLS/TLS
    /// directories rather than `pthread_key_create`).
    WindowsTlsUnsupported { platform: Platform },
}

fn copy_inline_utf8(raw: &[u8]) -> ([u8; 64], u8) {
    let mut buf = [0u8; 64];
    let limit = raw.len().min(buf.len());
    let len = match raw.get(..limit) {
        Some(prefix) => match core::str::from_utf8(prefix) {
            Ok(_) => limit,
            Err(err) => err.valid_up_to(),
        },
        None => 0,
    };
    let mut len_u8 = 0u8;
    for (dst, &byte) in buf.iter_mut().zip(raw).take(len) {
        *dst = byte;
        len_u8 += 1;
    }
    (buf, len_u8)
}

fn inline_name_str(name: &[u8; 64], name_len: u8) -> &str {
    let len = usize::from(name_len).min(name.len());
    let Some(bytes) = name.get(..len) else {
        return "<non-utf8>";
    };
    match core::str::from_utf8(bytes) {
        Ok(s) => s,
        Err(err) => {
            let valid = err.valid_up_to();
            if valid == 0 {
                "<non-utf8>"
            } else {
                match bytes.get(..valid).map(core::str::from_utf8) {
                    Some(Ok(s)) => s,
                    Some(Err(_)) | None => "<non-utf8>",
                }
            }
        }
    }
}

fn hex_u64_str(val: u64, buf: &mut [u8; 16]) -> &str {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut n = val;
    let mut start = 15usize;
    loop {
        let [low, ..] = n.to_le_bytes();
        let nibble = usize::from(low & 0xF);
        if let (Some(dst), Some(&ch)) = (buf.get_mut(start), HEX.get(nibble)) {
            *dst = ch;
        }
        n >>= 4;
        if n == 0 || start == 0 {
            break;
        }
        start -= 1;
    }
    let Some(slice) = buf.get(start..) else {
        return "0";
    };
    match core::str::from_utf8(slice) {
        Ok(s) => s,
        Err(err) => {
            let _valid = err.valid_up_to();
            "0"
        }
    }
}

fn sym_hex_str(symbol: Symbol, buf: &mut [u8; 12]) -> &str {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for i in 0..6usize {
        if let Some(&b) = symbol.0.get(i) {
            let hi = usize::from(b >> 4);
            let lo = usize::from(b & 0xF);
            if let (Some(dst), Some(&ch)) = (buf.get_mut(i * 2), HEX.get(hi)) {
                *dst = ch;
            }
            if let (Some(dst), Some(&ch)) = (buf.get_mut(i * 2 + 1), HEX.get(lo)) {
                *dst = ch;
            }
        }
    }
    match core::str::from_utf8(buf) {
        Ok(s) => s,
        Err(err) => {
            let _valid = err.valid_up_to();
            "000000000000"
        }
    }
}

fn platform_label(platform: Platform) -> &'static str {
    match platform {
        Platform::MacosArm64 => "MacosArm64",
        Platform::LinuxArm64 => "LinuxArm64",
        Platform::LinuxX86_64 => "LinuxX86_64",
        Platform::WindowsX86_64 => "WindowsX86_64",
        Platform::WindowsArm64 => "WindowsArm64",
    }
}

impl ExportError {
    /// The site of an out-of-range relocation, shared by patch and overlay diagnostics.
    pub(crate) fn relocation_range(&self) -> Option<(Symbol, u64, &'static str)> {
        if let Self::Patch(ImageError::A64Reach { symbol, cause })
            | Self::Place(PlaceError::Site(ImageError::A64Reach { symbol, cause })) = *self
        {
            Some((symbol, cause.from, cause.what))
        } else if let Self::Patch(ImageError::OutOfReach { symbol, at, what })
            | Self::Place(PlaceError::Site(ImageError::OutOfReach { symbol, at, what }))
            | Self::Displacement { symbol, at, what, .. } = *self
        {
            Some((symbol, at, what))
        } else {
            None
        }
    }

    /// Constructs [`ExportError::StaticPieUnresolvedImport`] preserving the offending symbol name.
    pub fn static_pie_unresolved(symbol: Symbol, raw_name: &[u8]) -> Self {
        let (name, name_len) = copy_inline_utf8(raw_name);
        Self::StaticPieUnresolvedImport { symbol, name, name_len }
    }

    /// Constructs [`ExportError::StaticPieDynamicLibrary`] preserving the offending soname.
    pub fn static_pie_dynamic_library(raw_name: &[u8]) -> Self {
        let (name, name_len) = copy_inline_utf8(raw_name);
        Self::StaticPieDynamicLibrary { name, name_len }
    }
}

impl From<ImageError> for ExportError {
    fn from(error: ImageError) -> ExportError {
        ExportError::Patch(error)
    }
}

const HOLE: &str = "rule: export never leaves a hole (run.md, \"Export\")";

impl fmt::Display for ExportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Integer { what, len, cause } => write!(f, "export: {what} ({len}): {cause}"),
            Self::Allocation { what, cause } => write!(f, "export: {what}: {cause}"),
            Self::Displacement { symbol, at, what, cause } => {
                write!(f, "export: function {symbol} at {at:#x}: {what} out of reach: {cause}")
            }
            Self::FunctionOffset { symbol, at, what, cause } => {
                write!(f, "export: function {symbol} at {at:#x}: {what}: {cause}")
            }
            Self::MissingSlot { symbol, at, insertion } => {
                write!(f, "export: no slot for function {symbol} at {at:#x} (insertion index {insertion})")
            }
            Self::DebugLine(error) => write!(f, "export: invalid DWARF line information: {error}"),
            ExportError::Patch(error) => write!(f, "export: {error}"),
            ExportError::TwoRecords { symbol } => write!(f, "export: function {symbol} is given twice"),
            ExportError::TwoData { target } => write!(f, "export: {:?} {} is given twice", target.space, target.symbol),
            ExportError::DataSpace { target } => {
                write!(f, "export: a datum is given as {:?} {}; data are statics, vtables, and thread-locals", target.space, target.symbol)
            }
            ExportError::DataAlign { target, align } => write!(
                f,
                "export: {:?} {} asks for alignment {align}, not a power of two of at most a page",
                target.space, target.symbol
            ),
            ExportError::DataWordOutside { target, at } => write!(
                f,
                "export: {:?} {}: the word at byte {at} is not 8-aligned or runs past its bytes",
                target.space, target.symbol
            ),
            ExportError::ZeroedWithBytes { target } => {
                write!(f, "export: {:?} {} is zeroed and is given bytes or words", target.space, target.symbol)
            }
            ExportError::NoEntry { symbol } => write!(f, "export: the entry {symbol} is not among the functions given"),
            ExportError::Hosted { start } => write!(
                f,
                "export: {start} is bstd's hosted entry, which takes the launcher's host table; an exported file has no launcher and no table yet"
            ),
            ExportError::OutOfReach { from, target } => write!(
                f,
                "export: function {from} names {:?} {}, which no function or datum given places ({HOLE})",
                target.space, target.symbol
            ),
            ExportError::DataOutOfReach { from, target } => write!(
                f,
                "export: {:?} {} names {:?} {}, which no function or datum given places ({HOLE})",
                from.space, from.symbol, target.space, target.symbol
            ),
            ExportError::DataTlsTarget { from, target } => write!(
                f,
                "export: {:?} {} holds a word naming thread-local {}; a thread-local has no single address across threads",
                from.space, from.symbol, target.symbol
            ),
            ExportError::NoTlsRuntime { target } => write!(
                f,
                "export: {:?} {} is a thread-local, and the program names no TlsRuntime (descriptor and ender)",
                target.space, target.symbol
            ),
            ExportError::TlsEnderNotPlaced { ender } => {
                write!(f, "export: the thread-local ender {ender} is not among the program's functions")
            }
            ExportError::InitNotPlaced { symbol } => {
                write!(f, "export: initializer static {symbol} is not among the program's data ({HOLE})")
            }
            ExportError::InitBadDatum { symbol, why } => {
                write!(f, "export: initializer static {symbol} is invalid: {why}")
            }
            ExportError::SectionNotPlaced { symbol } => {
                write!(f, "export: custom section static {symbol} is not among the program's data ({HOLE})")
            }
            ExportError::SectionBadDatum { symbol, why } => {
                write!(f, "export: custom section static {symbol} is invalid: {why}")
            }
            ExportError::BootstrapInitNotPlaced { symbol } => {
                write!(f, "export: the bootstrap initializer {symbol} is not among the program's functions")
            }
            ExportError::TlsAddress { from, at } => write!(
                f,
                "export: function {from}: the address relocation at byte {at} names a thread-local; a thread-local is reached through its index word"
            ),
            ExportError::CallOfData { from, at } => {
                write!(f, "export: function {from}: the call site at byte {at} names something that is not a function")
            }
            ExportError::OutsideNameMissing { from, target } => {
                write!(f, "export: function {from} names the outside symbol {} without its name text", target.symbol)
            }
            ExportError::OutsideAddend { from, target } => write!(
                f,
                "export: function {from}: a word names the outside symbol {} plus an offset; the loader binds a name alone",
                target.symbol
            ),
            ExportError::WordOutside { from, at } => {
                write!(f, "export: function {from}: the word at image offset {at:#x} points outside the image")
            }
            ExportError::UnwindRows { symbol, error } => write!(f, "export: function {symbol}'s unwind rows are refused: {error}"),
            ExportError::Lsda { symbol, error } => write!(f, "export: function {symbol}'s LSDA: {error}"),
            ExportError::NoPersonality { symbol } => write!(
                f,
                "export: function {symbol} has a row that lands, and the program names no personality routine (its `eh_personality` lang item) for the unwind tables (blaze-export eh_out.rs)"
            ),
            ExportError::PersonalityNotPlaced { personality } => {
                write!(f, "export: the personality routine {personality} is not among the program's functions (blaze-export eh_out.rs)")
            }
            ExportError::EhNoRecord { symbol } => {
                write!(f, "export: placed function {symbol} has no record among those given to the unwind tables (a bug in blaze-export eh_out.rs)")
            }
            ExportError::EhRoom { need, room } => write!(
                f,
                "export: the unwind tables need {need} bytes after the code and the layout kept {room} (a bug in blaze-export eh_out.rs `eh_room`)"
            ),
            ExportError::Runner { what, error } => write!(f, "{what}: {error}"),
            ExportError::IncompleteWorker { what } => write!(f, "parallel worker did not finish {what}"),
            ExportError::Remeasured { what, measured, written } => write!(
                f,
                "export: {what} was measured at {measured} bytes and written at {written} (a bug in blaze-export: the measure and the writer disagree)"
            ),
            ExportError::TooLarge { what, len } => write!(f, "export: the image is too large for {what} ({len} bytes)"),
            ExportError::HeaderRoom { what, need, room } => write!(
                f,
                "export: {what}'s header and load commands need {need} bytes and the layout kept {room} before the code (blaze-export macho.rs `command_room`)"
            ),
            ExportError::Record { symbol, error } => {
                write!(f, "export: function {symbol}: its bzcode10 record breaks the form (blaze-tier record/form.rs): {error}")
            }
            ExportError::Place(error) => write!(f, "export: {error}"),
            ExportError::AddressOfOutside { from, target, at } => write!(
                f,
                "export: function {from}: the address relocation at byte {at} names the C name {}, whose address only the loader knows; a C name is reached through its GOT word (rule: export never leaves a hole (run.md, \"Export\"))",
                target.symbol
            ),
            ExportError::UnsupportedPlatform => write!(f, "export: input is unsupported on the output platform"),
            #[cfg(feature = "native")]
            ExportError::Native(error) => write!(f, "export: {error} (NATIVE.md 3.9)"),
            ExportError::NativeUnwind { error } => {
                write!(f, "export: the unwind index over the program's and the native image's rows is refused: {error:?} (NATIVE.md 3.9)")
            }
            ExportError::ExportNotPlaced { symbol } => {
                write!(f, "export: dylib exported symbol {symbol} is neither a placed function nor a placed static/vtable")
            }
            ExportError::InvalidExportName { what } => {
                write!(f, "export: invalid {what} (empty, contains NUL, or duplicated)")
            }
            ExportError::StaticPieUnsupportedPlatform { platform } => {
                f.write_str("export: ElfLinkMode::StaticPie is only supported on Linux ELF targets, not ")?;
                f.write_str(platform_label(platform))
            }
            ExportError::StaticPieUnresolvedImport { symbol, name, name_len } => {
                let mut sym_buf = [b'0'; 12];
                f.write_str("export: static-PIE ELF refuses unresolved external symbol `")?;
                f.write_str(inline_name_str(&name, name_len))?;
                f.write_str("` (")?;
                f.write_str(sym_hex_str(symbol, &mut sym_buf))?;
                f.write_str("): zero PT_INTERP and zero DT_NEEDED allow no dynamic imports (")?;
                f.write_str(HOLE)?;
                f.write_str(")")
            }
            ExportError::StaticPieDynamicLibrary { name, name_len } => {
                f.write_str("export: static-PIE ELF refuses dynamic library dependency `")?;
                f.write_str(inline_name_str(&name, name_len))?;
                f.write_str("`: zero PT_INTERP and zero DT_NEEDED allow no shared libraries")
            }
            ExportError::StaticPieUnsupportedReloc { at } => {
                let mut hex_buf = [b'0'; 16];
                f.write_str("export: static-PIE ELF refuses non-RELATIVE dynamic relocation at 0x")?;
                f.write_str(hex_u64_str(at, &mut hex_buf))?;
                f.write_str(": only R_*_RELATIVE self-relocations are supported without ld.so")
            }
            ExportError::PeEmit(err) => {
                write!(f, "export: PE32+ image emission failed: {err:?}")
            }
            ExportError::WindowsTlsUnsupported { platform } => {
                f.write_str("export: Rust TlsRuntime startup initialization is not supported yet on ")?;
                f.write_str(platform_label(platform))
            }
        }
    }
}

impl core::error::Error for ExportError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::Integer { cause, .. } | Self::Displacement { cause, .. }
            | Self::FunctionOffset { cause, .. } = self
        {
            Some(cause)
        } else if let Self::Allocation { cause, .. } = self {
            Some(cause)
        } else if let Self::Patch(error) = self {
            Some(error)
        } else if let Self::Place(error) = self {
            Some(error)
        } else if let Self::Record { error, .. } = self {
            Some(error)
        } else if let Self::UnwindRows { error, .. } = self {
            Some(error)
        } else if let Self::Lsda { error, .. } = self {
            Some(error)
        } else if let Self::DebugLine(error) = self {
            Some(error)
        } else {
            None
        }
    }
}

/// Round an image offset up without wrapping into a preceding segment.
pub(crate) fn aligned(n: u64, to: u64) -> Option<u64> {
    if !to.is_power_of_two() {
        return None;
    }
    let mask = to - 1;
    Some(n.checked_add(mask)? & !mask)
}

pub(crate) fn up(n: u64, to: u64) -> Result<u64, ExportError> {
    aligned(n, to).ok_or_else(|| if to.is_power_of_two() {
        ExportError::TooLarge { what: "aligned image offset", len: n }
    } else {
        ExportError::TooLarge { what: "invalid image alignment", len: to }
    })
}

pub(crate) fn u64_of(n: usize, what: &'static str) -> Result<u64, ExportError> {
    u64::try_from(n).map_err(|cause| ExportError::Integer { cause, what, len: u64::MAX })
}

pub(crate) fn usize_of(n: u64, what: &'static str) -> Result<usize, ExportError> {
    usize::try_from(n).map_err(|cause| ExportError::Integer { cause, what, len: n })
}

#[test]
fn image_alignment_checks_mask_and_overflow() {
    assert_eq!(aligned(1, 0), None);
    assert_eq!(aligned(1, 3), None);
    assert_eq!(aligned(9, 8), Some(16));
    assert_eq!(aligned(u64::MAX, 1), Some(u64::MAX));
    assert_eq!(aligned(u64::MAX - 7, 8), Some(u64::MAX - 7));
    assert_eq!(aligned(u64::MAX - 6, 8), None);
}
