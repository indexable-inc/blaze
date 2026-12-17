//! What an export is given: the program's reached functions as code records, its data (statics
//! and vtables), how it starts, its panic strategy and, when there is one, the profile earlier
//! runs left. Everything here is borrowed: the caller holds the records (read in place from the
//! store) and the export keeps nothing.

use blaze_code::record::{Symbol, Target};
#[cfg(feature = "native")]
pub use blaze_native::image::Image;

/// Uninhabited, zero-size native input when native image support is disabled.
/// Retains `RecordsProgramIn { natives: None, .. }` for bootstrap callers.
#[cfg(not(feature = "native"))]
#[derive(Clone, Copy)]
pub struct Image<'r> {
    never: core::convert::Infallible,
    marker: core::marker::PhantomData<&'r ()>,
}

/// Native writer input is uninhabited without the `native` feature.
#[cfg(not(feature = "native"))]
pub type NoNative<'r> = Image<'r>;
use blaze_tier::record::RecordView;

/// The tier a function's record was made at. The frame (bottom.md, section 11) says an export is
/// "at the optimized tier"; until that tier makes records on the new layer the export takes the
/// records it is given and says which tier each is at ([`crate::Exported::tiers`]), never more.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Tier {
    /// blaze-emit's baseline: what a run makes first.
    Fast,
    /// The background tier, optimizing across functions.
    Optimized,
}

/// One reached function instance (`bzcode10` [`RecordView`]): its symbol, its sealed record read
/// in place (checked once by `blaze_tier::record::read`), and the tier that made the record.
#[derive(Clone, Copy)]
pub struct RecordFunction<'r> {
    pub symbol: Symbol,
    pub record: RecordView<'r>,
    pub tier: Tier,
}

/// Where a datum lives once the program has started.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DataPlace {
    /// Never written after the loader's fixups (a vtable, an immutable static without interior
    /// mutability): in the region the loader makes read-only (`__DATA_CONST`, `PT_GNU_RELRO`).
    ReadOnly,
    /// Written by the program (`static mut`, a static with interior mutability).
    Writable,
    /// Writable, every byte zero at start, `len` bytes: no bytes in the file (`__bss`, an ELF
    /// load's memory past its file bytes). Its `bytes` and `words` are empty.
    Zeroed { len: u64 },
}

/// An address-holding word of a datum: at byte `at` (8-aligned), the address of `target` plus
/// `addend`, or, with `target: None`, of this datum's own byte `addend`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DataWord {
    pub at: u32,
    pub target: Option<Target>,
    pub addend: i64,
}

/// A static, vtable, or thread-local template, by the target the records name it with
/// ([`Space::Static`], [`Space::Vtable`], or [`Space::Tls`]), with its first bytes and the words
/// in them the loader fills. For [`Space::Tls`], `bytes` (under `ReadOnly` or `Writable`) are the
/// initial template copied into each thread's allocation on first touch, and `Zeroed { len }`
/// describes a zero-initialized thread-local with no file bytes.
///
/// [`Space::Static`]: blaze_code::record::Space::Static
/// [`Space::Vtable`]: blaze_code::record::Space::Vtable
/// [`Space::Tls`]: blaze_code::record::Space::Tls
#[derive(Clone, Copy)]
pub struct Data<'r> {
    pub target: Target,
    pub bytes: &'r [u8],
    /// A power of two, at most a page (8192 bytes for Windows ARM64 TLS).
    pub align: u32,
    /// Sorted by `at`, not overlapping.
    pub words: &'r [DataWord],
    /// C symbol names for any `Space::Outside` targets named by `words`.
    pub outside: &'r [(Symbol, &'r str)],
    pub place: DataPlace,
}

/// How the program is entered, from `main`'s signature (blaze-ladder run.rs `entry_shape` reads
/// the same three forms for a run).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Entry {
    /// `fn main()` with the Rust ABI, called as a run calls it today: no `lang_start`. The start
    /// stub calls it and returns 0.
    RustMain { main: Symbol },
    /// `extern "C" fn main() -> i32` under `#![no_main]`: its value is the exit status.
    CMain { main: Symbol },
    /// `main` through the library's `#[lang = "start"]` function
    /// (`lang_start::<T>(main: fn() -> T, argc: isize, argv: *const *const u8, sigpipe: u8) ->
    /// isize`, the pinned library's library/std/src/rt.rs), when the program's reach includes it.
    LangStart { lang_start: Symbol, main: Symbol },
    /// bstd's hosted entry (`bstd_hosted_start(*const HostTable) -> i32`): its table is the
    /// launcher's, which an exported file does not have yet. Refused by name.
    Hosted { start: Symbol },
}

/// The program's panic strategy, from its profile (`panic = "unwind"` is Rust's default).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Panic {
    Unwind,
    Abort,
}

/// What earlier runs observed (run.md, "Export takes what runs observed"). An input like any
/// other: its digest is part of the exported file's identity, and the export says which profile
/// it used. Today it orders functions only: `hot` first, in the order given, then the rest by
/// the call graph. Nothing fills it yet; `None` exports without one.
#[derive(Clone, Copy)]
pub struct Profile<'p> {
    /// The merged profile record's digest.
    pub digest: [u8; 32],
    /// Functions the runs saw, hottest first. A symbol not in the program is ignored by the
    /// order, never an error: a profile outlives the code it saw.
    pub hot: &'p [Symbol],
}

/// Linux ELF64 executable linking mode.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub enum ElfLinkMode {
    /// Dynamic PIE (`PT_INTERP`, `DT_NEEDED` for `libc.so.6`/`libm.so.6`/`libgcc_s.so.1`,
    /// entered through glibc `__libc_start_main`). Default, preserving existing behavior.
    #[default]
    DynamicGlibc,
    /// Self-contained static-PIE (`ET_DYN` with zero `PT_INTERP`, zero `DT_NEEDED`, zero external
    /// undefined dynamic symbols, and a pure-machine-code `_start` stub that applies all
    /// `R_*_RELATIVE` self-relocations against the runtime load bias before entering the program
    /// and invoking raw Linux `exit_group`).
    StaticPie,
}

/// The file form written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Platform {
    /// Mach-O `MH_EXECUTE` / `MH_DYLIB`, position-independent, arm64, ad-hoc signed.
    MacosArm64,
    /// ELF `ET_DYN` (PIE / shared library), AArch64, glibc's dynamic loader.
    LinuxArm64,
    /// ELF `ET_DYN` (PIE / shared library), x86-64 (System V AMD64), glibc's dynamic loader.
    LinuxX86_64,
    /// PE32+ executable / DLL (`IMAGE_FILE_MACHINE_AMD64`), x86-64 Windows MSVC.
    WindowsX86_64,
    /// PE32+ executable / DLL (`IMAGE_FILE_MACHINE_ARM64`), AArch64 Windows MSVC.
    WindowsArm64,
}

impl Platform {
    /// The page a layout aligns its regions to: 16 KiB on macOS on arm64; on Linux arm64
    /// 64 KiB (arm64 max kernel page); on Linux x86-64 and Windows PE32+ 4 KiB.
    pub fn page(self) -> u64 {
        match self {
            Platform::MacosArm64 => 0x4000,
            Platform::LinuxArm64 => 0x1_0000,
            Platform::LinuxX86_64 | Platform::WindowsX86_64 | Platform::WindowsArm64 => 0x1000,
        }
    }

    /// Whether this platform writes a Linux ELF64 image.
    pub const fn is_linux(self) -> bool {
        matches!(self, Platform::LinuxArm64 | Platform::LinuxX86_64)
    }

    /// Whether this platform writes a Windows PE32+ image.
    pub const fn is_windows(self) -> bool {
        matches!(self, Platform::WindowsX86_64 | Platform::WindowsArm64)
    }

    /// Whether this platform targets 64-bit x86 (`x86_64`).
    pub const fn is_x86_64(self) -> bool {
        matches!(self, Platform::LinuxX86_64 | Platform::WindowsX86_64)
    }
}

/// A C name the program exports (`#[no_mangle]`: the identifier; `#[export_name = ".."]`: the
/// string; Reference, abi), without a platform's prefix, and the function it names. The native
/// image's words (C calling Rust) are found by it (native_merge.rs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CExport<'r> {
    pub name: &'r [u8],
    pub symbol: Symbol,
}

/// A Rust static placed in an initializer section (`#[link_section = ".init_array"]`,
/// `".init_array.<priority>"`, or `"__DATA,__mod_init_func"`). Its `Space::Static` datum in
/// [`ProgramIn::data`] holds one or more 8-byte function pointers (`DataWord`s); the export sorts
/// all Rust initializers by `(priority.unwrap_or(u32::MAX), symbol)` and places them into ELF
/// `DT_INIT_ARRAY` / `DT_INIT_ARRAYSZ` or Mach-O `__DATA_CONST,__mod_init_func` so the platform
/// loader calls them before `main`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct InitStatic {
    pub symbol: Symbol,
    /// Ascending numeric priority from `.init_array.<N>` (`0..=65535`); `None` for unsuffixed
    /// `.init_array` or Mach-O `__mod_init_func` (runs after all prioritized entries).
    pub priority: Option<u32>,
}

/// A Rust static placed in a custom `#[link_section = "..."]` section (e.g. ELF `"linkme_ITEMS"`
/// or Mach-O `"__DATA,__linkme"` / `"__DATA,__linkme,regular,no_dead_strip"`).
///
/// All statics naming the same `(segment, section)` are laid out contiguously in deterministic
/// symbol order so linker-synthesized section boundary symbols (`__start_<sec>` / `__stop_<sec>`
/// on ELF; `section$start$<SEG>$<SEC>` / `section$end$<SEG>$<SEC>` with optional leading `\x01`
/// or `_` on Mach-O) bracket the exact merged element array.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SectionStatic<'r> {
    pub symbol: Symbol,
    /// Raw `#[link_section = "..."]` attribute value.
    pub section: &'r str,
}

/// The program's thread-local runtime symbols (`blaze_code::tls`, THREADS.md D2), when the
/// program has Rust thread-locals ([`Space::Tls`]): `descriptor` is the `Space::Static` symbol
/// the code records name for the program-wide 40-byte `Desc` (which `blaze-export` synthesizes
/// in writable data, together with its `VarRow` table, index words and startup initializer);
/// `ender` is the `pthread_key_create` destructor function among `functions`.
///
/// [`Space::Tls`]: blaze_code::record::Space::Tls
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TlsRuntime {
    pub descriptor: Symbol,
    pub ender: Symbol,
}

/// Default compiler provenance stamp embedded in exported Mach-O (`__TEXT,__blaze_ver`) and ELF
/// (`.comment`) images when [`ProgramIn::producer`] is `None`. Contains no host paths or
/// timestamps so output bytes stay bit-for-bit deterministic across machines.
pub const DEFAULT_PRODUCER: &str = "blaze 0.0.0";

/// One export's whole input over unified `bzcode10` ([`RecordView`]) records: supports ARM64
/// (macOS Mach-O / Linux ELF / Windows PE32+) and x86-64 (Linux ELF / Windows PE32+), direct
/// `Branch26` / `Pc32` calls, GOT call-triple and `GOTPCRELX` relaxation, loop poll NOP-ing,
/// native C archive merging, custom sections, `.init_array`, symbol tables, and parallel linking.
#[derive(Clone, Copy)]
pub struct RecordsProgramIn<'r> {
    pub name: &'r str,
    pub functions: &'r [RecordFunction<'r>],
    pub data: &'r [Data<'r>],
    pub entry: Entry,
    pub panic: Panic,
    pub personality: Option<Symbol>,
    pub tls: Option<TlsRuntime>,
    pub profile: Option<Profile<'r>>,
    pub natives: Option<&'r Image<'r>>,
    pub exports: &'r [CExport<'r>],
    pub inits: &'r [InitStatic],
    pub bootstrap_init: Option<Symbol>,
    pub symbol_names: &'r [(Symbol, &'r str)],
    pub producer: Option<&'r str>,
}
