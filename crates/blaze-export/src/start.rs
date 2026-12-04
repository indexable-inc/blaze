//! The start of an exported file: what the platform's loader calls, made as code records of the
//! same form as every function's, so the layout places and completes them like any other.
//!
//! - macOS: dyld calls `LC_MAIN`'s entry as `int main(int argc, char **argv, char **envp, char
//!   **apple)` and passes what it returns to `exit` (`<mach-o/loader.h>`, `entry_point_command`).
//!   A `CMain` program's `main` is that entry itself; the other forms get a wrapper.
//! - Linux: the kernel and `ld-linux-aarch64.so.1` jump to `e_entry` with `sp` at `argc` and the
//!   loader's finalizer in `x0` (the AArch64 ELF ABI's process start). `_start` hands glibc's
//!   `__libc_start_main(main, argc, argv, init, fini, rtld_fini, stack_end)` the C-style main:
//!   `main` itself for `CMain`, else the same wrapper as macOS's. Its order of arguments is
//!   glibc's sysdeps/aarch64/start.S's (to verify by the Linux run test).
//!
//! The wrapper for `RustMain` calls `main` and returns 0; for `LangStart` it calls
//! `lang_start(main, argc, argv, sigpipe)` and returns its value. `sigpipe` is 0, the library's
//! `sigpipe::DEFAULT` (to verify against the pinned library's library/std/src/rt.rs and
//! sys/pal/unix: the value the compiler passes when no `#[unix_sigpipe]` is written).

use blaze_code::a64::{self, BLR_X16, LDP_FP_LR, MOV_FP_SP, RET, Reg, STP_FP_LR};
use blaze_code::image::ImageError;
use blaze_code::place::PlaceError;
use blaze_code::record::{CodeRecord, CodeView, Site, SiteKind, Space, Symbol, Target};
use blaze_ids::Hasher;
use blaze_own::{AVec, Alloc, Vec};
use blaze_tier::record::{Emitted, Reloc, RelocKind, declare, encode, seal};

use crate::error::ExportError;
use crate::input::{Entry, Platform, TlsRuntime};
use crate::optimized::StartBound;

const START_DOMAIN: &str = "blaze-export start 1";

// The words blaze_code::a64 encodes come from it (its one home); the rest stay written out.
const X0: Reg = Reg::new(0);
const X1: Reg = Reg::new(1);
const X2: Reg = Reg::new(2);
const X3: Reg = Reg::new(3);
const STP_FP_LR_32: u32 = a64::stp_pre(Reg::FP, Reg::LR, Reg::SP, -32).unwrap(); // stp x29, x30, [sp, #-32]!
const STP_FP_LR_48: u32 = a64::stp_pre(Reg::FP, Reg::LR, Reg::SP, -48).unwrap(); // stp x29, x30, [sp, #-48]!
const LDP_FP_LR_32: u32 = a64::ldp_post(Reg::FP, Reg::LR, Reg::SP, 32).unwrap(); // ldp x29, x30, [sp], #32
const LDP_FP_LR_48: u32 = a64::ldp_post(Reg::FP, Reg::LR, Reg::SP, 48).unwrap(); // ldp x29, x30, [sp], #48
const STP_X0_X1_SP_16: u32 = a64::stp(X0, X1, Reg::SP, 16).unwrap(); // stp x0, x1, [sp, #16]
const STP_X2_X3_SP_32: u32 = a64::stp(X2, X3, Reg::SP, 32).unwrap(); // stp x2, x3, [sp, #32]
const LDP_X0_X1_SP_16: u32 = a64::ldp(X0, X1, Reg::SP, 16).unwrap(); // ldp x0, x1, [sp, #16]
const LDP_X1_X2_SP_16: u32 = a64::ldp(X1, X2, Reg::SP, 16).unwrap(); // ldp x1, x2, [sp, #16]
const LDP_X2_X3_SP_32: u32 = a64::ldp(X2, X3, Reg::SP, 32).unwrap(); // ldp x2, x3, [sp, #32]
const MOV_W0_0: u32 = a64::movz_w(X0, 0, 0); // mov w0, #0
const MOV_W3_0: u32 = a64::movz_w(X3, 0, 0); // mov w3, #0
const MOV_X2_X1: u32 = a64::mov(X2, X1); // mov x2, x1
const SXTW_X1_W0: u32 = 0x9340_7C01; // sxtw x1, w0 (sign-extend C `int argc` to `isize`)
const SXTW_X1_W1: u32 = 0x9340_7C21; // sxtw x1, w1 (sign-extend C `int argc` to `isize`)
const ADRP_X0: u32 = 0x9000_0000; // adrp x0, _
const LDR_X0: u32 = 0xF940_0000; // ldr x0, [x0, _]
const ADRP_X1: u32 = 0x9000_0001; // adrp x1, _
const LDR_X1: u32 = 0xF940_0021; // ldr x1, [x1, _]
const LDR_X1_X0: u32 = 0xF940_0001; // ldr x1, [x0]
const LSL_X1_3: u32 = 0xD37D_F021; // lsl x1, x1, #3 (ubfm x1, x1, #61, #60)
const STR_X1_X0_8: u32 = 0xF900_0401; // str x1, [x0, #8]
const CBZ_W0_8: u32 = 0x3400_0040; // cbz w0, +8
const BRK_KEY_CREATE_FAILED: u32 = 0xD420_0000 | (blaze_code::trap::KEY_CREATE_FAILED << 5);
const ADRP_X16: u32 = 0x9000_0010; // adrp x16, _
const LDR_X16: u32 = 0xF940_0210; // ldr x16, [x16, _]
const MOV_X29_0: u32 = a64::movz(Reg::FP, 0, 0); // mov x29, #0
const MOV_X30_0: u32 = a64::movz(Reg::LR, 0, 0); // mov x30, #0
const MOV_X5_X0: u32 = a64::mov(Reg::new(5), X0); // mov x5, x0 (the loader's finalizer)
const LDR_X1_SP: u32 = 0xF940_03E1; // ldr x1, [sp] (argc)
const ADD_X2_SP_8: u32 = 0x9100_23E2; // add x2, sp, #8 (argv)
const MOV_X6_SP: u32 = a64::mov_sp(Reg::new(6), Reg::SP); // mov x6, sp (stack_end)
const MOV_X3_0: u32 = a64::movz(X3, 0, 0); // mov x3, #0 (init: none)
const MOV_X4_0: u32 = a64::movz(Reg::new(4), 0, 0); // mov x4, #0 (fini: none)
const BRK_0: u32 = a64::brk(0); // brk #0: `__libc_start_main` never returns

/// The start's records, encoded, and the one the loader enters.
pub struct Start<'a> {
    /// Each made record's symbol and encoded bytes, read with [`CodeView::read`].
    pub records: AVec<'a, (Symbol, AVec<'a, u8>)>,
    /// What the file's entry is: a made record's symbol, or the program's `main` itself.
    pub entry: Symbol,
    /// On macOS, when the program uses Rust thread-locals, the `__mod_init_func` initializer
    /// symbol (`tls_init`) that creates the pthread key and writes `DESC.root` before `main` and
    /// before any native static constructors. `None` when there is no TLS or on Linux (where the
    /// start wrapper calls `tls_init` directly).
    pub tls_init: Option<Symbol>,
}

impl<'a> Start<'a> {
    /// The made records as functions to place, read in place.
    pub fn views(&self) -> impl Iterator<Item = (Symbol, CodeView<'_>)> {
        self.records.iter().map(|(symbol, bytes)| match CodeView::read(bytes) {
            Ok(view) => (*symbol, view),
            Err(_) => unreachable!("a start record was sealed and encoded by `start` just now"),
        })
    }
}

/// The symbol of a made start record: its own domain, so no program symbol can equal it.
pub fn start_symbol(what: &str) -> Symbol {
    Symbol(Hasher::new(START_DOMAIN).update(what.as_bytes()).finish().0)
}

fn func(symbol: Symbol) -> Target {
    Target { space: Space::Func, symbol }
}

/// Code of `insts` with sites `(at, kind, target)`, sealed and encoded.
fn made<'a>(insts: &[u32], sites: &[(u32, SiteKind, Target)], outside: Option<(u32, &str)>, alloc: Alloc<'a>) -> Result<AVec<'a, u8>, ExportError> {
    let mut r = CodeRecord::new_in(alloc);
    for &inst in insts {
        r.code.extend_from_slice(&inst.to_le_bytes());
    }
    for &(at, kind, target) in sites {
        let index = r.target(target);
        r.sites.push(Site { at, kind, target: index, addend: 0 });
    }
    if let Some((at, name)) = outside {
        let index = r.outside(name);
        r.sites.push(Site { at, kind: SiteKind::Call, target: index, addend: 0 });
    }
    let sealed = r.seal().map_err(ExportError::StartRecord)?;
    let mut out = Vec::new_in(alloc);
    sealed.encode(&mut out);
    Ok(out)
}

fn static_target(symbol: Symbol) -> Target {
    Target { space: Space::Static, symbol }
}

/// The thread-local startup initializer: calls `pthread_key_create(&DESC.key, ender)`, traps on
/// failure (`KEY_CREATE_FAILED`), and on macOS writes `DESC.root = DESC.key * 8` (on Linux,
/// `DESC.root` is statically initialized to the `PT_TLS` root offset with `ROOT_OWN` set).
fn tls_init_record<'a>(tls: TlsRuntime, platform: Platform, alloc: Alloc<'a>) -> Result<AVec<'a, u8>, ExportError> {
    let desc = static_target(tls.descriptor);
    let ender = func(tls.ender);
    match platform {
        Platform::MacosArm64 => {
            let code = [
                STP_FP_LR,             // 0
                MOV_FP_SP,             // 4
                ADRP_X0,               // 8: &DESC
                LDR_X0,                // 12
                ADRP_X1,               // 16: &ender
                LDR_X1,                // 20
                ADRP_X16,              // 24: pthread_key_create
                LDR_X16,               // 28
                BLR_X16,               // 32
                CBZ_W0_8,              // 36
                BRK_KEY_CREATE_FAILED, // 40
                ADRP_X0,               // 44: &DESC
                LDR_X0,                // 48
                LDR_X1_X0,             // 52: x1 = DESC.key
                LSL_X1_3,              // 56: x1 = key * 8
                STR_X1_X0_8,           // 60: DESC.root = key * 8
                LDP_FP_LR,             // 64
                RET,                   // 68
            ];
            let sites = [(8, SiteKind::Load, desc), (16, SiteKind::Load, ender), (44, SiteKind::Load, desc)];
            made(&code, &sites, Some((24, "pthread_key_create")), alloc)
        }
        Platform::LinuxArm64 => {
            let code = [
                STP_FP_LR,             // 0
                MOV_FP_SP,             // 4
                ADRP_X0,               // 8: &DESC
                LDR_X0,                // 12
                ADRP_X1,               // 16: &ender
                LDR_X1,                // 20
                ADRP_X16,              // 24: pthread_key_create
                LDR_X16,               // 28
                BLR_X16,               // 32
                CBZ_W0_8,              // 36
                BRK_KEY_CREATE_FAILED, // 40
                LDP_FP_LR,             // 44
                RET,                   // 48
            ];
            let sites = [(8, SiteKind::Load, desc), (16, SiteKind::Load, ender)];
            made(&code, &sites, Some((24, "pthread_key_create")), alloc)
        }
        Platform::LinuxX86_64 => Err(ExportError::Place(PlaceError::Site(ImageError::NotInstruction {
            symbol: tls.descriptor,
            at: 0,
            want: "bzcode02 record via export_optimized for x86-64 (bzcode01 start sites are arm64-only)",
        }))),
    }
}

/// Builds only the `tls_init` record for a shared library (`export_dylib_par`), without any
/// executable `main` wrapper or `_start` stub. Both Mach-O (`__mod_init_func`) and ELF
/// (`DT_INIT_ARRAY`) run it automatically during `dlopen`.
pub(crate) fn tls_init_only<'a>(tls: TlsRuntime, platform: Platform, alloc: Alloc<'a>) -> Result<(Symbol, AVec<'a, u8>), ExportError> {
    let init_sym = start_symbol("tls_init");
    let bytes = tls_init_record(tls, platform, alloc)?;
    Ok((init_sym, bytes))
}

/// The wrapper with dyld's (and `__libc_start_main`'s) C main signature, for the forms that need
/// one; `None` for `CMain` with no `init` call, whose `main` is that already.
fn wrapper<'a>(entry: Entry, init: Option<Symbol>, alloc: Alloc<'a>) -> Result<Option<AVec<'a, u8>>, ExportError> {
    match (entry, init) {
        (Entry::CMain { .. }, None) => Ok(None),
        (Entry::CMain { main }, Some(init)) => {
            let code = [
                STP_FP_LR_48,    // 0
                MOV_FP_SP,       // 4
                STP_X0_X1_SP_16, // 8
                STP_X2_X3_SP_32, // 12
                ADRP_X16,        // 16: init
                LDR_X16,         // 20
                BLR_X16,         // 24
                LDP_X0_X1_SP_16, // 28
                LDP_X2_X3_SP_32, // 32
                ADRP_X16,        // 36: main
                LDR_X16,         // 40
                BLR_X16,         // 44
                LDP_FP_LR_48,    // 48
                RET,             // 52
            ];
            let sites = [(16, SiteKind::Call, func(init)), (36, SiteKind::Call, func(main))];
            made(&code, &sites, None, alloc).map(Some)
        }
        (Entry::Hosted { start }, _) => Err(ExportError::Hosted { start }),
        (Entry::RustMain { main }, None) => {
            let code = [STP_FP_LR, MOV_FP_SP, ADRP_X16, LDR_X16, BLR_X16, MOV_W0_0, LDP_FP_LR, RET];
            made(&code, &[(8, SiteKind::Call, func(main))], None, alloc).map(Some)
        }
        (Entry::RustMain { main }, Some(init)) => {
            let code = [
                STP_FP_LR, // 0
                MOV_FP_SP, // 4
                ADRP_X16,  // 8: init
                LDR_X16,   // 12
                BLR_X16,   // 16
                ADRP_X16,  // 20: main
                LDR_X16,   // 24
                BLR_X16,   // 28
                MOV_W0_0,  // 32
                LDP_FP_LR, // 36
                RET,       // 40
            ];
            let sites = [(8, SiteKind::Call, func(init)), (20, SiteKind::Call, func(main))];
            made(&code, &sites, None, alloc).map(Some)
        }
        (Entry::LangStart { lang_start, main }, None) => {
            let code = [
                STP_FP_LR, MOV_FP_SP, MOV_X2_X1, SXTW_X1_W0, ADRP_X0, LDR_X0, MOV_W3_0, ADRP_X16, LDR_X16, BLR_X16, LDP_FP_LR, RET,
            ];
            let sites = [(16, SiteKind::Load, func(main)), (28, SiteKind::Call, func(lang_start))];
            made(&code, &sites, None, alloc).map(Some)
        }
        (Entry::LangStart { lang_start, main }, Some(init)) => {
            let code = [
                STP_FP_LR_32,    // 0
                MOV_FP_SP,       // 4
                STP_X0_X1_SP_16, // 8
                ADRP_X16,        // 12: init
                LDR_X16,         // 16
                BLR_X16,         // 20
                LDP_X1_X2_SP_16, // 24: x1 = argc (w1 valid), x2 = argv
                SXTW_X1_W1,      // 28: sign-extend C `int argc` to `isize`
                ADRP_X0,         // 32: main
                LDR_X0,          // 36
                MOV_W3_0,        // 40: sigpipe = 0
                ADRP_X16,        // 44: lang_start
                LDR_X16,         // 48
                BLR_X16,         // 52
                LDP_FP_LR_32,    // 56
                RET,             // 60
            ];
            let sites = [(12, SiteKind::Call, func(init)), (32, SiteKind::Load, func(main)), (44, SiteKind::Call, func(lang_start))];
            made(&code, &sites, None, alloc).map(Some)
        }
    }
}

/// The program's `main`, by entry form.
pub fn main_of(entry: Entry) -> Symbol {
    match entry {
        Entry::RustMain { main } | Entry::CMain { main } | Entry::LangStart { main, .. } => main,
        Entry::Hosted { start } => start,
    }
}

/// The start records `entry` needs on `platform`.
pub fn start<'a>(entry: Entry, tls: Option<TlsRuntime>, platform: Platform, alloc: Alloc<'a>) -> Result<Start<'a>, ExportError> {
    if platform == Platform::LinuxX86_64 {
        return Err(ExportError::Place(PlaceError::Site(ImageError::NotInstruction {
            symbol: main_of(entry),
            at: 0,
            want: "bzcode02 record via export_optimized for x86-64 (bzcode01 start sites are arm64-only)",
        })));
    }
    let mut records: AVec<'a, (Symbol, AVec<'a, u8>)> = Vec::new_in(alloc);
    let mut tls_init_mod = None;
    let mut wrapper_init = None;
    if let Some(tls) = tls {
        let init_sym = start_symbol("tls_init");
        records.push((init_sym, tls_init_record(tls, platform, alloc)?));
        match platform {
            Platform::MacosArm64 => tls_init_mod = Some(init_sym),
            Platform::LinuxArm64 | Platform::LinuxX86_64 => wrapper_init = Some(init_sym),
        }
    }
    let wrapper_symbol = start_symbol("wrapper");
    let c_main = match wrapper(entry, wrapper_init, alloc)? {
        Some(bytes) => {
            records.push((wrapper_symbol, bytes));
            wrapper_symbol
        }
        None => main_of(entry),
    };
    let entry = match platform {
        Platform::MacosArm64 => c_main,
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            let code = [
                MOV_X29_0, MOV_X30_0, MOV_X5_X0, LDR_X1_SP, ADD_X2_SP_8, MOV_X6_SP, ADRP_X0, LDR_X0, MOV_X3_0, MOV_X4_0, ADRP_X16,
                LDR_X16, BLR_X16, BRK_0,
            ];
            let bytes = made(&code, &[(24, SiteKind::Load, func(c_main))], Some((40, "__libc_start_main")), alloc)?;
            let symbol = start_symbol("_start");
            records.push((symbol, bytes));
            symbol
        }
    };
    Ok(Start { records, entry, tls_init: tls_init_mod })
}

/// Encoded `bzcode02` start records produced directly for System V AMD64 (`Platform::LinuxX86_64`).
pub struct StartV2<'a> {
    pub records: AVec<'a, (Symbol, AVec<'a, u8>)>,
    pub entry: Symbol,
    pub tls_init: Option<Symbol>,
}

fn made_x64<'a>(
    symbol: Symbol,
    code: &[u8],
    relocs: &[(u32, RelocKind, Target, i64)],
    outside: Option<(u32, RelocKind, &str, i64)>,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, u8>, ExportError> {
    let mut e = Emitted::new_in(alloc);
    e.code.extend_from_slice(code);
    for &(at, kind, target, addend) in relocs {
        let idx = match e.targets.iter().position(|t| *t == target) {
            Some(i) => i,
            None => {
                let i = e.targets.len();
                e.targets.push(target);
                i
            }
        };
        let target_u32 = u32::try_from(idx).map_err(|_| ExportError::TooLarge { what: "start target index", len: u64::MAX })?;
        e.relocs.push(Reloc { at, in_relro: false, kind, target: target_u32, addend });
    }
    if let Some((at, kind, name, addend)) = outside {
        let sym = Symbol::of_name(name);
        let target = Target { space: Space::Outside, symbol: sym };
        let idx = match e.targets.iter().position(|t| *t == target) {
            Some(i) => i,
            None => {
                let i = e.targets.len();
                e.targets.push(target);
                let text_at = u32::try_from(e.text.len()).map_err(|_| ExportError::TooLarge { what: "start text offset", len: u64::MAX })?;
                let text_len = u32::try_from(name.len()).map_err(|_| ExportError::TooLarge { what: "start name length", len: u64::MAX })?;
                e.text.extend_from_slice(name.as_bytes());
                e.names.push((sym, text_at, text_len));
                i
            }
        };
        let target_u32 = u32::try_from(idx).map_err(|_| ExportError::TooLarge { what: "start target index", len: u64::MAX })?;
        e.relocs.push(Reloc { at, in_relro: false, kind, target: target_u32, addend });
    }
    declare(&mut e, &StartBound).map_err(|error| ExportError::Record { symbol, error })?;
    let sealed = seal(e).map_err(|error| ExportError::Record { symbol, error })?;
    let mut out = Vec::new_in(alloc);
    encode(&sealed, &mut out);
    Ok(out)
}

/// System V AMD64 (`x86_64`) Linux `tls_init`: calls `pthread_key_create(&DESC.key, ender)` and
/// traps (`ud2`) on failure.
fn tls_init_x64<'a>(symbol: Symbol, tls: TlsRuntime, alloc: Alloc<'a>) -> Result<AVec<'a, u8>, ExportError> {
    let code: [u8; 32] = [
        0x55, // push rbp
        0x48, 0x89, 0xE5, // mov rbp, rsp
        0x48, 0x8D, 0x3D, 0, 0, 0, 0, // lea rdi, [rip + DESC]   (disp at 7)
        0x48, 0x8D, 0x35, 0, 0, 0, 0, // lea rsi, [rip + ender]  (disp at 14)
        0xFF, 0x15, 0, 0, 0, 0, // call [rip + pthread_key_create@GOTPCREL] (disp at 20)
        0x85, 0xC0, // test eax, eax
        0x74, 0x02, // jz +2
        0x0F, 0x0B, // ud2
        0x5D, // pop rbp
        0xC3, // ret
    ];
    let relocs = [
        (7, RelocKind::Pc32, static_target(tls.descriptor), -4),
        (14, RelocKind::Pc32, func(tls.ender), -4),
    ];
    made_x64(symbol, &code, &relocs, Some((20, RelocKind::GotPc32, "pthread_key_create", -4)), alloc)
}

/// System V AMD64 (`x86_64`) C-main wrapper for `entry`.
fn wrapper_x64<'a>(symbol: Symbol, entry: Entry, init: Option<Symbol>, alloc: Alloc<'a>) -> Result<Option<AVec<'a, u8>>, ExportError> {
    match (entry, init) {
        (Entry::CMain { .. }, None) => Ok(None),
        (Entry::CMain { main }, Some(init)) => {
            let code: [u8; 44] = [
                0x55, // push rbp
                0x48, 0x89, 0xE5, // mov rbp, rsp
                0x48, 0x83, 0xEC, 0x20, // sub rsp, 32
                0x48, 0x89, 0x7D, 0xF8, // mov [rbp-8], rdi
                0x48, 0x89, 0x75, 0xF0, // mov [rbp-16], rsi
                0x48, 0x89, 0x55, 0xE8, // mov [rbp-24], rdx
                0xE8, 0, 0, 0, 0, // call init (disp at 21)
                0x48, 0x8B, 0x7D, 0xF8, // mov rdi, [rbp-8]
                0x48, 0x8B, 0x75, 0xF0, // mov rsi, [rbp-16]
                0x48, 0x8B, 0x55, 0xE8, // mov rdx, [rbp-24]
                0xE8, 0, 0, 0, 0, // call main (disp at 38)
                0xC9, // leave
                0xC3, // ret
            ];
            let relocs = [
                (21, RelocKind::Pc32, func(init), -4),
                (38, RelocKind::Pc32, func(main), -4),
            ];
            made_x64(symbol, &code, &relocs, None, alloc).map(Some)
        }
        (Entry::Hosted { start }, _) => Err(ExportError::Hosted { start }),
        (Entry::RustMain { main }, None) => {
            let code: [u8; 13] = [
                0x55, // push rbp
                0x48, 0x89, 0xE5, // mov rbp, rsp
                0xE8, 0, 0, 0, 0, // call main (disp at 5)
                0x31, 0xC0, // xor eax, eax
                0x5D, // pop rbp
                0xC3, // ret
            ];
            made_x64(symbol, &code, &[(5, RelocKind::Pc32, func(main), -4)], None, alloc).map(Some)
        }
        (Entry::RustMain { main }, Some(init)) => {
            let code: [u8; 18] = [
                0x55, // push rbp
                0x48, 0x89, 0xE5, // mov rbp, rsp
                0xE8, 0, 0, 0, 0, // call init (disp at 5)
                0xE8, 0, 0, 0, 0, // call main (disp at 10)
                0x31, 0xC0, // xor eax, eax
                0x5D, // pop rbp
                0xC3, // ret
            ];
            let relocs = [
                (5, RelocKind::Pc32, func(init), -4),
                (10, RelocKind::Pc32, func(main), -4),
            ];
            made_x64(symbol, &code, &relocs, None, alloc).map(Some)
        }
        (Entry::LangStart { lang_start, main }, None) => {
            let code: [u8; 26] = [
                0x55, // push rbp
                0x48, 0x89, 0xE5, // mov rbp, rsp
                0x48, 0x89, 0xF2, // mov rdx, rsi (argv)
                0x48, 0x63, 0xF7, // movsxd rsi, edi (argc as isize)
                0x48, 0x8D, 0x3D, 0, 0, 0, 0, // lea rdi, [rip + main] (disp at 13)
                0x31, 0xC9, // xor ecx, ecx (sigpipe = 0)
                0xE8, 0, 0, 0, 0, // call lang_start (disp at 20)
                0x5D, // pop rbp
                0xC3, // ret
            ];
            let relocs = [
                (13, RelocKind::Pc32, func(main), -4),
                (20, RelocKind::Pc32, func(lang_start), -4),
            ];
            made_x64(symbol, &code, &relocs, None, alloc).map(Some)
        }
        (Entry::LangStart { lang_start, main }, Some(init)) => {
            let code: [u8; 45] = [
                0x55, // push rbp
                0x48, 0x89, 0xE5, // mov rbp, rsp
                0x48, 0x83, 0xEC, 0x10, // sub rsp, 16
                0x48, 0x89, 0x7D, 0xF8, // mov [rbp-8], rdi (argc)
                0x48, 0x89, 0x75, 0xF0, // mov [rbp-16], rsi (argv)
                0xE8, 0, 0, 0, 0, // call init (disp at 17)
                0x48, 0x63, 0x75, 0xF8, // movsxd rsi, dword ptr [rbp-8]
                0x48, 0x8B, 0x55, 0xF0, // mov rdx, [rbp-16]
                0x48, 0x8D, 0x3D, 0, 0, 0, 0, // lea rdi, [rip + main] (disp at 32)
                0x31, 0xC9, // xor ecx, ecx (sigpipe = 0)
                0xE8, 0, 0, 0, 0, // call lang_start (disp at 39)
                0xC9, // leave
                0xC3, // ret
            ];
            let relocs = [
                (17, RelocKind::Pc32, func(init), -4),
                (32, RelocKind::Pc32, func(main), -4),
                (39, RelocKind::Pc32, func(lang_start), -4),
            ];
            made_x64(symbol, &code, &relocs, None, alloc).map(Some)
        }
    }
}

/// System V AMD64 (`x86_64`) Linux `_start` + optional wrapper + optional `tls_init` as `bzcode02`
/// records (glibc `sysdeps/x86_64/start.S` ABI).
pub fn start_x86_64<'a>(entry: Entry, tls: Option<TlsRuntime>, alloc: Alloc<'a>) -> Result<StartV2<'a>, ExportError> {
    let mut records: AVec<'a, (Symbol, AVec<'a, u8>)> = Vec::new_in(alloc);
    let mut wrapper_init = None;
    if let Some(tls) = tls {
        let init_sym = start_symbol("tls_init");
        records.push((init_sym, tls_init_x64(init_sym, tls, alloc)?));
        wrapper_init = Some(init_sym);
    }
    let wrapper_symbol = start_symbol("wrapper");
    let c_main = match wrapper_x64(wrapper_symbol, entry, wrapper_init, alloc)? {
        Some(bytes) => {
            records.push((wrapper_symbol, bytes));
            wrapper_symbol
        }
        None => main_of(entry),
    };
    let start_sym = start_symbol("_start");
    let code: [u8; 35] = [
        0x31, 0xED, // xor ebp, ebp
        0x49, 0x89, 0xD1, // mov r9, rdx (rtld_fini)
        0x5E, // pop rsi (argc)
        0x48, 0x89, 0xE2, // mov rdx, rsp (argv)
        0x48, 0x83, 0xE4, 0xF0, // and rsp, -16
        0x50, // push rax (padding)
        0x54, // push rsp (stack_end)
        0x45, 0x31, 0xC0, // xor r8d, r8d (fini = NULL)
        0x31, 0xC9, // xor ecx, ecx (init = NULL)
        0x48, 0x8D, 0x3D, 0, 0, 0, 0, // lea rdi, [rip + c_main] (disp at 23)
        0xFF, 0x15, 0, 0, 0, 0, // call [rip + __libc_start_main@GOTPCREL] (disp at 29)
        0x0F, 0x0B, // ud2
    ];
    let bytes = made_x64(
        start_sym,
        &code,
        &[(23, RelocKind::Pc32, func(c_main), -4)],
        Some((29, RelocKind::GotPc32, "__libc_start_main", -4)),
        alloc,
    )?;
    records.push((start_sym, bytes));
    Ok(StartV2 { records, entry: start_sym, tls_init: None })
}
