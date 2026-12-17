//! The start of an exported file: what the platform's loader calls, made as `bzcode10` code
//! records of the same form as every function's, so the layout places and completes them like
//! any other.
//!
//! - macOS: dyld calls `LC_MAIN`'s entry as `int main(int argc, char **argv, char **envp, char
//!   **apple)` and passes what it returns to `exit` (`<mach-o/loader.h>`, `entry_point_command`).
//!   A `CMain` program's `main` is that entry itself; the other forms get a wrapper.
//! - Linux AArch64: the kernel and `ld-linux-aarch64.so.1` jump to `e_entry` with `sp` at `argc`
//!   and the loader's finalizer in `x0`. `_start` hands glibc's
//!   `__libc_start_main(main, argc, argv, init, fini, rtld_fini, stack_end)` the C-style main:
//!   `main` itself for `CMain`, else the same wrapper as macOS's.
//! - Linux x86-64: the kernel and `ld-linux-x86-64.so.2` jump to `e_entry` with `[rsp] == argc`,
//!   `rsp + 8 == argv`, and `rdx == rtld_fini` (glibc `sysdeps/x86_64/start.S` ABI).
//! - Windows ARM64: parse the process command line as UTF-16 and pass UTF-8 arguments to
//!   `CMain` and `LangStart`. The no-argument Rust entry skips command-line processing.
//!
//! The wrapper for `RustMain` calls `main` and returns 0; for `LangStart` it calls
//! `lang_start(main, argc, argv, sigpipe)` and returns its value. `sigpipe` is 0, the library's
//! `sigpipe::DEFAULT`.

use blaze_code::a64::{self, BLR_X16, LDP_FP_LR, MOV_FP_SP, RET, Reg, STP_FP_LR};
use blaze_code::record::{Space, Symbol, Target};
use blaze_ids::Hasher;
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_tier::record::{Declare, DeclaredKind, Declares, Emitted, RecordView, Reloc, RelocKind, declare, encoded, read, seal};

use crate::error::ExportError;
use crate::input::{ElfLinkMode, Entry, Platform, TlsRuntime};

/// Sentinel magic for the 40-byte static-PIE `_start` descriptor (`[link_start_vaddr, rela_vaddr,
/// rela_len, init_array_vaddr, init_array_len]`), verified and overwritten in-place by `elf.rs`.
pub(crate) const STATIC_PIE_DESC_MAGIC: [u64; 5] = [
    0x425A_5350_4945_0001,
    0x425A_5350_4945_0002,
    0x425A_5350_4945_0003,
    0x425A_5350_4945_0004,
    0x425A_5350_4945_0005,
];
/// Byte offset of the 40-byte descriptor inside the AArch64 static-PIE `_start` record.
pub(crate) const STATIC_PIE_DESC_OFF_A64: usize = 200;
/// Byte offset of the 40-byte descriptor inside the x86-64 static-PIE `_start` record.
pub(crate) const STATIC_PIE_DESC_OFF_X64: usize = 168;

const START_DOMAIN: &str = "blaze-export start 1";

// The words blaze_code::a64 encodes come from it (its one home); the rest stay written out.
const X0: Reg = Reg::new(0);
const X1: Reg = Reg::new(1);
const X2: Reg = Reg::new(2);
const X3: Reg = Reg::new(3);

const fn pair_instruction(word: Option<u32>, magnitude: u64) -> Result<u32, ExportError> {
    match word {
        Some(word) => Ok(word),
        None => Err(ExportError::TooLarge { what: "ARM64 load/store pair offset", len: magnitude }),
    }
}

const STP_FP_LR_32: Result<u32, ExportError> = pair_instruction(a64::stp_pre(Reg::FP, Reg::LR, Reg::SP, -32), 32);
const STP_FP_LR_48: Result<u32, ExportError> = pair_instruction(a64::stp_pre(Reg::FP, Reg::LR, Reg::SP, -48), 48);
const LDP_FP_LR_32: Result<u32, ExportError> = pair_instruction(a64::ldp_post(Reg::FP, Reg::LR, Reg::SP, 32), 32);
const LDP_FP_LR_48: Result<u32, ExportError> = pair_instruction(a64::ldp_post(Reg::FP, Reg::LR, Reg::SP, 48), 48);
const STP_X0_X1_SP_16: Result<u32, ExportError> = pair_instruction(a64::stp(X0, X1, Reg::SP, 16), 16);
const STP_X2_X3_SP_32: Result<u32, ExportError> = pair_instruction(a64::stp(X2, X3, Reg::SP, 32), 32);
const LDP_X0_X1_SP_16: Result<u32, ExportError> = pair_instruction(a64::ldp(X0, X1, Reg::SP, 16), 16);
const LDP_X1_X2_SP_16: Result<u32, ExportError> = pair_instruction(a64::ldp(X1, X2, Reg::SP, 16), 16);
const LDP_X2_X3_SP_32: Result<u32, ExportError> = pair_instruction(a64::ldp(X2, X3, Reg::SP, 32), 32);
const MOV_W0_0: u32 = a64::movz_w(X0, 0, 0); // mov w0, #0
const MOV_X1_0: u32 = a64::movz(X1, 0, 0); // mov x1, #0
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

/// The start records' declarer: each fn they name is bound by this export (`main`, `lang_start`,
/// `ender`, a start piece), and the synthesized TLS descriptor static is declared as
/// `TlsDescriptor`; they name nothing else in the program, so any other target is refused by
/// `declare`, by name.
pub struct StartBound;

impl Declares for StartBound {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        match t.space {
            Space::Func => Some(Declare { kind: DeclaredKind::Bound, item: 0, name: &[] }),
            Space::Static => Some(Declare { kind: DeclaredKind::TlsDescriptor, item: 0, name: &[] }),
            Space::Vtable | Space::Tls | Space::Outside | Space::WeakOutside => None,
        }
    }
}

/// The start's `bzcode10` records, encoded, and the one the loader enters.
#[blaze::linear]
pub struct Start {
    /// Each made record's symbol and encoded `bzcode10` bytes, read with [`blaze_tier::record::read`].
    pub records: Vec<(Symbol, Vec<u8>)>,
    /// What the file's entry is: a made record's symbol, or the program's `main` itself.
    pub entry: Symbol,
    /// On macOS, when the program uses Rust thread-locals, the `__mod_init_func` initializer
    /// symbol (`tls_init`) that creates the pthread key and writes `DESC.root` before `main` and
    /// before any native static constructors. `None` when there is no TLS or on Linux (where the
    /// start wrapper calls `tls_init` directly).
    pub tls_init: Option<Symbol>,
}

impl Start {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        free_records(self.records, alloc);
    }

    /// Read the valid prefix of the made records. If the public record bytes have
    /// been modified, use [`Self::try_views`] to diagnose the first invalid record.
    pub fn views(&self) -> impl Iterator<Item = (Symbol, RecordView<'_>)> {
        self.try_views().map_while(|result| match result {
            Ok(pair) => Some(pair),
            Err(_) => None,
        }).fuse()
    }

    /// Decode each record in place, retaining its symbol on a format error.
    pub fn try_views(&self) -> impl Iterator<Item = Result<(Symbol, RecordView<'_>), ExportError>> {
        self.records.iter().map(|(symbol, bytes)| {
            read(bytes)
                .map(|view| (*symbol, view))
                .map_err(|error| ExportError::Record { symbol: *symbol, error })
        })
    }
}

fn free_records(#[blaze::consumes] records: Vec<(Symbol, Vec<u8>)>, alloc: Alloc<'_>) {
    records.drop_with_fn(alloc, |(_, bytes)| bytes.drop_with(alloc));
}

/// The symbol of a made start record: its own domain, so no program symbol can equal it.
pub fn start_symbol(what: &str) -> Symbol {
    Symbol(Hasher::new(START_DOMAIN).update(what.as_bytes()).finish().0)
}

fn func(symbol: Symbol) -> Target {
    Target { space: Space::Func, symbol }
}

fn static_target(symbol: Symbol) -> Target {
    Target { space: Space::Static, symbol }
}

fn push_target(e: &mut Emitted<'_>, target: Target) -> Result<u32, ExportError> using alloc: Alloc<'_> {
    let idx = match e.targets.iter().position(|t| *t == target) {
        Some(i) => i,
        None => {
            let i = e.targets.len();
            e.targets.push(target);
            i
        }
    };
    u32::try_from(idx).map_err(|cause| ExportError::Integer { cause, what: "start target index", len: crate::par::usize_to_u64(idx) })
}

fn push_outside(e: &mut Emitted<'_>, name: &str) -> Result<u32, ExportError> using alloc: Alloc<'_> {
    let sym = Symbol::of_name(name);
    let target = Target { space: Space::Outside, symbol: sym };
    let idx = match e.targets.iter().position(|t| *t == target) {
        Some(i) => i,
        None => {
            let i = e.targets.len();
            e.targets.push(target);
            let text_at = u32::try_from(e.text.len()).map_err(|cause| ExportError::Integer { cause, what: "start text offset", len: crate::par::usize_to_u64(e.text.len()) })?;
            let text_len = u32::try_from(name.len()).map_err(|cause| ExportError::Integer { cause, what: "start name length", len: crate::par::usize_to_u64(name.len()) })?;
            e.text.extend_from_slice(name.as_bytes());
            e.names.push((sym, text_at, text_len));
            i
        }
    };
    u32::try_from(idx).map_err(|cause| ExportError::Integer { cause, what: "start target index", len: crate::par::usize_to_u64(idx) })
}

fn finish_start(symbol: Symbol, mut e: Emitted<'_>) -> Result<Vec<u8>, ExportError> using alloc: Alloc<'_> {
    e.relocs.sort_by_key(|r| (r.in_relro, r.at));
    declare(&mut e, &StartBound).map_err(|error| ExportError::Record { symbol, error })?;
    let sealed = seal(e).map_err(|error| ExportError::Record { symbol, error })?;
    Ok(encoded(&sealed, alloc).into_vec())
}

/// AArch64 `bzcode10` start record from `insts`, GOT-pair sites `(at, target)`, and
/// outside GOT-pair sites `(at, name)`.
fn made_a64(
    symbol: Symbol,
    insts: &[u32],
    sites: &[(u32, Target)],
    outside: &[(u32, &str)],
) -> Result<Vec<u8>, ExportError> using alloc: Alloc<'_> {
    let mut e = Emitted::new_in(alloc);
    for &inst in insts {
        e.code.extend_from_slice(&inst.to_le_bytes());
    }
    for &(at, target) in sites {
        let idx = push_target(&mut e, target)?;
        e.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: idx, addend: 0 });
        e.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: idx, addend: 0 });
    }
    for &(at, name) in outside {
        let idx = push_outside(&mut e, name)?;
        e.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: idx, addend: 0 });
        e.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: idx, addend: 0 });
    }
    finish_start(symbol, e)
}

/// System V AMD64 (`x86_64`) `bzcode10` start record from raw code bytes and relocations.
fn made_x64(
    symbol: Symbol,
    code: &[u8],
    relocs: &[(u32, RelocKind, Target, i64)],
    outside: Option<(u32, RelocKind, &str, i64)>,
) -> Result<Vec<u8>, ExportError> using alloc: Alloc<'_> {
    let mut e = Emitted::new_in(alloc);
    e.code.extend_from_slice(code);
    for &(at, kind, target, addend) in relocs {
        let idx = push_target(&mut e, target)?;
        e.relocs.push(Reloc { at, in_relro: false, kind, target: idx, addend });
    }
    if let Some((at, kind, name, addend)) = outside {
        let idx = push_outside(&mut e, name)?;
        e.relocs.push(Reloc { at, in_relro: false, kind, target: idx, addend });
    }
    finish_start(symbol, e)
}

/// The thread-local startup initializer: calls `pthread_key_create(&DESC.key, ender)`, traps on
/// failure (`KEY_CREATE_FAILED` on ARM64, `ud2` on x86-64), and on macOS writes
/// `DESC.root = DESC.key * 8` (on Linux, `DESC.root` is statically initialized to the `PT_TLS`
/// root offset with `ROOT_OWN` set).
fn tls_init_record(symbol: Symbol, tls: TlsRuntime, platform: Platform) -> Result<Vec<u8>, ExportError> using alloc: Alloc<'_> {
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
            let sites = [(8, desc), (16, ender), (44, desc)];
            made_a64(symbol, &code, &sites, &[(24, "pthread_key_create")])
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
            let sites = [(8, desc), (16, ender)];
            made_a64(symbol, &code, &sites, &[(24, "pthread_key_create")])
        }
        Platform::LinuxX86_64 => {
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
                (7, RelocKind::Pc32, desc, -4),
                (14, RelocKind::Pc32, ender, -4),
            ];
            made_x64(symbol, &code, &relocs, Some((20, RelocKind::GotPc32, "pthread_key_create", -4)))
        }
        Platform::WindowsX86_64 | Platform::WindowsArm64 => {
            Err(ExportError::WindowsTlsUnsupported { platform })
        }
    }
}

/// Builds only the `tls_init` `bzcode10` record for a shared library (`export_records_dylib_par`),
/// without any executable `main` wrapper or `_start` stub. Both Mach-O (`__mod_init_func`) and
/// ELF (`DT_INIT_ARRAY`) run it automatically during `dlopen`.
pub(crate) fn tls_init_only(tls: TlsRuntime, platform: Platform) -> Result<(Symbol, Vec<u8>), ExportError> using alloc: Alloc<'_> {
    let init_sym = start_symbol("tls_init");
    let bytes = tls_init_record(init_sym, tls, platform)?;
    Ok((init_sym, bytes))
}

/// The AArch64 wrapper with dyld's (and `__libc_start_main`'s) C main signature, for the forms
/// that need one; `None` for `CMain` with no `init` call, whose `main` is that already.
fn wrapper_a64(symbol: Symbol, entry: Entry, init: Option<Symbol>) -> Result<Option<Vec<u8>>, ExportError> using alloc: Alloc<'_> {
    match (entry, init) {
        (Entry::CMain { .. }, None) => Ok(None),
        (Entry::CMain { main }, Some(init)) => {
            let code = [
                STP_FP_LR_48?,    // 0
                MOV_FP_SP,       // 4
                STP_X0_X1_SP_16?, // 8
                STP_X2_X3_SP_32?, // 12
                ADRP_X16,        // 16: init
                LDR_X16,         // 20
                BLR_X16,         // 24
                LDP_X0_X1_SP_16?, // 28
                LDP_X2_X3_SP_32?, // 32
                ADRP_X16,        // 36: main
                LDR_X16,         // 40
                BLR_X16,         // 44
                LDP_FP_LR_48?,    // 48
                RET,             // 52
            ];
            let sites = [(16, func(init)), (36, func(main))];
            made_a64(symbol, &code, &sites, &[]).map(Some)
        }
        (Entry::Hosted { start }, Some(_) | None) => Err(ExportError::Hosted { start }),
        (Entry::RustMain { main }, None) => {
            let code = [STP_FP_LR, MOV_FP_SP, ADRP_X16, LDR_X16, BLR_X16, MOV_W0_0, LDP_FP_LR, RET];
            made_a64(symbol, &code, &[(8, func(main))], &[]).map(Some)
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
            let sites = [(8, func(init)), (20, func(main))];
            made_a64(symbol, &code, &sites, &[]).map(Some)
        }
        (Entry::LangStart { lang_start, main }, None) => {
            let code = [
                STP_FP_LR, MOV_FP_SP, MOV_X2_X1, SXTW_X1_W0, ADRP_X0, LDR_X0, MOV_W3_0, ADRP_X16, LDR_X16, BLR_X16, LDP_FP_LR, RET,
            ];
            let sites = [(16, func(main)), (28, func(lang_start))];
            made_a64(symbol, &code, &sites, &[]).map(Some)
        }
        (Entry::LangStart { lang_start, main }, Some(init)) => {
            let code = [
                STP_FP_LR_32?,    // 0
                MOV_FP_SP,       // 4
                STP_X0_X1_SP_16?, // 8
                ADRP_X16,        // 12: init
                LDR_X16,         // 16
                BLR_X16,         // 20
                LDP_X1_X2_SP_16?, // 24: x1 = argc (w1 valid), x2 = argv
                SXTW_X1_W1,      // 28: sign-extend C `int argc` to `isize`
                ADRP_X0,         // 32: main
                LDR_X0,          // 36
                MOV_W3_0,        // 40: sigpipe = 0
                ADRP_X16,        // 44: lang_start
                LDR_X16,         // 48
                BLR_X16,         // 52
                LDP_FP_LR_32?,    // 56
                RET,             // 60
            ];
            let sites = [(12, func(init)), (32, func(main)), (44, func(lang_start))];
            made_a64(symbol, &code, &sites, &[]).map(Some)
        }
    }
}

/// System V AMD64 (`x86_64`) C-main wrapper for `entry`.
fn wrapper_x64(symbol: Symbol, entry: Entry, init: Option<Symbol>) -> Result<Option<Vec<u8>>, ExportError> using alloc: Alloc<'_> {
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
            made_x64(symbol, &code, &relocs, None).map(Some)
        }
        (Entry::Hosted { start }, Some(_) | None) => Err(ExportError::Hosted { start }),
        (Entry::RustMain { main }, None) => {
            let code: [u8; 13] = [
                0x55, // push rbp
                0x48, 0x89, 0xE5, // mov rbp, rsp
                0xE8, 0, 0, 0, 0, // call main (disp at 5)
                0x31, 0xC0, // xor eax, eax
                0x5D, // pop rbp
                0xC3, // ret
            ];
            made_x64(symbol, &code, &[(5, RelocKind::Pc32, func(main), -4)], None).map(Some)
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
            made_x64(symbol, &code, &relocs, None).map(Some)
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
            made_x64(symbol, &code, &relocs, None).map(Some)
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
            made_x64(symbol, &code, &relocs, None).map(Some)
        }
    }
}

/// Microsoft x64 (`x86_64-pc-windows-msvc`) C-main wrapper for `entry` (args in `rcx/rdx/r8/r9`
/// with 32-byte Win64 shadow space and 16-byte stack alignment).
fn wrapper_win64(symbol: Symbol, entry: Entry, init: Option<Symbol>) -> Result<Option<Vec<u8>>, ExportError> using alloc: Alloc<'_> {
    match (entry, init) {
        (Entry::CMain { .. }, None) => Ok(None),
        (Entry::CMain { main }, Some(init)) => {
            let code: [u8; 23] = [
                0x48, 0x83, 0xEC, 0x28, // sub rsp, 0x28
                0xE8, 0, 0, 0, 0, // call init (disp at 5)
                0x31, 0xC9, // xor ecx, ecx
                0x31, 0xD2, // xor edx, edx
                0xE8, 0, 0, 0, 0, // call main (disp at 14)
                0x48, 0x83, 0xC4, 0x28, // add rsp, 0x28
                0xC3, // ret
            ];
            let relocs = [
                (5, RelocKind::Pc32, func(init), -4),
                (14, RelocKind::Pc32, func(main), -4),
            ];
            made_x64(symbol, &code, &relocs, None).map(Some)
        }
        (Entry::Hosted { start }, Some(_) | None) => Err(ExportError::Hosted { start }),
        (Entry::RustMain { main }, None) => {
            let code: [u8; 16] = [
                0x48, 0x83, 0xEC, 0x28, // sub rsp, 0x28
                0xE8, 0, 0, 0, 0, // call main (disp at 5)
                0x31, 0xC0, // xor eax, eax
                0x48, 0x83, 0xC4, 0x28, // add rsp, 0x28
                0xC3, // ret
            ];
            made_x64(symbol, &code, &[(5, RelocKind::Pc32, func(main), -4)], None).map(Some)
        }
        (Entry::RustMain { main }, Some(init)) => {
            let code: [u8; 21] = [
                0x48, 0x83, 0xEC, 0x28, // sub rsp, 0x28
                0xE8, 0, 0, 0, 0, // call init (disp at 5)
                0xE8, 0, 0, 0, 0, // call main (disp at 10)
                0x31, 0xC0, // xor eax, eax
                0x48, 0x83, 0xC4, 0x28, // add rsp, 0x28
                0xC3, // ret
            ];
            let relocs = [
                (5, RelocKind::Pc32, func(init), -4),
                (10, RelocKind::Pc32, func(main), -4),
            ];
            made_x64(symbol, &code, &relocs, None).map(Some)
        }
        (Entry::LangStart { lang_start, main }, None) => {
            let code: [u8; 29] = [
                0x48, 0x83, 0xEC, 0x28, // sub rsp, 0x28
                0x48, 0x8D, 0x0D, 0, 0, 0, 0, // lea rcx, [rip + main] (disp at 7)
                0x31, 0xD2, // xor edx, edx (argc = 0)
                0x45, 0x31, 0xC0, // xor r8d, r8d (argv = NULL)
                0x45, 0x31, 0xC9, // xor r9d, r9d (sigpipe = 0)
                0xE8, 0, 0, 0, 0, // call lang_start (disp at 20)
                0x48, 0x83, 0xC4, 0x28, // add rsp, 0x28
                0xC3, // ret
            ];
            let relocs = [
                (7, RelocKind::Pc32, func(main), -4),
                (20, RelocKind::Pc32, func(lang_start), -4),
            ];
            made_x64(symbol, &code, &relocs, None).map(Some)
        }
        (Entry::LangStart { lang_start, main }, Some(init)) => {
            let code: [u8; 34] = [
                0x48, 0x83, 0xEC, 0x28, // sub rsp, 0x28
                0xE8, 0, 0, 0, 0, // call init (disp at 5)
                0x48, 0x8D, 0x0D, 0, 0, 0, 0, // lea rcx, [rip + main] (disp at 12)
                0x31, 0xD2, // xor edx, edx (argc = 0)
                0x45, 0x31, 0xC0, // xor r8d, r8d (argv = NULL)
                0x45, 0x31, 0xC9, // xor r9d, r9d (sigpipe = 0)
                0xE8, 0, 0, 0, 0, // call lang_start (disp at 25)
                0x48, 0x83, 0xC4, 0x28, // add rsp, 0x28
                0xC3, // ret
            ];
            let relocs = [
                (5, RelocKind::Pc32, func(init), -4),
                (12, RelocKind::Pc32, func(main), -4),
                (25, RelocKind::Pc32, func(lang_start), -4),
            ];
            made_x64(symbol, &code, &relocs, None).map(Some)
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

/// Pure-machine-code AArch64 static-PIE `_start` stub (zero external imports):
/// 1. Computes `load_bias = adr(_start) - desc.link_start_vaddr`.
/// 2. Applies every `R_AARCH64_RELATIVE` (1027) entry in `.rela.dyn` against `load_bias`.
/// 3. Reads `(argc, argv, envp)` from initial `sp` (with 16-byte SP alignment), runs any
///    `.init_array` entries, calls `c_main(argc, argv, envp)`, and exits via Linux `exit_group`
///    syscall (`x8 = 94`, `svc #0`).
fn static_pie_start_a64(symbol: Symbol, c_main: Symbol) -> Result<Vec<u8>, ExportError> using alloc: Alloc<'_> {
    let insts: [u32; STATIC_PIE_DESC_OFF_A64 / 4] = [
        0x1000_0009, // 0x00: adr x9, #0 (runtime _start address)
        MOV_X29_0,   // 0x04: mov x29, #0
        MOV_X30_0,   // 0x08: mov x30, #0
        0x9100_03F3, // 0x0C: mov x19, sp (preserve initial stack block)
        0x927C_EE7F, // 0x10: and sp, x19, #-16 (16-byte AAPCS64 stack alignment)
        0xF940_652A, // 0x14: ldr x10, [x9, #200] (desc[0]: link_start_vaddr)
        0xCB0A_012A, // 0x18: sub x10, x9, x10 (x10 = load_bias)
        0xF940_692B, // 0x1C: ldr x11, [x9, #208] (desc[1]: rela_vaddr)
        0xF940_6D2C, // 0x20: ldr x12, [x9, #216] (desc[2]: rela_len)
        0xB400_01AC, // 0x24: cbz x12, 0x58 (.Lreloc_done)
        0x8B0A_016B, // 0x28: add x11, x11, x10 (rela_ptr)
        0x8B0C_016C, // 0x2C: add x12, x11, x12 (rela_end)
        0xF940_016D, // 0x30: .Lreloc_loop: ldr x13, [x11, #0] (r_offset)
        0xB940_096E, // 0x34: ldr w14, [x11, #8] (r_type)
        0xF940_096F, // 0x38: ldr x15, [x11, #16] (r_addend)
        0x7110_0DDF, // 0x3C: cmp w14, #1027 (R_AARCH64_RELATIVE)
        0x5400_0061, // 0x40: b.ne 0x4C (.Lreloc_next)
        0x8B0A_01EF, // 0x44: add x15, x15, x10 (load_bias + r_addend)
        0xF82D_694F, // 0x48: str x15, [x10, x13] (*(load_bias + r_offset) = relocated)
        0x9100_616B, // 0x4C: .Lreloc_next: add x11, x11, #24
        0xEB0C_017F, // 0x50: cmp x11, x12
        0x54FF_FEE3, // 0x54: b.lo 0x30 (.Lreloc_loop)
        0xF940_0276, // 0x58: .Lreloc_done: ldr x22, [x19] (argc)
        0x9100_2277, // 0x5C: add x23, x19, #8 (argv)
        0x8B16_0EF8, // 0x60: add x24, x23, x22, lsl #3
        0x9100_2318, // 0x64: add x24, x24, #8 (envp)
        0xF940_7134, // 0x68: ldr x20, [x9, #224] (desc[3]: init_array_vaddr)
        0xF940_7535, // 0x6C: ldr x21, [x9, #232] (desc[4]: init_array_len)
        0xB400_0175, // 0x70: cbz x21, 0x9C (.Linit_done)
        0x8B0A_0294, // 0x74: add x20, x20, x10 (init_ptr)
        0x8B15_0295, // 0x78: add x21, x20, x21 (init_end)
        0xF840_8690, // 0x7C: .Linit_loop: ldr x16, [x20], #8
        0xB400_00B0, // 0x80: cbz x16, 0x94 (.Linit_next)
        0xAA16_03E0, // 0x84: mov x0, x22 (argc)
        0xAA17_03E1, // 0x88: mov x1, x23 (argv)
        0xAA18_03E2, // 0x8C: mov x2, x24 (envp)
        BLR_X16,     // 0x90: blr x16
        0xEB15_029F, // 0x94: .Linit_next: cmp x20, x21
        0x54FF_FF23, // 0x98: b.lo 0x7C (.Linit_loop)
        MOV_X29_0,   // 0x9C: .Linit_done: mov x29, #0
        MOV_X30_0,   // 0xA0: mov x30, #0
        0xAA16_03E0, // 0xA4: mov x0, x22 (argc)
        0xAA17_03E1, // 0xA8: mov x1, x23 (argv)
        0xAA18_03E2, // 0xAC: mov x2, x24 (envp)
        ADRP_X16,    // 0xB0: adrp x16, c_main (site at 176)
        LDR_X16,     // 0xB4: ldr x16, [x16, c_main@PAGEOFF]
        BLR_X16,     // 0xB8: blr x16 (relaxed to `bl c_main`)
        0xD280_0BC8, // 0xBC: mov x8, #94 (__NR_exit_group)
        0xD400_0001, // 0xC0: svc #0
        BRK_0,       // 0xC4: brk #0 (unreachable)
    ];
    let mut e = Emitted::new_in(alloc);
    for inst in insts {
        e.code.extend_from_slice(&inst.to_le_bytes());
    }
    for word in STATIC_PIE_DESC_MAGIC {
        e.code.extend_from_slice(&word.to_le_bytes());
    }
    let idx = push_target(&mut e, func(c_main))?;
    e.relocs.push(Reloc { at: 0xB0, in_relro: false, kind: RelocKind::GotPage21, target: idx, addend: 0 });
    e.relocs.push(Reloc { at: 0xB4, in_relro: false, kind: RelocKind::GotPageOff12, target: idx, addend: 0 });
    finish_start(symbol, e)
}

/// Pure-machine-code System V AMD64 (`x86_64`) static-PIE `_start` stub (zero external imports):
/// 1. Computes `load_bias = lea(_start) - desc.link_start_vaddr`.
/// 2. Applies every `R_X86_64_RELATIVE` (8) entry in `.rela.dyn` against `load_bias`.
/// 3. Reads `(argc, argv, envp)` from initial `rsp` (with 16-byte RSP alignment), runs any
///    `.init_array` entries, calls `c_main(argc, argv, envp)`, and exits via Linux `exit_group`
///    syscall (`eax = 231`, `syscall`).
fn static_pie_start_x64(symbol: Symbol, c_main: Symbol) -> Result<Vec<u8>, ExportError> using alloc: Alloc<'_> {
    let code: [u8; STATIC_PIE_DESC_OFF_X64] = [
        0x4C, 0x8D, 0x05, 0xF9, 0xFF, 0xFF, 0xFF, // 0x00: lea r8, [rip - 7] (runtime _start)
        0x31, 0xED, // 0x07: xor ebp, ebp
        0x49, 0x89, 0xE4, // 0x09: mov r12, rsp
        0x48, 0x83, 0xE4, 0xF0, // 0x0C: and rsp, -16
        0x4C, 0x8D, 0x0D, 0x91, 0x00, 0x00, 0x00, // 0x10: lea r9, [rip + 0x91] (&desc at 0xA8)
        0x4D, 0x89, 0xC2, // 0x17: mov r10, r8
        0x4D, 0x2B, 0x11, // 0x1A: sub r10, [r9] (r10 = load_bias)
        0x49, 0x8B, 0x49, 0x10, // 0x1D: mov rcx, [r9 + 16] (rela_len)
        0x48, 0x85, 0xC9, // 0x21: test rcx, rcx
        0x74, 0x27, // 0x24: jz 0x4D (.Lreloc_done)
        0x49, 0x8B, 0x41, 0x08, // 0x26: mov rax, [r9 + 8] (rela_vaddr)
        0x4C, 0x01, 0xD0, // 0x2A: add rax, r10 (rela_ptr)
        0x48, 0x01, 0xC1, // 0x2D: add rcx, rax (rela_end)
        0x83, 0x78, 0x08, 0x08, // 0x30: .Lreloc_loop: cmp dword ptr [rax + 8], 8 (R_X86_64_RELATIVE)
        0x75, 0x0E, // 0x34: jne 0x44 (.Lreloc_next)
        0x48, 0x8B, 0x10, // 0x36: mov rdx, [rax] (r_offset)
        0x48, 0x8B, 0x70, 0x10, // 0x39: mov rsi, [rax + 16] (r_addend)
        0x4C, 0x01, 0xD6, // 0x3D: add rsi, r10 (load_bias + r_addend)
        0x49, 0x89, 0x34, 0x12, // 0x40: mov [r10 + rdx], rsi
        0x48, 0x83, 0xC0, 0x18, // 0x44: .Lreloc_next: add rax, 24
        0x48, 0x39, 0xC8, // 0x48: cmp rax, rcx
        0x72, 0xE3, // 0x4B: jb 0x30 (.Lreloc_loop)
        0x4D, 0x8B, 0x2C, 0x24, // 0x4D: .Lreloc_done: mov r13, [r12] (argc)
        0x4D, 0x8D, 0x74, 0x24, 0x08, // 0x51: lea r14, [r12 + 8] (argv)
        0x4F, 0x8D, 0x7C, 0xEE, 0x08, // 0x56: lea r15, [r14 + r13*8 + 8] (envp)
        0x49, 0x8B, 0x59, 0x20, // 0x5B: mov rbx, [r9 + 32] (init_array_len)
        0x48, 0x85, 0xDB, // 0x5F: test rbx, rbx
        0x74, 0x27, // 0x62: jz 0x8B (.Linit_done)
        0x4D, 0x8B, 0x61, 0x18, // 0x64: mov r12, [r9 + 24] (init_array_vaddr)
        0x4D, 0x01, 0xD4, // 0x68: add r12, r10 (init_ptr)
        0x4C, 0x01, 0xE3, // 0x6B: add rbx, r12 (init_end)
        0x49, 0x8B, 0x04, 0x24, // 0x6E: .Linit_loop: mov rax, [r12]
        0x49, 0x83, 0xC4, 0x08, // 0x72: add r12, 8
        0x48, 0x85, 0xC0, // 0x76: test rax, rax
        0x74, 0x0B, // 0x79: jz 0x86 (.Linit_next)
        0x4C, 0x89, 0xEF, // 0x7B: mov rdi, r13 (argc)
        0x4C, 0x89, 0xF6, // 0x7E: mov rsi, r14 (argv)
        0x4C, 0x89, 0xFA, // 0x81: mov rdx, r15 (envp)
        0xFF, 0xD0, // 0x84: call rax
        0x49, 0x39, 0xDC, // 0x86: .Linit_next: cmp r12, rbx
        0x72, 0xE3, // 0x89: jb 0x6E (.Linit_loop)
        0x4C, 0x89, 0xEF, // 0x8B: .Linit_done: mov rdi, r13 (argc)
        0x4C, 0x89, 0xF6, // 0x8E: mov rsi, r14 (argv)
        0x4C, 0x89, 0xFA, // 0x91: mov rdx, r15 (envp)
        0xE8, 0x00, 0x00, 0x00, 0x00, // 0x94: call c_main (Pc32 disp at 0x95)
        0x89, 0xC7, // 0x99: mov edi, eax
        0xB8, 0xE7, 0x00, 0x00, 0x00, // 0x9B: mov eax, 231 (__NR_exit_group)
        0x0F, 0x05, // 0xA0: syscall
        0x0F, 0x0B, // 0xA2: ud2
        0x0F, 0x1F, 0x40, 0x00, // 0xA4: 4-byte NOP padding to 8-byte aligned 0xA8
    ];
    let mut e = Emitted::new_in(alloc);
    e.code.extend_from_slice(&code);
    for word in STATIC_PIE_DESC_MAGIC {
        e.code.extend_from_slice(&word.to_le_bytes());
    }
    let idx = push_target(&mut e, func(c_main))?;
    e.relocs.push(Reloc { at: 0x95, in_relro: false, kind: RelocKind::Pc32, target: idx, addend: -4 });
    finish_start(symbol, e)
}

/// The Windows PE loader supplies no C argument vector. Use the wide APIs so the active
/// ANSI code page cannot corrupt arguments. CommandLineToArgvW owns the temporary array.
/// The UTF-8 vector must stay valid through process exit, including any atexit handlers.
///
/// CreateProcessW limits the command line to 32,767 UTF-16 units. Each produces at most
/// three UTF-8 bytes plus one terminator. Reserve 128 KiB after the (argc + 1) pointers,
/// tracking the remaining capacity on every conversion. A zero capacity would turn
/// WideCharToMultiByte into a size query, so refuse it before calling.
fn windows_arm64_start_with_args(
    symbol: Symbol,
    c_main: Symbol,
    exit_name: &str,
) -> Result<Vec<u8>, ExportError> using alloc: Alloc<'_> {
    const X4: Reg = Reg::new(4);
    const X5: Reg = Reg::new(5);
    const X9: Reg = Reg::new(9);
    const X11: Reg = Reg::new(11);
    const TEXT_BYTES: u32 = a64::movz(X5, 2, 1); // mov x5, #0x20000
    // Keep the canonical unwind frame and use only volatile registers. Stack pairs
    // hold (argc, wide), (argv, byte cursor), and (argument index, remaining bytes).
    let code = [
        STP_FP_LR, MOV_FP_SP,                 //   0
        0xD100_C3FF,                          //   8: sub sp, sp, #48
        ADRP_X16, LDR_X16, BLR_X16,          //  12: GetCommandLineW()
        a64::mov_sp(X1, Reg::SP),             //  24: x1 = &argc
        ADRP_X16, LDR_X16, BLR_X16,          //  28: CommandLineToArgvW(cmd, &argc)
        0xB400_06A0,                          //  40: cbz x0, fail
        0xF900_07E0,                          //  44: str x0, [sp, #8]
        0xB940_03E9,                          //  48: ldr w9, [sp]
        0x9100_0529,                          //  52: add x9, x9, #1
        TEXT_BYTES,                           //  56
        0x8B09_0CA1,                          //  60: add x1, x5, x9, lsl #3
        MOV_W0_0,                             //  64: LMEM_FIXED
        ADRP_X16, LDR_X16, BLR_X16,          //  68: LocalAlloc(flags, bytes)
        0xB400_0560,                          //  80: cbz x0, fail
        0xB940_03E9,                          //  84: ldr w9, [sp]
        0x8B09_0C04,                          //  88: add x4, x0, x9, lsl #3
        0xF800_849F,                          //  92: str xzr, [x4], #8 (argv[argc] = NULL)
        pair_instruction(a64::stp(X0, X4, Reg::SP, 16), 16)?, //  96
        TEXT_BYTES,                                       // 100
        pair_instruction(a64::stp(Reg::ZR, X5, Reg::SP, 32), 32)?, // 104
        pair_instruction(a64::ldp(X9, X5, Reg::SP, 32), 32)?, // 108: loop
        0xB940_03EA,                          // 112: ldr w10, [sp]
        0xEB0A_013F,                          // 116: cmp x9, x10
        0x5400_02E2,                          // 120: b.hs done
        0x3400_0405,                          // 124: cbz w5, fail
        0xF940_07EB,                          // 128: ldr x11, [sp, #8]
        0xF869_7962,                          // 132: ldr x2, [x11, x9, lsl #3] (wide[i])
        pair_instruction(a64::ldp(X11, X4, Reg::SP, 16), 16)?, // 136
        0xF829_7964,                          // 140: str x4, [x11, x9, lsl #3] (argv[i])
        a64::movz_w(X0, 65001, 0),            // 144: CP_UTF8
        a64::movz_w(X1, 128, 0),              // 148: WC_ERR_INVALID_CHARS
        a64::movn_w(X3, 0, 0),                // 152: -1 includes the terminating NUL
        a64::movz(Reg::new(6), 0, 0),         // 156: no default character
        a64::movz(Reg::new(7), 0, 0),         // 160: no substitution indicator
        ADRP_X16, LDR_X16, BLR_X16,          // 164: WideCharToMultiByte
        0x3400_0260,                          // 176: cbz w0, fail
        pair_instruction(a64::ldp(X9, X5, Reg::SP, 32), 32)?, // 180
        0xF940_0FE4,                          // 184: ldr x4, [sp, #24]
        0x8B20_4084,                          // 188: add x4, x4, w0, uxtw
        0x4B00_00A5,                          // 192: sub w5, w5, w0
        0x9100_0529,                          // 196: add x9, x9, #1
        pair_instruction(a64::stp(X9, X5, Reg::SP, 32), 32)?, // 200
        0xF900_0FE4,                          // 204: str x4, [sp, #24]
        0x17FF_FFE7,                          // 208: b loop
        0xF940_07E0,                          // 212: done: ldr x0, [sp, #8]
        ADRP_X16, LDR_X16, BLR_X16,          // 216: LocalFree(wide)
        0xB940_03E0,                          // 228: ldr w0, [sp] (argc)
        0xF940_0BE1,                          // 232: ldr x1, [sp, #16] (argv)
        ADRP_X16, LDR_X16, BLR_X16,          // 236: c_main(argc, argv)
        0x1400_0002,                          // 248: b exit
        a64::movz_w(X0, 87, 0),               // 252: fail: ERROR_INVALID_PARAMETER
        ADRP_X16, LDR_X16, BLR_X16,          // 256: exit(status)
        BRK_0,                                // 268: unreachable
    ];
    let imports = [
        (12, "GetCommandLineW"),
        (28, "shell32.dll!CommandLineToArgvW"),
        (68, "LocalAlloc"),
        (164, "WideCharToMultiByte"),
        (216, "LocalFree"),
        (256, exit_name),
    ];
    made_a64(symbol, &code, &[(236, func(c_main))], &imports)
}

/// The `bzcode10` start records `entry` needs on `platform`,
/// defaulting to [`ElfLinkMode::DynamicGlibc`] on Linux.
pub fn start(entry: Entry, tls: Option<TlsRuntime>, platform: Platform) -> Result<Start, ExportError> using alloc: Alloc<'_> {
    start_with_mode(entry, tls, platform, ElfLinkMode::DynamicGlibc)
}

/// The `bzcode10` start records `entry` needs on `platform` under Linux ELF link mode `elf_mode`.
pub fn start_with_mode(
    entry: Entry,
    tls: Option<TlsRuntime>,
    platform: Platform,
    elf_mode: ElfLinkMode,
) -> Result<Start, ExportError> using alloc: Alloc<'_> {
    start_with_exit(entry, tls, platform, elf_mode, WindowsExit::Process)
}

#[derive(Clone, Copy)]
pub(crate) enum WindowsExit {
    Process,
    Crt,
}

pub(crate) fn start_with_exit(
    entry: Entry,
    tls: Option<TlsRuntime>,
    platform: Platform,
    elf_mode: ElfLinkMode,
    windows_exit: WindowsExit,
) -> Result<Start, ExportError> using alloc: Alloc<'_> {
    let exit_name = match windows_exit {
        WindowsExit::Process => "ExitProcess",
        WindowsExit::Crt => "exit",
    };
    if elf_mode == ElfLinkMode::StaticPie && !platform.is_linux() {
        return Err(ExportError::StaticPieUnsupportedPlatform { platform });
    }
    let mut records = LinearGuard::new(Vec::new(), move |records| free_records(records, alloc));
    let mut tls_init_mod = None;
    let mut wrapper_init = None;
    if let Some(tls) = tls {
        let init_sym = start_symbol("tls_init");
        records.push((init_sym, tls_init_record(init_sym, tls, platform)?));
        match platform {
            Platform::MacosArm64 => tls_init_mod = Some(init_sym),
            Platform::LinuxArm64 | Platform::LinuxX86_64 => wrapper_init = Some(init_sym),
            Platform::WindowsX86_64 | Platform::WindowsArm64 => {
                return Err(ExportError::WindowsTlsUnsupported { platform });
            }
        }
    }
    let wrapper_symbol = start_symbol("wrapper");
    let wrapper_bytes = match platform {
        Platform::MacosArm64 | Platform::LinuxArm64 | Platform::WindowsArm64 => {
            wrapper_a64(wrapper_symbol, entry, wrapper_init)?
        }
        Platform::LinuxX86_64 => wrapper_x64(wrapper_symbol, entry, wrapper_init)?,
        Platform::WindowsX86_64 => wrapper_win64(wrapper_symbol, entry, wrapper_init)?,
    };
    let c_main = match wrapper_bytes {
        Some(bytes) => {
            records.push((wrapper_symbol, bytes));
            wrapper_symbol
        }
        None => main_of(entry),
    };
    let entry = match (platform, elf_mode) {
        (Platform::MacosArm64, ElfLinkMode::DynamicGlibc | ElfLinkMode::StaticPie) => c_main,
        (Platform::LinuxArm64, ElfLinkMode::DynamicGlibc) => {
            let start_sym = start_symbol("_start");
            let code = [
                MOV_X29_0, MOV_X30_0, MOV_X5_X0, LDR_X1_SP, ADD_X2_SP_8, MOV_X6_SP, ADRP_X0, LDR_X0, MOV_X3_0, MOV_X4_0, ADRP_X16,
                LDR_X16, BLR_X16, BRK_0,
            ];
            let bytes = made_a64(start_sym, &code, &[(24, func(c_main))], &[(40, "__libc_start_main")])?;
            records.push((start_sym, bytes));
            start_sym
        }
        (Platform::LinuxArm64, ElfLinkMode::StaticPie) => {
            let start_sym = start_symbol("_start_static_pie");
            let bytes = static_pie_start_a64(start_sym, c_main)?;
            records.push((start_sym, bytes));
            start_sym
        }
        (Platform::LinuxX86_64, ElfLinkMode::DynamicGlibc) => {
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
            )?;
            records.push((start_sym, bytes));
            start_sym
        }
        (Platform::LinuxX86_64, ElfLinkMode::StaticPie) => {
            let start_sym = start_symbol("_start_static_pie");
            let bytes = static_pie_start_x64(start_sym, c_main)?;
            records.push((start_sym, bytes));
            start_sym
        }
        (Platform::WindowsX86_64, ElfLinkMode::DynamicGlibc | ElfLinkMode::StaticPie) => {
            let start_sym = start_symbol("_start_win64");
            let code: [u8; 23] = [
                0x48, 0x83, 0xEC, 0x28, // sub rsp, 0x28 (16-byte align + 32-byte Win64 shadow space)
                0x31, 0xC9, // xor ecx, ecx (argc = 0)
                0x31, 0xD2, // xor edx, edx (argv = NULL)
                0xE8, 0, 0, 0, 0, // call c_main (disp at 9)
                0x89, 0xC1, // mov ecx, eax (uExitCode)
                0xFF, 0x15, 0, 0, 0, 0, // call [rip + exit routine@IAT] (disp at 17)
                0x0F, 0x0B, // ud2
            ];
            let bytes = made_x64(
                start_sym,
                &code,
                &[(9, RelocKind::Pc32, func(c_main), -4)],
                Some((17, RelocKind::GotPc32, exit_name, -4)),
            )?;
            records.push((start_sym, bytes));
            start_sym
        }
        (Platform::WindowsArm64, ElfLinkMode::DynamicGlibc | ElfLinkMode::StaticPie) => {
            let start_sym = start_symbol("_start_win_arm64");
            let bytes = if matches!(entry, Entry::RustMain { .. }) {
                let code = [
                    STP_FP_LR, MOV_FP_SP, MOV_W0_0, MOV_X1_0,
                    ADRP_X16, LDR_X16, BLR_X16, ADRP_X16, LDR_X16, BLR_X16, BRK_0,
                ];
                made_a64(start_sym, &code, &[(16, func(c_main))], &[(28, exit_name)])?
            } else {
                windows_arm64_start_with_args(start_sym, c_main, exit_name)?
            };
            records.push((start_sym, bytes));
            start_sym
        }
    };
    Ok(Start { records: LinearGuard::dismiss(records), entry, tls_init: tls_init_mod })
}
