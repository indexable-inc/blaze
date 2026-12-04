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
use blaze_code::record::{CodeRecord, CodeView, Site, SiteKind, Space, Symbol, Target};
use blaze_ids::Hasher;
use blaze_own::{AVec, Alloc, Vec};

use crate::error::ExportError;
use crate::input::{Entry, Platform, TlsRuntime};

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

/// x86-64 code `code` with sites `(at, kind, target)` (an `X64*` kind each, `at` its first
/// byte), and an optional outside call `(at, name)`, sealed and encoded.
fn made_x64<'a>(code: &[u8], sites: &[(u32, SiteKind, Target)], outside: Option<(u32, &str)>, alloc: Alloc<'a>) -> Result<AVec<'a, u8>, ExportError> {
    let mut r = CodeRecord::new_in(alloc);
    r.code.extend_from_slice(code);
    for &(at, kind, target) in sites {
        let index = r.target(target);
        r.sites.push(Site { at, kind, target: index, addend: 0 });
    }
    if let Some((at, name)) = outside {
        let index = r.outside(name);
        r.sites.push(Site { at, kind: SiteKind::X64Call, target: index, addend: 0 });
    }
    let sealed = r.seal().map_err(ExportError::StartRecord)?;
    let mut out = Vec::new_in(alloc);
    sealed.encode(&mut out);
    Ok(out)
}

/// x86-64 instruction bytes of the start records (System V; each `[rip + 0]` site completed by
/// the layout).
mod x64 {
    pub(super) const PUSH_RBP: &[u8] = &[0x55];
    pub(super) const MOV_RBP_RSP: &[u8] = &[0x48, 0x89, 0xe5];
    pub(super) const POP_RBP: &[u8] = &[0x5d];
    pub(super) const RET: &[u8] = &[0xc3];
    pub(super) const PUSH_RDI: &[u8] = &[0x57];
    pub(super) const PUSH_RSI: &[u8] = &[0x56];
    pub(super) const PUSH_RDX: &[u8] = &[0x52];
    pub(super) const POP_RDI: &[u8] = &[0x5f];
    pub(super) const POP_RSI: &[u8] = &[0x5e];
    pub(super) const POP_RDX: &[u8] = &[0x5a];
    pub(super) const SUB_RSP_8: &[u8] = &[0x48, 0x83, 0xec, 0x08];
    pub(super) const ADD_RSP_8: &[u8] = &[0x48, 0x83, 0xc4, 0x08];
    /// `call [rip + 0]`: an `X64Call` site.
    pub(super) const CALL: &[u8] = &[0xff, 0x15, 0, 0, 0, 0];
    /// `mov rdi, [rip + 0]`: an `X64Load` site.
    pub(super) const LOAD_RDI: &[u8] = &[0x48, 0x8b, 0x3d, 0, 0, 0, 0];
    /// `mov rsi, [rip + 0]`: an `X64Load` site.
    pub(super) const LOAD_RSI: &[u8] = &[0x48, 0x8b, 0x35, 0, 0, 0, 0];
    pub(super) const XOR_EAX_EAX: &[u8] = &[0x31, 0xc0];
    pub(super) const XOR_ECX_ECX: &[u8] = &[0x31, 0xc9];
    pub(super) const MOV_RDX_RSI: &[u8] = &[0x48, 0x89, 0xf2];
    /// `movsxd rsi, edi`: C `int argc` to `isize`.
    pub(super) const MOVSXD_RSI_EDI: &[u8] = &[0x48, 0x63, 0xf7];
    pub(super) const TEST_EAX_EAX: &[u8] = &[0x85, 0xc0];
    /// `jz +2`: past the `ud2` after it.
    pub(super) const JZ_2: &[u8] = &[0x74, 0x02];
    pub(super) const UD2: &[u8] = &[0x0f, 0x0b];
}

/// Code assembled from pieces; each piece marked `Some((kind, target))` is a site at its start.
struct Asm<'a> {
    code: AVec<'a, u8>,
    sites: AVec<'a, (u32, SiteKind, Target)>,
    outside: Option<(u32, &'static str)>,
}

impl<'a> Asm<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Asm { code: Vec::new_in(alloc), sites: Vec::new_in(alloc), outside: None }
    }
    fn at(&self) -> u32 {
        u32::try_from(self.code.len()).unwrap_or(u32::MAX)
    }
    fn put(&mut self, bytes: &[u8]) -> &mut Self {
        self.code.extend_from_slice(bytes);
        self
    }
    fn site(&mut self, bytes: &[u8], kind: SiteKind, target: Target) -> &mut Self {
        let at = self.at();
        self.sites.push((at, kind, target));
        self.put(bytes)
    }
    fn call_outside(&mut self, name: &'static str) -> &mut Self {
        self.outside = Some((self.at(), name));
        self.put(x64::CALL)
    }
    fn made(&self, alloc: Alloc<'a>) -> Result<AVec<'a, u8>, ExportError> {
        made_x64(&self.code, &self.sites, self.outside, alloc)
    }
}

/// x86-64 Linux's `tls_init`: `pthread_key_create(&DESC.key, ender)`, a trap on failure
/// (`DESC.root` is statically the `PT_TLS` root offset with `ROOT_OWN` set).
fn tls_init_x64<'a>(tls: TlsRuntime, alloc: Alloc<'a>) -> Result<AVec<'a, u8>, ExportError> {
    let mut a = Asm::new(alloc);
    a.put(x64::PUSH_RBP).put(x64::MOV_RBP_RSP);
    a.site(x64::LOAD_RDI, SiteKind::X64Load, static_target(tls.descriptor));
    a.site(x64::LOAD_RSI, SiteKind::X64Load, func(tls.ender));
    a.call_outside("pthread_key_create");
    a.put(x64::TEST_EAX_EAX).put(x64::JZ_2).put(x64::UD2).put(x64::POP_RBP).put(x64::RET);
    a.made(alloc)
}

/// x86-64's wrapper with the C main signature (`edi` argc, `rsi` argv, `rdx` envp), as
/// [`wrapper`]: rsp 16-aligned at every call, the arguments kept across `init`.
fn wrapper_x64<'a>(entry: Entry, init: Option<Symbol>, alloc: Alloc<'a>) -> Result<Option<AVec<'a, u8>>, ExportError> {
    let mut a = Asm::new(alloc);
    a.put(x64::PUSH_RBP).put(x64::MOV_RBP_RSP);
    match (entry, init) {
        (Entry::CMain { .. }, None) => return Ok(None),
        (Entry::Hosted { start }, _) => return Err(ExportError::Hosted { start }),
        (Entry::CMain { main }, Some(init)) => {
            a.put(x64::PUSH_RDI).put(x64::PUSH_RSI).put(x64::PUSH_RDX).put(x64::SUB_RSP_8);
            a.site(x64::CALL, SiteKind::X64Call, func(init));
            a.put(x64::ADD_RSP_8).put(x64::POP_RDX).put(x64::POP_RSI).put(x64::POP_RDI);
            a.site(x64::CALL, SiteKind::X64Call, func(main));
        }
        (Entry::RustMain { main }, init) => {
            if let Some(init) = init {
                a.site(x64::CALL, SiteKind::X64Call, func(init));
            }
            a.site(x64::CALL, SiteKind::X64Call, func(main));
            a.put(x64::XOR_EAX_EAX);
        }
        (Entry::LangStart { lang_start, main }, init) => {
            if let Some(init) = init {
                a.put(x64::PUSH_RDI).put(x64::PUSH_RSI);
                a.site(x64::CALL, SiteKind::X64Call, func(init));
                a.put(x64::POP_RSI).put(x64::POP_RDI);
            }
            // lang_start(main, argc as isize, argv, sigpipe = 0)
            a.put(x64::MOV_RDX_RSI).put(x64::MOVSXD_RSI_EDI);
            a.site(x64::LOAD_RDI, SiteKind::X64Load, func(main));
            a.put(x64::XOR_ECX_ECX);
            a.site(x64::CALL, SiteKind::X64Call, func(lang_start));
        }
    }
    a.put(x64::POP_RBP).put(x64::RET);
    a.made(alloc).map(Some)
}

/// x86-64 Linux's `_start` (glibc sysdeps/x86_64/start.S): `__libc_start_main(main, argc,
/// argv, init = 0, fini = 0, rtld_fini = rdx, stack_end)`, the last on the stack.
fn start_x64<'a>(c_main: Symbol, alloc: Alloc<'a>) -> Result<AVec<'a, u8>, ExportError> {
    let mut a = Asm::new(alloc);
    // xor ebp, ebp; mov r9, rdx; pop rsi; mov rdx, rsp; and rsp, -16; push rax; push rsp;
    // xor r8d, r8d; xor ecx, ecx
    a.put(&[0x31, 0xed, 0x49, 0x89, 0xd1, 0x5e, 0x48, 0x89, 0xe2, 0x48, 0x83, 0xe4, 0xf0, 0x50, 0x54, 0x45, 0x31, 0xc0]);
    a.put(x64::XOR_ECX_ECX);
    a.site(x64::LOAD_RDI, SiteKind::X64Load, func(c_main));
    a.call_outside("__libc_start_main");
    a.put(&[0xf4]); // hlt: it never returns
    a.made(alloc)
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
        Platform::LinuxX64 => tls_init_x64(tls, alloc),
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
    let mut records: AVec<'a, (Symbol, AVec<'a, u8>)> = Vec::new_in(alloc);
    let mut tls_init_mod = None;
    let mut wrapper_init = None;
    if let Some(tls) = tls {
        let init_sym = start_symbol("tls_init");
        records.push((init_sym, tls_init_record(tls, platform, alloc)?));
        match platform {
            Platform::MacosArm64 => tls_init_mod = Some(init_sym),
            Platform::LinuxArm64 | Platform::LinuxX64 => wrapper_init = Some(init_sym),
        }
    }
    let wrapper_symbol = start_symbol("wrapper");
    let wrapped = match platform {
        Platform::LinuxX64 => wrapper_x64(entry, wrapper_init, alloc)?,
        Platform::MacosArm64 | Platform::LinuxArm64 => wrapper(entry, wrapper_init, alloc)?,
    };
    let c_main = match wrapped {
        Some(bytes) => {
            records.push((wrapper_symbol, bytes));
            wrapper_symbol
        }
        None => main_of(entry),
    };
    let entry = match platform {
        Platform::MacosArm64 => c_main,
        Platform::LinuxX64 => {
            let symbol = start_symbol("_start");
            records.push((symbol, start_x64(c_main, alloc)?));
            symbol
        }
        Platform::LinuxArm64 => {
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
