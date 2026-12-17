//! The export's tests: a tiny synthetic program (`main` calls `second`, which returns 42, then
//! calls the C library's `exit` with it) exported for both platforms, twice and from either
//! input order, byte-equal, and read back by the independent checkers; the planted bug (the
//! signature's page hashes taken before the last fixup is written) caught; the refusals named.
//! Each test prints the line its doc comment names.

#[path = "../tests/common/mod.rs"]
mod common;
pub(super) use common::{TestBytes, guard_bytes};

use core::fmt::Write as _;

use blaze_code::a64::{adrp_add_target, adrp_ldr_target, bl_target, read32};
use blaze_code::record::{Space, Symbol, Target};
use blaze_own::{Alloc, DropWith, FixedString, LinearGuard, cap::{String as CapString, Vec as CapVec}, replace_linear};
use blaze_tier::record::{
    Declare, DeclaredKind, Declares, Emitted, RecordBytes, RecordView, Reloc, RelocKind, declare, encoded,
    read as read_record, seal,
};

use crate::check::{self, CheckError};
use crate::error::ExportError;
use crate::export::{export_records, export_records_with_link_mode};
use crate::input::{
    Data, DataPlace, DataWord, ElfLinkMode, Entry, InitStatic, Panic, Platform, Profile,
    RecordFunction, RecordsProgramIn, Tier, TlsRuntime,
};
use crate::layout::{FixTo, InitPlan, Member, TlsPlan, lay_out, lay_out_with_tls};
use crate::plant::{self, Plant};
use crate::{elf, macho};
use blaze_code::a64::{BR_X16, branch_target};
use blaze_code::unwind::Frame;
#[cfg(feature = "native")]
use blaze_native::Platform as NativePlatform;
#[cfg(feature = "native")]
use blaze_native::image::{FixTo as NativeFixTo, Image, Placed, Region};
#[cfg(feature = "native")]
use blaze_native::layout::{Layout as NativeLayout, lay};
#[cfg(feature = "native")]
use blaze_native::libraries::{Library, LibraryKind, Linked, Source, source};
#[cfg(feature = "native")]
use blaze_native::object::{Bind, Def, Object, Reloc as ObjectReloc, RelocKind as ObjectRelocKind, RelocTo, Section, SectionKind, Symbol as ObjSym};
#[cfg(feature = "native")]
use blaze_native::resolve::{Input, InputKind, Origin, Plan, Pulled, Resolution};
#[cfg(feature = "native")]
use blaze_native::synthetic::NonsharedStub;
use crate::export::export_records_with_sections;
use crate::input::{CExport, SectionStatic};
use crate::layout::MAX_CDSORT_CHAIN_LEN;
#[cfg(feature = "native")]
use crate::macho_format::FLAT_LOOKUP;
use crate::{
    DEFAULT_PRODUCER, DeltaRefusal, DeltaResult, SlotTable, bytes, export_records_dylib,
    export_records_macho_delta, export_records_par_macho_delta, export_records_with_slots,
    read_producer, sign, summarize_records_macho_delta,
};
#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", target_arch = "aarch64"),
))]
use std::os::unix::fs::PermissionsExt;

const STP: u32 = 0xA9BF_7BFD;
const MOV_FP: u32 = 0x9100_03FD;
const LDP: u32 = 0xA8C1_7BFD;
const RET: u32 = 0xD65F_03C0;
const ADRP_X16: u32 = 0x9000_0010;
const LDR_X16: u32 = 0xF940_0210;
const BLR_X16: u32 = 0xD63F_0200;
const ADRP_X0: u32 = 0x9000_0000;
const LDR_X0: u32 = 0xF940_0000;
const LDR_W0_X0: u32 = 0xB940_0000; // ldr w0, [x0]
const MOV_W0_42: u32 = 0x5280_0540; // mov w0, #42
const NOP: u32 = 0xD503_201F;

const STRIPE: usize = 256 * 1024;

fn build_funcs<'a>(
    syms: &[Symbol],
    recs: &'a [CapVec<u8>],
) -> CapVec<RecordFunction<'a>> using alloc: Alloc<'_> {
    let mut out = CapVec::with_capacity(recs.len());
    for (&s, b) in syms.iter().zip(recs.iter()) {
        out.push(RecordFunction { symbol: s, record: read_v2(b.as_slice()), tier: Tier::Fast });
    }
    out
}

fn make_delta_fn(
    imm: u16,
    extra_nops: usize,
    call_fn: Option<Symbol>,
    load_data: Option<Target>,
    outside_name: Option<&str>,
    frame: Frame,
) -> CapVec<u8> using alloc: Alloc<'_> {
    let mut r = Emitted::new_in(alloc);
    r.code.extend_from_slice(&STP.to_le_bytes());
    r.code.extend_from_slice(&MOV_FP.to_le_bytes());
    let mov_imm = 0x5280_0000u32 | (u32::from(imm) << 5);
    r.code.extend_from_slice(&mov_imm.to_le_bytes());
    if let Some(target_sym) = call_fn {
        let at = u32::try_from(r.code.len()).unwrap();
        r.code.extend_from_slice(&ADRP_X16.to_le_bytes());
        r.code.extend_from_slice(&LDR_X16.to_le_bytes());
        r.code.extend_from_slice(&BLR_X16.to_le_bytes());
        let t = u32::try_from(r.targets.len()).unwrap();
        r.targets.push(Target { space: Space::Func, symbol: target_sym });
        r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: t, addend: 0 });
        r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t, addend: 0 });
    }
    if let Some(data_target) = load_data {
        let at = u32::try_from(r.code.len()).unwrap();
        r.code.extend_from_slice(&ADRP_X0.to_le_bytes());
        r.code.extend_from_slice(&LDR_X0.to_le_bytes());
        let t = u32::try_from(r.targets.len()).unwrap();
        r.targets.push(data_target);
        r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: t, addend: 0 });
        r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t, addend: 0 });
    }
    if let Some(c_name) = outside_name {
        let at = u32::try_from(r.code.len()).unwrap();
        r.code.extend_from_slice(&ADRP_X16.to_le_bytes());
        r.code.extend_from_slice(&LDR_X16.to_le_bytes());
        r.code.extend_from_slice(&BLR_X16.to_le_bytes());
        let t = r.outside(c_name);
        r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: t, addend: 0 });
        r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t, addend: 0 });
    }
    for _ in 0..extra_nops {
        r.code.extend_from_slice(&NOP.to_le_bytes());
    }
    r.code.extend_from_slice(&LDP.to_le_bytes());
    r.code.extend_from_slice(&RET.to_le_bytes());
    r.unwind_frame = Some(frame);
    declare(&mut r, &TestDeclares).unwrap();
    encoded(&seal(r).unwrap(), alloc).into_vec()
}

#[cfg(feature = "native")]
const RET_BYTES: [u8; 4] = 0xd65f_03c0u32.to_le_bytes();

const ZERO_BYTES: [u8; 8] = [0u8; 8];

const MOV_W0_10: u32 = 0x5280_0140; // mov w0, #10

const MOV_W0_32: u32 = 0x5280_0400; // mov w0, #32

const MOV_W0_5: u32 = 0x5280_00A0;  // mov w0, #5

#[cfg(feature = "native")]
const LIB_SYSTEM_TBD: &[u8] =
    b"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: '/usr/lib/libSystem.B.dylib'\n...\n";

#[cfg(feature = "native")]
const LIB_OBJC_TBD: &[u8] =
    b"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: '/usr/lib/libobjc.A.dylib'\n...\n";

#[cfg(feature = "native")]
const METAL_TBD: &[u8] = b"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: '/System/Library/Frameworks/Metal.framework/Versions/A/Metal'\n...\n";

#[cfg(feature = "native")]
const START: u64 = 0x4000;

#[cfg(feature = "native")]
const DESC_LEN: u64 = 48;

fn r16(buf: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(buf[at..at + 2].try_into().unwrap())
}

fn r32(buf: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(buf[at..at + 4].try_into().unwrap())
}

fn r64(buf: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(buf[at..at + 8].try_into().unwrap())
}

fn rcstr(buf: &[u8], at: usize) -> &str {
    let len = buf[at..].iter().position(|&b| b == 0).expect("NUL-terminated Mach-O string");
    core::str::from_utf8(&buf[at..at + len]).expect("UTF-8 Mach-O string")
}

#[cfg(feature = "native")]
const LIB_ICONV_TBD: &[u8] =
    b"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: '/usr/lib/libiconv.2.dylib'\n...\n";

fn parse_dylibs_and_ordinals<'a>(out: &'a [u8]) -> (CapVec<&'a str>, CapVec<u16>) using alloc: Alloc<'_> {
    let r32 = |at: usize| u32::from_le_bytes(out[at..at + 4].try_into().unwrap());
    let r64 = |at: usize| u64::from_le_bytes(out[at..at + 8].try_into().unwrap());
    let rcstr = |at: usize| -> &str {
        let len = out[at..].iter().position(|&b| b == 0).expect("NUL");
        core::str::from_utf8(&out[at..at + len]).expect("utf8")
    };
    let ncmds = usize::try_from(r32(16)).unwrap();
    let mut off = 32usize;
    let mut dylibs = CapVec::new();
    let mut fixups_off = None;
    for _ in 0..ncmds {
        let cmd = r32(off);
        let sz = usize::try_from(r32(off + 4)).unwrap();
        if cmd == macho::LC_LOAD_DYLIB {
            let name_off = usize::try_from(r32(off + 8)).unwrap();
            dylibs.push(rcstr(off + name_off));
        } else if cmd == macho::LC_DYLD_CHAINED_FIXUPS {
            fixups_off = Some(usize::try_from(r32(off + 8)).unwrap());
        }
        off += sz;
    }
    let fx = fixups_off.expect("LC_DYLD_CHAINED_FIXUPS");
    let imports_off = fx + usize::try_from(r32(fx + 8)).unwrap();
    let imports_count = usize::try_from(r32(fx + 16)).unwrap();
    let mut ordinals = CapVec::new();
    for k in 0..imports_count {
        let row = r64(imports_off + 16 * k);
        ordinals.push(u16::try_from(row & 0xFFFF).unwrap());
    }
    (dylibs, ordinals)
}

const APPLE_PAGE: u64 = 16_384;

const CHAIN_N: usize = MAX_CDSORT_CHAIN_LEN + 32;

const BL_BASE: u32 = 0x9400_0000;

const B_BASE: u32 = 0x1400_0000;

const SPACER_BYTES: usize = 132 * 1024 * 1024;

fn sym(name: &str) -> Symbol {
    Symbol::of_name(name)
}

fn func(name: &str) -> Target {
    Target { space: Space::Func, symbol: sym(name) }
}

/// A sealed, encoded `bzcode10` record of `code` with GOT sites `(at, target)` and calls of C names.
fn rec(code: &[u32], sites: &[(u32, Target)], outside: &[(u32, &str)]) -> RecordBytes<'static> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut r = Emitted::new_in(alloc);
    with alloc = alloc {
        for &inst in code {
            r.code.extend_from_slice(&inst.to_le_bytes());
        }
        for &(at, target) in sites {
            let index = r.target(target);
            r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: index, addend: 0 });
            r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: index, addend: 0 });
        }
        for &(at, name) in outside {
            let index = r.outside(name);
            r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: index, addend: 0 });
            r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: index, addend: 0 });
        }
    }
    declare(&mut r, &TestDeclares).unwrap();
    encoded(&seal(r).unwrap(), alloc)
}

/// `main`: calls `second`, then `exit` with what it returned. `second`: returns 42.
pub(super) fn tiny() -> (RecordBytes<'static>, RecordBytes<'static>) {
    let main = rec(
        &[STP, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, ADRP_X16, LDR_X16, BLR_X16, LDP, RET],
        &[(8, func("second"))],
        &[(20, "exit")],
    );
    let second = rec(&[MOV_W0_42, RET], &[], &[]);
    (main, second)
}

pub(super) fn program<'r>(functions: &'r [RecordFunction<'r>], data: &'r [Data<'r>], profile: Option<Profile<'r>>) -> RecordsProgramIn<'r> {
    RecordsProgramIn { name: "tiny", functions, data, entry: Entry::CMain { main: sym("main") }, panic: Panic::Unwind, personality: None, tls: None, profile, natives: None, exports: &[], inits: &[], bootstrap_init: None, symbol_names: &[], producer: None }
}

pub(super) fn functions<'r>(main: &'r [u8], second: &'r [u8]) -> [RecordFunction<'r>; 2] {
    [
        RecordFunction { symbol: sym("main"), record: read_v2(main), tier: Tier::Fast },
        RecordFunction { symbol: sym("second"), record: read_v2(second), tier: Tier::Fast },
    ]
}

pub(super) fn exported(program: &RecordsProgramIn<'_>, platform: Platform) -> TestBytes {
    let mut out = guard_bytes(CapVec::new());
    with alloc = blaze_own::testing::heap().alloc() { export_records(program, platform, &mut out) }.unwrap();
    out
}

struct TestDeclares;
impl Declares for TestDeclares {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        match t.space {
            Space::Func => Some(Declare { kind: DeclaredKind::Instance, item: 1, name: b"fn" }),
            Space::Static => Some(Declare { kind: DeclaredKind::Static, item: 1, name: b"" }),
            Space::Vtable => Some(Declare { kind: DeclaredKind::Vtable, item: 1, name: b"vt" }),
            Space::Tls => Some(Declare { kind: DeclaredKind::ThreadLocal, item: 1, name: b"" }),
            Space::Outside | Space::WeakOutside => None,
        }
    }
}

fn read_v2(bytes: &[u8]) -> RecordView<'_> {
    read_record(bytes).unwrap()
}

/// Prints `layout: main calls second by bl, exit through the GOT word at 0x4000, entry = main`.
#[test]
fn calls_in_reach_are_direct() {
    let (main, second) = tiny();
    let members = [
        Member { symbol: sym("main"), record: read_v2(main.as_slice()), tier: Some(Tier::Fast) },
        Member { symbol: sym("second"), record: read_v2(second.as_slice()), tier: Some(Tier::Fast) },
    ];
    let laid = lay_out(&members, &[], sym("main"), None, macho::plan(), 0, blaze_own::testing::heap().alloc()).unwrap();
    let home = |name: &str| laid.placed.iter().find(|p| p.symbol == sym(name)).unwrap().at;
    let (m, s) = (home("main"), home("second"));
    assert_eq!(laid.entry, m);
    let at = |pc: u64| read32(&laid.text, pc - laid.text_at);
    assert_eq!((at(m + 8), at(m + 12)), (NOP, NOP));
    assert_eq!(bl_target(at(m + 16), m + 16), Some(s));
    let word = adrp_ldr_target(at(m + 20), at(m + 24), m + 20).unwrap();
    assert_eq!(word, laid.got_at);
    assert_eq!(laid.imports.len(), 1);
    assert_eq!(laid.imports[0].name, "exit");
    assert_eq!(laid.fixups[0].to, FixTo::Bind { import: 0 });
    println!("layout: main calls second by bl, exit through the GOT word at {:#x}, entry = main", laid.got_at);
    with alloc = blaze_own::testing::heap().alloc() {
        laid.free();
    }
}

/// Prints `macho: <N> bytes, <P> pages hashed, 1 bind, byte-equal across two exports and either
/// input order` and the report's first line, `exported at the fast tier: 2 functions; the
/// optimized tier is not built yet`.
#[test]
fn macho_is_deterministic_and_valid() {
    let (main, second) = tiny();
    let fs = functions(main.as_slice(), second.as_slice());
    let one = exported(&program(&fs, &[], None), Platform::MacosArm64);
    let two = exported(&program(&fs, &[], None), Platform::MacosArm64);
    let reversed = [fs[1], fs[0]];
    let three = exported(&program(&reversed, &[], None), Platform::MacosArm64);
    assert_eq!(&one[..], &two[..]);
    assert_eq!(&one[..], &three[..]);
    let facts = check::macho(&one).unwrap();
    assert_eq!((facts.binds, facts.rebases), (1, 0));
    assert_eq!(facts.entry % 16, 0);
    let mut out = guard_bytes(CapVec::new());
    let summary = with alloc = blaze_own::testing::heap().alloc() { export_records(&program(&fs, &[], None), Platform::MacosArm64, &mut out) }.unwrap();
    let mut report = FixedString::<1024>::new();
    summary.report(&mut report).unwrap();
    let first = report.lines().next().unwrap();
    assert_eq!(first, "exported at the fast tier: 2 functions; the optimized tier is not built yet");
    println!(
        "macho: {} bytes, {} pages hashed, {} bind, byte-equal across two exports and either input order",
        one.len(),
        facts.pages,
        facts.binds
    );
    println!("{first}");
}

/// Prints `elf: <N> bytes, 2 binds (exit, __libc_start_main), byte-equal across two exports`.
#[test]
fn elf_is_deterministic_and_valid() {
    let (main, second) = tiny();
    let fs = functions(main.as_slice(), second.as_slice());
    let one = exported(&program(&fs, &[], None), Platform::LinuxArm64);
    let reversed = [fs[1], fs[0]];
    let two = exported(&program(&reversed, &[], None), Platform::LinuxArm64);
    assert_eq!(&one[..], &two[..]);
    let facts = check::elf(&one).unwrap();
    assert_eq!((facts.binds, facts.relative), (2, 0));
    assert_eq!(facts.entry % 16, 0);
    println!("elf: {} bytes, {} binds (exit, __libc_start_main), byte-equal across two exports", one.len(), facts.binds);
}

#[test]
fn elf_synthesizes_dso_handle_as_relative_not_dynsym() {
    let main = rec(
        &[STP, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, ADRP_X16, LDR_X16, BLR_X16, LDP, RET],
        &[],
        &[(8, "__dso_handle"), (20, "exit")],
    );
    let second = rec(&[MOV_W0_42, RET], &[], &[]);
    let fs = functions(main.as_slice(), second.as_slice());
    let bytes = exported(&program(&fs, &[], None), Platform::LinuxArm64);
    let facts = check::elf(&bytes).unwrap();
    // `__dso_handle` becomes an `R_AARCH64_RELATIVE` (ELF header, addend 0), leaving only
    // `exit` and `__libc_start_main` as dynamic binds.
    assert_eq!((facts.binds, facts.relative), (2, 1));
    assert!(!bytes.windows(b"__dso_handle".len()).any(|w| w == b"__dso_handle"), "__dso_handle must not appear in .dynstr");
}

/// The control: the writer with its page hashes taken before the last fixup is written. Prints
/// `planted: check: the code directory's hash of page <P> is not the page's SHA-256`.
#[test]
fn signing_before_the_last_fixup_is_caught() {
    let (main, second) = tiny();
    let fs = functions(main.as_slice(), second.as_slice());
    let clean = exported(&program(&fs, &[], None), Platform::MacosArm64);
    assert!(check::macho(&clean).is_ok());
    let planted = plant::with(Plant::SignBeforeLastFixup, || exported(&program(&fs, &[], None), Platform::MacosArm64));
    let Err(error) = check::macho(&planted) else { panic!("the checker passed a file signed before its last fixup") };
    assert!(matches!(error, CheckError::PageHash { .. }), "{error}");
    println!("planted: {error}");
}

/// Prints `refused: export: function <main> names Func <second>, which no function or datum
/// given places (rule: export never leaves a hole (run.md, "Export"))`.
#[test]
fn a_call_out_of_reach_is_refused() {
    let (main, _) = tiny();
    let fs = [RecordFunction { symbol: sym("main"), record: read_v2(main.as_slice()), tier: Tier::Fast }];
    let mut out = guard_bytes(CapVec::new());
    let Err(error) = (with alloc = blaze_own::testing::heap().alloc() { export_records(&program(&fs, &[], None), Platform::MacosArm64, &mut out) }) else {
        panic!("a call of a function not given was exported");
    };
    assert_eq!(error, ExportError::OutOfReach { from: sym("main"), target: func("second") });
    println!("refused: {error}");
}

/// Prints `folded: 2 equal records, 1 copy of code`.
#[test]
fn equal_records_are_placed_once() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let a = rec(&[MOV_W0_42, RET], &[], &[]);
        let main = rec(
            &[STP, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, ADRP_X16, LDR_X16, BLR_X16, LDP, RET],
            &[(8, func("f")), (20, func("g"))],
            &[],
        );
        let members = [
            Member { symbol: sym("main"), record: read_v2(main.as_slice()), tier: Some(Tier::Fast) },
            Member { symbol: sym("f"), record: read_v2(a.as_slice()), tier: Some(Tier::Fast) },
            Member { symbol: sym("g"), record: read_v2(a.as_slice()), tier: Some(Tier::Fast) },
        ];
        let laid = lay_out(&members, &[], sym("main"), None, macho::plan(), 0, blaze_own::testing::heap().alloc()).unwrap();
        let home = |name: &str| *laid.placed.iter().find(|p| p.symbol == sym(name)).unwrap();
        assert_eq!(home("f").at, home("g").at);
        assert_eq!(laid.placed.iter().filter(|p| p.folded).count(), 1);
        println!("folded: 2 equal records, 1 copy of code");
        laid.free();
    }
}

/// Prints `profile: second placed first; the identity moves with the profile's digest`.
#[test]
fn the_profile_orders_and_is_in_the_identity() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let (main, second) = tiny();
        let fs = functions(main.as_slice(), second.as_slice());
        let members = [
            Member { symbol: sym("main"), record: read_v2(main.as_slice()), tier: Some(Tier::Fast) },
            Member { symbol: sym("second"), record: read_v2(second.as_slice()), tier: Some(Tier::Fast) },
        ];
        let hot = [sym("second")];
        let profile = Profile { digest: [7; 32], hot: &hot };
        let laid = lay_out(&members, &[], sym("main"), Some(profile), elf::plan(), 0, blaze_own::testing::heap().alloc()).unwrap();
        assert_eq!(laid.placed[0].symbol, sym("second"));
        let mut out = guard_bytes(CapVec::new());
        let with = export_records(&program(&fs, &[], Some(profile)), Platform::MacosArm64, &mut out).unwrap();
        let without = export_records(&program(&fs, &[], None), Platform::MacosArm64, &mut out).unwrap();
        assert_ne!(with.identity, without.identity);
        assert_eq!(with.profile, Some([7; 32]));
        println!("profile: second placed first; the identity moves with the profile's digest");
        laid.free();
    }
}

/// A static read through `adrp; add` and a vtable holding `main`'s address (one rebase).
/// Prints `data: the static's load is adrp+add to its home; 1 rebase for the vtable's word`.
#[test]
fn statics_and_vtables_are_placed_and_fixed() {
    let st = Target { space: Space::Static, symbol: sym("ANSWER") };
    let vt = Target { space: Space::Vtable, symbol: sym("VTABLE") };
    let main = rec(&[ADRP_X0, LDR_X0, LDR_W0_X0, RET], &[(0, st)], &[]);
    let answer = 42u64.to_le_bytes();
    let table = [0u8; 8];
    let words = [DataWord { at: 0, target: Some(func("main")), addend: 0 }];
    let data = [
        Data { target: st, bytes: &answer, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly },
        Data { target: vt, bytes: &table, align: 8, words: &words, outside: &[], place: DataPlace::ReadOnly },
    ];
    let members = [Member { symbol: sym("main"), record: read_v2(main.as_slice()), tier: Some(Tier::Fast) }];
    let laid = lay_out(&members, &data, sym("main"), None, macho::plan(), 0, blaze_own::testing::heap().alloc()).unwrap();
    let m = laid.entry;
    let x = |pc: u64| read32(&laid.text, pc - laid.text_at);
    let to = adrp_add_target(x(m), x(m + 4), m).unwrap();
    assert_eq!(&laid.konst[usize::try_from(to - laid.const_at).expect("file offset")..][..8], &answer);
    assert_eq!(laid.fixups.len(), 1);
    assert!(matches!(laid.fixups[0].to, FixTo::Rebase { target } if target == m));
    let fs = [RecordFunction { symbol: sym("main"), record: read_v2(main.as_slice()), tier: Tier::Fast }];
    let file = exported(&program(&fs, &data, None), Platform::MacosArm64);
    let facts = check::macho(&file).unwrap();
    assert_eq!((facts.rebases, facts.binds), (1, 0));
    println!("data: the static's load is adrp+add to its home; {} rebase for the vtable's word", facts.rebases);
    with alloc = blaze_own::testing::heap().alloc() {
        laid.free();
    }
}

/// Rust `Space::Tls` layout and format checks on both Mach-O arm64 and ELF arm64:
/// initialized TLS (`ReadOnly`), zero-initialized TLS (`Zeroed`), TLS with a relocated pointer
/// (`DataWord` to a regular static), and a relro `Word` naming a `Space::Tls` index plus addend.
#[test]
fn rust_tls_macho_and_elf_layout_and_determinism() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let desc_sym = sym("TLS_DESC");
        let ender_sym = sym("tls_ender");
        let desc_target = Target { space: Space::Static, symbol: desc_sym };
        let st_target = Target { space: Space::Static, symbol: sym("SHARED_VAL") };
        let tls_init = Target { space: Space::Tls, symbol: sym("TLS_INIT") };
        let tls_zero = Target { space: Space::Tls, symbol: sym("TLS_ZERO") };
        let tls_ptr = Target { space: Space::Tls, symbol: sym("TLS_PTR") };

        // Build `main`: loads DESC, TLS_INIT, TLS_ZERO, TLS_PTR; also has a relro word naming
        // TLS_ZERO with addend +5 (must fold to integer index + 5, not a rebase).
        let main_bytes = {
            let mut r = Emitted::new_in(alloc);
            let code = [
                ADRP_X0, LDR_X0, // 0: DESC
                ADRP_X0, LDR_X0, // 8: TLS_INIT
                ADRP_X0, LDR_X0, // 16: TLS_ZERO
                ADRP_X0, LDR_X0, // 24: TLS_PTR
                MOV_W0_42, RET,  // 32, 36
            ];
            for inst in code {
                r.code.extend_from_slice(&inst.to_le_bytes());
            }
            r.relro.resize(8, 0);
            r.targets.push(desc_target);
            r.targets.push(tls_init);
            r.targets.push(tls_zero);
            r.targets.push(tls_ptr);
            for (k, at) in [0u32, 8, 16, 24].into_iter().enumerate() {
                let t = u32::try_from(k).unwrap();
                r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: t, addend: 0 });
                r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t, addend: 0 });
            }
            r.words.push(blaze_code::record::Word { at: 0, target: 2, addend: 5 });
            declare(&mut r, &TestDeclares).unwrap();
            encoded(&seal(r).unwrap(), alloc)
        };
        let ender_bytes = rec(&[RET], &[], &[]);
        let shared_bytes = 99u64.to_le_bytes();
        let init_bytes = 40u64.to_le_bytes();
        let ptr_bytes = [0u8; 8];
        let ptr_words = [DataWord { at: 0, target: Some(st_target), addend: 0 }];
        let data = [
            Data { target: st_target, bytes: &shared_bytes, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly },
            Data { target: tls_init, bytes: &init_bytes, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly },
            Data { target: tls_zero, bytes: &[], align: 16, words: &[], outside: &[], place: DataPlace::Zeroed { len: 16 } },
            Data { target: tls_ptr, bytes: &ptr_bytes, align: 8, words: &ptr_words, outside: &[], place: DataPlace::ReadOnly },
        ];
        let data_rev = [data[3], data[2], data[1], data[0]];
        let fs = [
            RecordFunction { symbol: sym("main"), record: read_v2(main_bytes.as_slice()), tier: Tier::Fast },
            RecordFunction { symbol: ender_sym, record: read_v2(ender_bytes.as_slice()), tier: Tier::Fast },
        ];
        let fs_rev = [fs[1], fs[0]];
        let tls_rt = Some(TlsRuntime { descriptor: desc_sym, ender: ender_sym });

        // Check layout internals on macOS plan directly.
        let members = [
            Member { symbol: sym("main"), record: read_v2(main_bytes.as_slice()), tier: Some(Tier::Fast) },
            Member { symbol: ender_sym, record: read_v2(ender_bytes.as_slice()), tier: Some(Tier::Fast) },
        ];
        let laid = lay_out_with_tls(
            &members,
            &data,
            sym("main"),
            None,
            macho::plan(),
            0,
            Some(TlsPlan { descriptor: desc_sym, initial_root: 0 }),
            InitPlan::default(),
        )
        .unwrap();
        assert!(laid.has_tls);
        assert_eq!(laid.tls_count, 3);
        let m = laid.entry;
        let at = |pc: u64| read32(&laid.text, pc - laid.text_at);
        // DESC is relaxed to adrp+add into writable data; check header fields (key=0, root=0, count=3, cap=3).
        let desc_at = adrp_add_target(at(m), at(m + 4), m).unwrap();
        let desc_off = usize::try_from(desc_at - laid.data_at).unwrap();
        let read_u64 = |buf: &[u8], off: usize| u64::from_le_bytes(buf[off..off + 8].try_into().unwrap());
        assert_eq!(read_u64(&laid.data, desc_off), 0);
        assert_eq!(read_u64(&laid.data, desc_off + 8), 0);
        assert_eq!(read_u64(&laid.data, desc_off + 16), 3);
        assert_eq!(read_u64(&laid.data, desc_off + 24), 3);
        // All three Space::Tls sites keep `adrp; ldr` pointing to distinct index words holding 0, 1, 2.
        let mut loaded = [0u64; 3];
        for (idx, site_off) in [8u64, 16, 24].into_iter().enumerate() {
            let word_at = adrp_ldr_target(at(m + site_off), at(m + site_off + 4), m + site_off).unwrap();
            let off = usize::try_from(word_at - laid.const_at).unwrap();
            loaded[idx] = read_u64(&laid.konst, off);
        }
        let zero_idx = loaded[1];
        loaded.sort_unstable();
        assert_eq!(loaded, [0, 1, 2]);
        // Relro word for TLS_ZERO + 5 holds integer `zero_idx + 5`, NOT a fixup.
        let relro_at = laid.const_at + u64::try_from(laid.konst.len()).unwrap();
        let found_relro = laid.konst.windows(8).any(|w| u64::from_le_bytes(w.try_into().unwrap()) == zero_idx + 5);
        assert!(found_relro && relro_at > laid.const_at);

        // Full export on macOS arm64: deterministic across reversed input order, valid Mach-O with `__mod_init_func`.
        let prog_a = RecordsProgramIn {
            name: "tls-test",
            functions: &fs,
            data: &data,
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Unwind,
            personality: None,
            tls: tls_rt,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };
        let prog_b = RecordsProgramIn { functions: &fs_rev, data: &data_rev, ..prog_a };
        let mut mac_a = guard_bytes(CapVec::new());
        let mut mac_b = guard_bytes(CapVec::new());
        export_records(&prog_a, Platform::MacosArm64, &mut mac_a).unwrap();
        export_records(&prog_b, Platform::MacosArm64, &mut mac_b).unwrap();
        assert_eq!(&mac_a[..], &mac_b[..], "Mach-O TLS export must be deterministic");
        let mac_facts = check::macho(&mac_a).unwrap();
        assert!(matches!(mac_facts.mod_init, Some((_, 8))), "Mach-O TLS export must emit 8-byte __mod_init_func");
        assert_eq!(mac_facts.binds, 1, "Mach-O TLS export binds pthread_key_create");
        // Rebases: __mod_init_func (1) + DESC.vars (1) + 3 VarRow.init (3) + TLS_PTR DataWord (1) = 6.
        assert_eq!(mac_facts.rebases, 6);

        // Full export on Linux arm64: deterministic across reversed input order, valid ELF with PT_TLS.
        let mut elf_a = guard_bytes(CapVec::new());
        let mut elf_b = guard_bytes(CapVec::new());
        export_records(&prog_a, Platform::LinuxArm64, &mut elf_a).unwrap();
        export_records(&prog_b, Platform::LinuxArm64, &mut elf_b).unwrap();
        assert_eq!(&elf_a[..], &elf_b[..], "ELF TLS export must be deterministic");
        let elf_facts = check::elf(&elf_a).unwrap();
        assert_eq!(elf_facts.tls, Some((0, 16, 16)), "ELF TLS export must emit PT_TLS (filesz=0, memsz=16 for own+hosted slots, align=16)");
        assert_eq!(elf_facts.binds, 2, "ELF TLS export binds __libc_start_main and pthread_key_create");
        // Rebases: DESC.vars (1) + 3 VarRow.init (3) + TLS_PTR DataWord (1) = 5.
        assert_eq!(elf_facts.relative, 5);
        let phoff = usize::try_from(r64(&elf_b, 32)).unwrap();
        let headers = (0..usize::from(r16(&elf_b, 56))).map(|i| phoff + i * 56);
        let relro = headers.clone().find(|&at| r32(&elf_b, at) == crate::elf::PT_GNU_RELRO).unwrap();
        let filesz = r64(&elf_b, relro + 32);
        crate::bytes::set64(&mut elf_b, relro + 32, filesz - 1);
        assert!(check::elf(&elf_b).is_err());
        crate::bytes::set64(&mut elf_b, relro + 32, filesz);
        let memsz = r64(&elf_b, relro + 40);
        for invalid in [memsz - 1, memsz + crate::elf::PAGE] {
            crate::bytes::set64(&mut elf_b, relro + 40, invalid);
            assert!(check::elf(&elf_b).is_err());
        }
        crate::bytes::set64(&mut elf_b, relro + 40, memsz);
        let note = headers.into_iter().find(|&at| r32(&elf_b, at) == 4).unwrap(); // PT_NOTE
        crate::bytes::set32(&mut elf_b, note, crate::elf::PT_GNU_RELRO);
        assert!(check::elf(&elf_b).is_err());
        laid.free();
    }
}

/// Every Rust `Space::Tls` refusal names the offending item and rule.
#[test]
fn rust_tls_refusals_are_named() {
    let alloc = blaze_own::testing::heap().alloc();
    let desc_sym = sym("TLS_DESC");
    let ender_sym = sym("tls_ender");
    let tls_a = Target { space: Space::Tls, symbol: sym("TLS_A") };
    let val = 7u64.to_le_bytes();
    let main_tls = rec(&[ADRP_X0, LDR_X0, MOV_W0_42, RET], &[(0, tls_a)], &[]);
    let main_plain = rec(&[MOV_W0_42, RET], &[], &[]);
    let ender = rec(&[RET], &[], &[]);
    let tls_datum = [Data { target: tls_a, bytes: &val, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly }];
    let mut out = guard_bytes(CapVec::new());

    // 1. Space::Tls datum without TlsRuntime -> NoTlsRuntime.
    let fs_plain = [RecordFunction { symbol: sym("main"), record: read_v2(main_plain.as_slice()), tier: Tier::Fast }];
    let p = RecordsProgramIn {
        name: "t",
        functions: &fs_plain,
        data: &tls_datum,
        entry: Entry::CMain { main: sym("main") },
        panic: Panic::Unwind,
        personality: None,
        tls: None,
        profile: None,
        natives: None,
        exports: &[],
        inits: &[],
        bootstrap_init: None,
        symbol_names: &[],
        producer: None,
    };
    assert_eq!(with alloc = alloc { export_records(&p, Platform::MacosArm64, &mut out) }, Err(ExportError::NoTlsRuntime { target: tls_a }));

    // 2. Space::Tls target in code without TlsRuntime -> NoTlsRuntime.
    let fs_tls = [RecordFunction { symbol: sym("main"), record: read_v2(main_tls.as_slice()), tier: Tier::Fast }];
    let p = RecordsProgramIn { functions: &fs_tls, data: &[], tls: None, ..p };
    assert_eq!(with alloc = alloc { export_records(&p, Platform::MacosArm64, &mut out) }, Err(ExportError::NoTlsRuntime { target: tls_a }));

    // 3. TlsRuntime whose ender is not placed -> TlsEnderNotPlaced.
    let rt = Some(TlsRuntime { descriptor: desc_sym, ender: ender_sym });
    let p = RecordsProgramIn { functions: &fs_tls, data: &tls_datum, tls: rt, ..p };
    assert_eq!(with alloc = alloc { export_records(&p, Platform::MacosArm64, &mut out) }, Err(ExportError::TlsEnderNotPlaced { ender: ender_sym }));

    // 4. Space::Tls target in code with no datum -> OutOfReach.
    let fs_both = [
        RecordFunction { symbol: sym("main"), record: read_v2(main_tls.as_slice()), tier: Tier::Fast },
        RecordFunction { symbol: ender_sym, record: read_v2(ender.as_slice()), tier: Tier::Fast },
    ];
    let p = RecordsProgramIn { functions: &fs_both, data: &[], tls: rt, ..p };
    assert_eq!(with alloc = alloc { export_records(&p, Platform::MacosArm64, &mut out) }, Err(ExportError::OutOfReach { from: sym("main"), target: tls_a }));

    // 5. DataWord pointing at Space::Tls -> DataTlsTarget.
    let bad_words = [DataWord { at: 0, target: Some(tls_a), addend: 0 }];
    let bad_st = Target { space: Space::Static, symbol: sym("BAD_ST") };
    let data_bad_word = [
        Data { target: tls_a, bytes: &val, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly },
        Data { target: bad_st, bytes: &val, align: 8, words: &bad_words, outside: &[], place: DataPlace::ReadOnly },
    ];
    let p = RecordsProgramIn { functions: &fs_both, data: &data_bad_word, tls: rt, ..p };
    assert_eq!(with alloc = alloc { export_records(&p, Platform::MacosArm64, &mut out) }, Err(ExportError::DataTlsTarget { from: bad_st, target: tls_a }));

    // 6. Call triple on Space::Tls -> CallOfData.
    let main_call = rec(&[ADRP_X16, LDR_X16, BLR_X16, RET], &[(0, tls_a)], &[]);
    let fs_call = [
        RecordFunction { symbol: sym("main"), record: read_v2(main_call.as_slice()), tier: Tier::Fast },
        RecordFunction { symbol: ender_sym, record: read_v2(ender.as_slice()), tier: Tier::Fast },
    ];
    let p = RecordsProgramIn { functions: &fs_call, data: &tls_datum, tls: rt, ..p };
    assert_eq!(with alloc = alloc { export_records(&p, Platform::MacosArm64, &mut out) }, Err(ExportError::CallOfData { from: sym("main"), at: 0 }));

    // 7. User static colliding with TlsRuntime::descriptor -> TwoData.
    let desc_target = Target { space: Space::Static, symbol: desc_sym };
    let collide_data = [Data { target: desc_target, bytes: &val, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly }];
    let fs_plain_ender = [
        RecordFunction { symbol: sym("main"), record: read_v2(main_plain.as_slice()), tier: Tier::Fast },
        RecordFunction { symbol: ender_sym, record: read_v2(ender.as_slice()), tier: Tier::Fast },
    ];
    let p = RecordsProgramIn { functions: &fs_plain_ender, data: &collide_data, tls: rt, ..p };
    assert_eq!(with alloc = alloc { export_records(&p, Platform::MacosArm64, &mut out) }, Err(ExportError::TwoData { target: desc_target }));

    // 8. `OWN_DATUM` (`target: None`) in Space::Tls (an immutable `'static` sub-allocation
    //    appended inside the read-only TLS template by `make_template_entry`) rebases cleanly
    //    into `__DATA_CONST` so every thread's copy shares the immutable pointee.
    let self_words = [DataWord { at: 0, target: None, addend: 8 }];
    let mut tls_with_tail = [0u8; 16];
    tls_with_tail[8..10].copy_from_slice(b"hi");
    let self_tls_data = [Data { target: tls_a, bytes: &tls_with_tail, align: 8, words: &self_words, outside: &[], place: DataPlace::ReadOnly }];
    let p = RecordsProgramIn { functions: &fs_both, data: &self_tls_data, tls: rt, ..p };
    let exported = with alloc = alloc { export_records(&p, Platform::MacosArm64, &mut out) }.expect("TLS template OWN_DATUM tail rebase");
    assert_eq!(exported.imports, 1, "pthread_key_create");
    check::macho(&out).expect("Mach-O valid with TLS OWN_DATUM tail rebase");

    // 9. Space::Outside import referenced only by a Space::Tls template is gathered and bound.
    let ext_sym = sym("puts");
    let ext_target = Target { space: Space::Outside, symbol: ext_sym };
    let ext_words = [DataWord { at: 0, target: Some(ext_target), addend: 0 }];
    let ext_outside = [(ext_sym, "puts")];
    let ext_tls_data = [Data { target: tls_a, bytes: &val, align: 8, words: &ext_words, outside: &ext_outside, place: DataPlace::ReadOnly }];
    let p = RecordsProgramIn { functions: &fs_both, data: &ext_tls_data, tls: rt, ..p };
    let exported = with alloc = alloc { export_records(&p, Platform::MacosArm64, &mut out) }.expect("TLS template outside import");
    assert_eq!(exported.imports, 2, "pthread_key_create + puts");
    check::macho(&out).expect("Mach-O valid with TLS outside import and 16B-aligned __const");
}

/// Regression: when `eh_room` reserves more pages after `__text` than `eh_sections` actually
/// needs (`up(eh.end(), PAGE) < laid.const_at`), Mach-O must still place `__DATA_CONST`'s bytes
/// at `laid.const_at` rather than right after `text_size`.
#[test]
fn macho_const_segment_lands_at_const_at_when_eh_leaves_page_gap() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let magic = 0xCAFE_BABE_1234_5678u64.to_le_bytes();
        let ro = Target { space: Space::Static, symbol: sym("RO_MAGIC") };
        let main = rec(&[ADRP_X0, LDR_X0, MOV_W0_42, RET], &[(0, ro)], &[]);
        let members = [Member { symbol: sym("main"), record: read_v2(main.as_slice()), tier: Some(Tier::Fast) }];
        let data = [Data { target: ro, bytes: &magic, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly }];
        let tail = 0x8000u64;
        let laid = lay_out(&members, &data, sym("main"), None, macho::plan_for(None), tail, alloc).unwrap();
        let eh = crate::eh_out::eh_sections(&laid, &members, None, Platform::MacosArm64).unwrap();
        let text_size = (eh.end() + 0x3FFF) & !0x3FFF;
        assert!(
            laid.const_at > text_size,
            "test setup must leave at least one page gap between text_size ({text_size:#x}) and const_at ({:#x})",
            laid.const_at
        );

        let mut out = blaze_own::cap::Vec::new();
        macho::write(&laid, &eh, "const-gap", &[0u8; 32], &mut out).unwrap();
        check::macho(&out).unwrap();
        let const_at = usize::try_from(laid.const_at).expect("const_at");
        assert_eq!(
            &out[const_at..const_at + laid.konst.len()],
            &laid.konst[..],
            "__DATA_CONST bytes must be written at laid.const_at, not text_size"
        );
        assert!(
            out[const_at..const_at + laid.konst.len()].windows(magic.len()).any(|w| w == magic),
            "RO_MAGIC payload must be present inside __DATA_CONST at laid.const_at"
        );
        out.free();
        eh.free();
        laid.free();
    }
}

/// Builds a synthetic `NativePlatform::LinuxArm64` `Image` matching `blaze_native::layout::lay`'s
/// `Layout::LINUX_ARM64` shape:
/// - `Text` (`0x1_0000`, 8 bytes): `c_entry` (`0x1_0000`), `c_init` (`0x1_0004`).
/// - `EhFrame` (`0x1_0008`, 32 bytes): 1 CIE + 1 FDE at `0x1_0010` covering `c_init` (`0x1_0004`).
/// - `Got` (`0x2_0000`, 0x20 bytes): `puts` (`GLOB_DAT`), optional `TlsReloc::TpRel` (offset 0) & `Desc` (offset 8).
/// - `Data` (`0x3_0000`, 0x68 bytes): BNL2 descriptor, names (`rust_cb`), pointer row, rebase (`0x3_0050 -> c_entry`),
///   weak import (`0x3_0058 -> weak_hook + 8`), `FixTo::Word { index: 0 }` (`0x3_0060`).
/// - `Words` (`0x3_0068`, 8 bytes): word 0 (`rust_cb`).
/// - `Inits` (`0x3_0070`, 8 bytes): init 0 (`c_init`).
/// - Optional `ThreadData` (`0x3_0080` or `0x3_0088`, 8 bytes, value `0x1122_3344_5566_7788`) + `ThreadZero` (8 bytes).
/// - `Zero` (16 bytes).
/// - Libraries: `c`, `pthread` (both `libc.so.6`, deduplicated), `m` (`libm.so.6`), `gcc_s` (`libgcc_s.so.1`).
#[cfg(feature = "native")]
fn linux_native_image(
    with_tls: bool,
    tdata_at: u64,
    tls_align_log2: u8,
) -> blaze_native::image::Image<'static> using alloc: Alloc<'_> {
    use blaze_native::Platform as NativePlatform;
    use blaze_native::image::{EhPointer, FixTo as NativeFix, Fixup as NativeFixup, Frame as NativeFrame, Image, Import as NativeImport, Placed as NativePlaced, Region, TlsReloc};
    use blaze_native::libraries::{Library, LibraryKind, Source, source};

    const START: u64 = 0x1_0000;
    let put32 = |bytes: &mut [u8], at: u64, value: u32| {
        let i = usize::try_from(at - START).expect("native image offset");
        bytes[i..i + 4].copy_from_slice(&value.to_le_bytes());
    };
    let put64 = |bytes: &mut [u8], at: u64, value: u64| {
        let i = usize::try_from(at - START).expect("native image offset");
        bytes[i..i + 8].copy_from_slice(&value.to_le_bytes());
    };

    let (tdata_len, tbss_at, tbss_len, init_end, zero_at) = if with_tls {
        (8u64, tdata_at + 8, 8u64, tdata_at + 8, tdata_at + 16)
    } else {
        (0u64, 0x3_0078u64, 0u64, 0x3_0078u64, 0x3_0078u64)
    };

    let mut regions = CapVec::new();
    let rows: [(Region, u64, u64, u8); 12] = [
        (Region::Text, 0x1_0000, 8, 2),
        (Region::Const, 0x1_0008, 0, 0),
        (Region::EhFrame, 0x1_0008, 32, 3),
        (Region::UnwindInfo, 0x1_0028, 0, 2),
        (Region::Got, 0x2_0000, 0x20, 4),
        (Region::Data, 0x3_0000, 0x68, 3),
        (Region::Words, 0x3_0068, 8, 3),
        (Region::Inits, 0x3_0070, 8, 3),
        (Region::ThreadVars, 0x3_0078, 0, 3),
        (Region::ThreadData, if with_tls { tdata_at } else { 0x3_0078 }, tdata_len, tls_align_log2),
        (Region::ThreadZero, tbss_at, tbss_len, 3),
        (Region::Zero, zero_at, 16, 3),
    ];
    for (region, at, len, align_log2) in rows {
        regions.push(NativePlaced { region, at, len, align_log2 });
    }
    let mut bytes = CapVec::new();
    bytes.resize(usize::try_from(init_end - START).expect("file offset"), 0);
    put32(&mut bytes, 0x1_0000, RET);
    put32(&mut bytes, 0x1_0004, RET);
    // Minimal 8-byte CIE at 0x1_0008 (len=4, id=0) + 24-byte FDE at 0x1_0010 (len=20, cie_ptr=12, pc_begin at 0x1_0018, range=4).
    put32(&mut bytes, 0x1_0008, 4);
    put32(&mut bytes, 0x1_000C, 0);
    put32(&mut bytes, 0x1_0010, 20);
    put32(&mut bytes, 0x1_0014, 12);
    put32(&mut bytes, 0x1_0018, u32::from_le_bytes((0x1_0004i32 - 0x1_0018).to_le_bytes()));
    put32(&mut bytes, 0x1_001C, 4);
    // BNL2 descriptor header at 0x3_0000.
    put32(&mut bytes, 0x3_0000, 0x424e_4c32);
    put32(&mut bytes, 0x3_0004, 1);
    put32(&mut bytes, 0x3_0008, 1);
    put32(&mut bytes, 0x3_000C, 1);
    put64(&mut bytes, 0x3_0010, 0x3_0068);
    put64(&mut bytes, 0x3_0018, 0x3_0070);
    put64(&mut bytes, 0x3_0020, 0x3_0040);
    put64(&mut bytes, 0x3_0028, 0x3_0030);
    // Plant non-zero values in relocated slots to verify RELA zeroing.
    put64(&mut bytes, 0x2_0000, 0x1111_2222_3333_4444);
    put64(&mut bytes, 0x2_0008, 0x5555_6666_7777_8888);
    put64(&mut bytes, 0x2_0010, 0x9999_AAAA_BBBB_CCCC);
    put64(&mut bytes, 0x2_0018, 0xDDDD_EEEE_FFFF_0001);
    put64(&mut bytes, 0x3_0050, 0xDEAD);
    put64(&mut bytes, 0x3_0058, 0xCAFE);
    put64(&mut bytes, 0x3_0060, 0xBEEF);
    put64(&mut bytes, 0x3_0068, 0xF00D);
    put64(&mut bytes, 0x3_0070, 0x1234);
    if with_tls {
        put64(&mut bytes, tdata_at, 0x1122_3344_5566_7788);
    }

    let mut fixups = CapVec::new();
    fixups.push(NativeFixup { at: 0x2_0000, to: NativeFix::Import { index: 0, addend: 0 } });
    fixups.push(NativeFixup { at: 0x3_0050, to: NativeFix::rebase(0x1_0000) });
    fixups.push(NativeFixup { at: 0x3_0058, to: NativeFix::Import { index: 1, addend: 8 } });
    fixups.push(NativeFixup { at: 0x3_0060, to: NativeFix::Word { index: 0 } });
    fixups.push(NativeFixup { at: 0x3_0070, to: NativeFix::rebase(0x1_0004) });

    let mut tls = CapVec::new();
    if with_tls {
        tls.push(TlsReloc::TpRel { got_at: 0x2_0008, offset: 0 });
        tls.push(TlsReloc::Desc { got_at: 0x2_0010, offset: 8 });
    }

    let mut imports = CapVec::new();
    imports.push(NativeImport { name: b"puts", weak: false });
    imports.push(NativeImport { name: b"weak_hook", weak: true });

    let mut exports = CapVec::new();
    exports.push((b"__blaze_native_v1".as_slice(), 0x3_0000));
    exports.push((b"c_entry".as_slice(), 0x1_0000));
    exports.push((b"c_init".as_slice(), 0x1_0004));

    let mut words = CapVec::new();
    words.push(b"rust_cb".as_slice());

    let mut libraries = CapVec::new();
    for name in ["c", "pthread", "m", "gcc_s"] {
        match source(NativePlatform::LinuxArm64, Library { kind: LibraryKind::Dylib, name }) {
            Ok(Source::Linked(linked)) => libraries.push(linked),
            other @ (Ok(Source::Stub(_)) | Err(_)) => panic!("unexpected library resolution for `{name}`: {other:?}"),
        }
    }

    let mut frames = CapVec::new();
    frames.push(NativeFrame { at: 0x1_0010, len: 24, start: 0x1_0004, range: 4 });
    let mut eh_pointers = CapVec::new();
    eh_pointers.push(EhPointer { at: 0x1_0018, width: 4, to: 0x1_0004, minus: 0x1_0018 });

    Image {
        platform: NativePlatform::LinuxArm64,
        regions,
        bytes,
        file_start: START,
        end: zero_at + 16,
        fixups,
        tls,
        imports,
        exports,
        words,
        inits: 1,
        descriptor_at: 0x3_0000,
        libraries,
        unwind: CapVec::new(),
        frames,
        eh_pointers,
    }
}

/// Full ELF arm64 native C image merge: Rust->C direct calls (`c_entry` dropped from `.dynsym`
/// into `R_AARCH64_RELATIVE`), C->Rust `Word` callbacks (`rust_cb` direct `R_AARCH64_RELATIVE` in
/// both `Words` and `FixTo::Word`), `DT_INIT_ARRAY`, deduplicated `DT_NEEDED`, `GLOB_DAT` /
/// `ABS64` (including `STB_WEAK` + addend), `R_AARCH64_TLS_TPREL64` + `R_AARCH64_TLSDESC` +
/// `PT_TLS`, `.eh_frame_hdr` native FDE integration, RELA cell zeroing, and determinism.
#[test]
#[cfg(feature = "native")]
fn elf_native_merge_full_end_to_end() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let img = LinearGuard::new(linux_native_image(true, 0x3_0080, 3), move |v| v.drop_with(alloc));
        // `main` calls `c_entry` (defined by native image -> direct RELATIVE!) and `exit` (external).
        let main_rec = rec(
            &[STP, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, ADRP_X16, LDR_X16, BLR_X16, LDP, RET],
            &[],
            &[(8, "c_entry"), (20, "exit")],
        );
        let rust_cb_rec = rec(&[MOV_W0_42, RET], &[], &[]);
        let fs = [
            RecordFunction { symbol: sym("main"), record: read_v2(main_rec.as_slice()), tier: Tier::Fast },
            RecordFunction { symbol: sym("rust_cb"), record: read_v2(rust_cb_rec.as_slice()), tier: Tier::Fast },
        ];
        let fs_rev = [fs[1], fs[0]];
        let c_exports = [CExport { name: b"rust_cb", symbol: sym("rust_cb") }];
        let prog = RecordsProgramIn {
            name: "elf-native",
            functions: &fs,
            data: &[],
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Unwind,
            personality: None,
            tls: None,
            profile: None,
            natives: Some(&img),
            exports: &c_exports,
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };
        let prog_rev = RecordsProgramIn { functions: &fs_rev, ..prog };

        let mut out1 = guard_bytes(CapVec::new());
        let mut out2 = guard_bytes(CapVec::new());
        let summary = export_records(&prog, Platform::LinuxArm64, &mut out1).unwrap();
        export_records(&prog_rev, Platform::LinuxArm64, &mut out2).unwrap();
        assert_eq!(&out1[..], &out2[..], "ELF native merge export must be deterministic across input orders");

        // 1. Validate with `check::elf`.
        let facts = check::elf(&out1).unwrap();
        assert_eq!(facts.needed, 3, "DT_NEEDED: libc.so.6, libm.so.6, libgcc_s.so.1");
        assert_eq!(facts.relative, 5, "1 direct program import (c_entry) + 4 native relatives (rebase, Word ptr, Words[0], Inits[0])");
        assert_eq!(facts.binds, 4, "__libc_start_main, exit, puts, weak_hook");
        assert_eq!(facts.tls_relocs, 2, "TlsTpRel + TlsDesc");
        assert_eq!(facts.tls, Some((8, 16, 8)), "PT_TLS: 8B .tdata + 8B .tbss, align 8");
        assert_eq!(summary.imports, 4, "Exported::imports drops direct c_entry and counts the 4 remaining binds");

        // 2. Independently parse program headers, `.dynamic`, `.dynsym`, `.rela.dyn`, `PT_TLS`, `PT_GNU_EH_FRAME`.
        let u16_at = |at: usize| u16::from_le_bytes(out1[at..at + 2].try_into().unwrap());
        let u32_at = |at: usize| u32::from_le_bytes(out1[at..at + 4].try_into().unwrap());
        let u64_at = |at: usize| u64::from_le_bytes(out1[at..at + 8].try_into().unwrap());
        let cstr = |at: usize| -> &[u8] {
            let len = out1[at..].iter().position(|&b| b == 0).unwrap();
            &out1[at..at + len]
        };

        let phoff = usize::try_from(u64_at(32)).expect("phoff");
        let phnum = usize::from(u16_at(56));
        let mut loads = CapVec::new();
        let mut dynamic_ph = None;
        let mut tls_ph = None;
        let mut eh_ph = None;
        for k in 0..phnum {
            let p = phoff + 56 * k;
            let kind = u32_at(p);
            let flags = u32_at(p + 4);
            let off = u64_at(p + 8);
            let va = u64_at(p + 16);
            let filesz = u64_at(p + 32);
            let memsz = u64_at(p + 40);
            match kind {
                1 => loads.push((flags, off, va, filesz, memsz)),
                2 => dynamic_ph = Some((off, filesz)),
                7 => tls_ph = Some((off, va, filesz, memsz)),
                0x6474_E550 => eh_ph = Some((off, va, filesz)),
                _ => {}
            }
        }
        // Program text (r-x), const (rw-), native text (r-x), native data (rw-), meta (r--) = 5 loads.
        assert_eq!(loads.len(), 5, "expected 5 PT_LOAD segments (no program data segment)");
        assert_eq!(loads[0].0, 5); // program text r-x
        assert_eq!(loads[1].0, 6); // program const rw-
        assert_eq!(loads[2].0, 5); // native text r-x
        assert_eq!(loads[3].0, 6); // native data rw-
        assert_eq!(loads[4].0, 4); // meta r--
        let shift = loads[2].2 - 0x1_0000;
        assert_eq!(shift % elf::PAGE, 0);
        assert_eq!(loads[3].2, 0x2_0000 + shift, "native data PT_LOAD starts at shifted Got");
        assert!(loads[3].4 > loads[3].3, "native data memsz covers ThreadZero + Zero past filesz");

        let vaddr_to_off = |va: u64| -> usize {
            let l = loads.iter().find(|l| va >= l.2 && va < l.2 + l.3).unwrap_or_else(|| panic!("vaddr {va:#x} not in any PT_LOAD"));
            usize::try_from(l.1 + (va - l.2)).expect("file offset")
        };

        // Check PT_TLS `.tdata` contents.
        let (tls_off, tls_va, _, _) = tls_ph.expect("PT_TLS present");
        assert_eq!(tls_va, 0x3_0080 + shift);
        assert_eq!(u64_at(usize::try_from(tls_off).expect("file offset")), 0x1122_3344_5566_7788, "PT_TLS preserves .tdata bytes");

        // Check `.dynamic` tags.
        let (dyn_off, dyn_len) = dynamic_ph.expect("PT_DYNAMIC present");
        let mut dyn_tags = CapVec::new();
        let mut off = usize::try_from(dyn_off).expect("file offset");
        while off < usize::try_from(dyn_off + dyn_len).expect("file offset") {
            let (t, v) = (u64_at(off), u64_at(off + 8));
            if t == 0 {
                break;
            }
            dyn_tags.push((t, v));
            off += 16;
        }
        let find_tag = |tag: u64| dyn_tags.iter().find(|&&(t, _)| t == tag).map(|&(_, v)| v);
        let strtab = vaddr_to_off(find_tag(5).unwrap());
        let symtab = vaddr_to_off(find_tag(6).unwrap());
        let rela_off = vaddr_to_off(find_tag(7).unwrap());
        let relasz = usize::try_from(find_tag(8).unwrap()).expect("relasz");
        assert_eq!(find_tag(25), Some(0x3_0070 + shift), "DT_INIT_ARRAY points to shifted Inits");
        assert_eq!(find_tag(27), Some(8), "DT_INIT_ARRAYSZ == 8");
        assert_eq!(facts.init_array, Some((0x3_0070 + shift, 8)));
        assert_eq!(find_tag(0x6FFF_FFF9), Some(5), "DT_RELACOUNT == 5");
        assert_eq!(find_tag(30), Some(0x8 | 0x10), "DT_FLAGS sets DF_BIND_NOW | DF_STATIC_TLS");

        let mut needed_names = CapVec::new();
        for &(t, v) in dyn_tags.iter() {
            if t == 1 {
                needed_names.push(cstr(strtab + usize::try_from(v).expect("file offset")));
            }
        }
        assert_eq!(&needed_names[..], &[&b"libc.so.6"[..], &b"libm.so.6"[..], &b"libgcc_s.so.1"[..]]);

        // Check `.dynsym` entries (index 0 is null, then kept program imports, then native imports).
        let hash_off = vaddr_to_off(find_tag(4).unwrap());
        let nsyms = usize::try_from(u32_at(hash_off + 4)).expect("nsyms");
        assert_eq!(nsyms, 5, "null + 2 kept program imports + 2 native imports");
        let mut sym_names = CapVec::new();
        for s in 1..nsyms {
            let base = symtab + 24 * s;
            let name = cstr(strtab + usize::try_from(u32_at(base)).expect("name"));
            let bind = out1[base + 4] >> 4;
            sym_names.push((name, bind));
        }
        assert!(sym_names.iter().all(|&(n, _)| n != b"c_entry"), "c_entry defined by native image must be dropped from .dynsym");
        assert!(sym_names.iter().any(|&(n, b)| n == b"__libc_start_main" && b == 1));
        assert!(sym_names.iter().any(|&(n, b)| n == b"exit" && b == 1));
        assert!(sym_names.iter().any(|&(n, b)| n == b"puts" && b == 1));
        assert!(sym_names.iter().any(|&(n, b)| n == b"weak_hook" && b == 2), "weak_hook keeps STB_WEAK");

        // Check every RELA entry and confirm every native relocated cell is zero in the file.
        let mut relas = CapVec::new();
        for r in 0..relasz / 24 {
            let base = rela_off + 24 * r;
            let r_off = u64_at(base);
            let info = u64_at(base + 8);
            let addend = u64_at(base + 16);
            relas.push((r_off, info >> 32, info & 0xFFFF_FFFF, addend));
        }
        assert_eq!(relas.len(), 11);
        // First 5 are R_AARCH64_RELATIVE (1027).
        for r in &relas[..5] {
            assert_eq!((r.1, r.2), (0, 1027), "first DT_RELACOUNT entries must be R_AARCH64_RELATIVE");
        }
        // Direct program import for `c_entry` rebases to `0x1_0000 + shift`.
        assert!(relas[..5].iter().any(|r| r.0 < loads[2].2 && r.3 == 0x1_0000 + shift), "program c_entry GOT cell rebases to native c_entry");
        // Native rebase cell 0x3_0050 + shift -> 0x1_0000 + shift.
        assert!(relas[..5].iter().any(|r| r.0 == 0x3_0050 + shift && r.3 == 0x1_0000 + shift));
        // Native Word pointer cell 0x3_0060 + shift and Words[0] 0x3_0068 + shift both rebase to the same Rust `rust_cb` address.
        let word_ptr_target = relas[..5].iter().find(|r| r.0 == 0x3_0060 + shift).unwrap().3;
        let words0_target = relas[..5].iter().find(|r| r.0 == 0x3_0068 + shift).unwrap().3;
        assert_eq!(word_ptr_target, words0_target, "FixTo::Word and Words[0] target the same Rust function");
        assert!(word_ptr_target >= elf::TEXT_AT && word_ptr_target < loads[1].2, "rust_cb sits in program text");
        // Native Inits[0] 0x3_0070 + shift -> 0x1_0004 + shift (`c_init`).
        assert!(relas[..5].iter().any(|r| r.0 == 0x3_0070 + shift && r.3 == 0x1_0004 + shift));
        // Native GLOB_DAT for puts (0x2_0000 + shift, sym 3, addend 0), TPREL64 (0x2_0008 + shift, sym 0, addend 0),
        // TLSDESC (0x2_0010 + shift, sym 0, addend 8), ABS64 for weak_hook (0x3_0058 + shift, sym 4, addend 8).
        assert!(relas[5..].iter().any(|r| r.0 == 0x2_0000 + shift && r.1 == 3 && r.2 == 1025 && r.3 == 0));
        assert!(relas[5..].iter().any(|r| r.0 == 0x2_0008 + shift && r.1 == 0 && r.2 == 1030 && r.3 == 0));
        assert!(relas[5..].iter().any(|r| r.0 == 0x2_0010 + shift && r.1 == 0 && r.2 == 1031 && r.3 == 8));
        assert!(relas[5..].iter().any(|r| r.0 == 0x3_0058 + shift && r.1 == 4 && r.2 == 257 && r.3 == 8));
        // Every relocated native cell holds 0 in the file (including both words of TLSDESC pair).
        for &va in &[0x2_0000, 0x2_0008, 0x2_0010, 0x2_0018, 0x3_0050, 0x3_0058, 0x3_0060, 0x3_0068, 0x3_0070] {
            assert_eq!(u64_at(vaddr_to_off(va + shift)), 0, "RELA slot at {va:#x} must be 0 in file");
        }

        // Check `.eh_frame_hdr` includes the native FDE for `c_init` (0x1_0004 + shift) with re-encoded pc_begin.
        let (eh_off, eh_va, eh_len) = eh_ph.expect("PT_GNU_EH_FRAME present");
        assert!(eh_len >= 20, "eh_frame_hdr has header + at least the native FDE entry");
        let eh_off = usize::try_from(eh_off).expect("unwind header offset");
        let fde_count = u32_at(eh_off + 8);
        assert_eq!(fde_count, 1, "one FDE (the native c_init FDE)");
        let delta = |at| i64::from(i32::from_le_bytes(u32_at(at).to_le_bytes()));
        let init_loc = eh_va.checked_add_signed(delta(eh_off + 12)).expect("initial location");
        let fde_va = eh_va.checked_add_signed(delta(eh_off + 16)).expect("FDE address");
        assert_eq!(init_loc, 0x1_0004 + shift, "eh_frame_hdr entry points to shifted c_init");
        let fde_off = vaddr_to_off(fde_va);
        assert_eq!(u32_at(fde_off), 20, "copied native FDE length");
        let pc_begin = (fde_va + 8).checked_add_signed(delta(fde_off + 8)).expect("FDE pc_begin");
        assert_eq!(pc_begin, 0x1_0004 + shift, "re-encoded FDE pc_begin reaches shifted c_init");
        relas.free();
        sym_names.free();
        needed_names.free();
        dyn_tags.free();
        loads.free();
    }
}

/// ELF `PT_TLS` coexistence: native C TLS (`.tdata` + `.tbss`) and Rust `Space::Tls` share the
/// executable's single `PT_TLS`, including when `.tdata` is 8-aligned (upgraded to 16-byte align
/// via read-only `meta` copy) and when C TLS requires 32-byte alignment (shifting `DESC.root`).
#[test]
#[cfg(feature = "native")]
fn elf_native_merge_coexists_with_rust_tls() {
    use crate::input::CExport;

    let alloc = blaze_own::testing::heap().alloc();
    let desc_sym = sym("TLS_DESC");
    let ender_sym = sym("tls_ender");
    let desc_target = Target { space: Space::Static, symbol: desc_sym };
    let tls_a = Target { space: Space::Tls, symbol: sym("RUST_TLS_A") };
    let val = 123u64.to_le_bytes();
    let main_rec = rec(
        &[ADRP_X0, LDR_X0, ADRP_X0, LDR_X0, MOV_W0_42, RET],
        &[(0, desc_target), (8, tls_a)],
        &[],
    );
    let ender_rec = rec(&[RET], &[], &[]);
    let rust_cb_rec = rec(&[MOV_W0_42, RET], &[], &[]);
    let fs = [
        RecordFunction { symbol: sym("main"), record: read_v2(main_rec.as_slice()), tier: Tier::Fast },
        RecordFunction { symbol: ender_sym, record: read_v2(ender_rec.as_slice()), tier: Tier::Fast },
        RecordFunction { symbol: sym("rust_cb"), record: read_v2(rust_cb_rec.as_slice()), tier: Tier::Fast },
    ];
    let data = [Data { target: tls_a, bytes: &val, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly }];
    let c_exports = [CExport { name: b"rust_cb", symbol: sym("rust_cb") }];
    let tls_rt = Some(TlsRuntime { descriptor: desc_sym, ender: ender_sym });

    let inspect_root = |file: &[u8]| -> (u64, u64, u64, u64, u64) {
        let u16_at = |at: usize| u16::from_le_bytes(file[at..at + 2].try_into().unwrap());
        let u32_at = |at: usize| u32::from_le_bytes(file[at..at + 4].try_into().unwrap());
        let u64_at = |at: usize| u64::from_le_bytes(file[at..at + 8].try_into().unwrap());
        let phoff = usize::try_from(u64_at(32)).expect("phoff");
        let phnum = usize::from(u16_at(56));
        let mut prog_data_off = None;
        let mut tls_ph = None;
        let mut load_idx = 0usize;
        for k in 0..phnum {
            let p = phoff + 56 * k;
            match u32_at(p) {
                1 => {
                    if load_idx == 2 {
                        prog_data_off = Some(usize::try_from(u64_at(p + 8)).expect("file offset"));
                    }
                    load_idx += 1;
                }
                7 => tls_ph = Some((u64_at(p + 8), u64_at(p + 16), u64_at(p + 32), u64_at(p + 40), u64_at(p + 48))),
                _ => {}
            }
        }
        let (tls_off, tls_va, filesz, memsz, align) = tls_ph.expect("single PT_TLS");
        assert_eq!(tls_off % align, 0, "PT_TLS p_offset must be p_align-aligned");
        assert_eq!(tls_va % align, 0, "PT_TLS p_vaddr must be p_align-aligned");
        if filesz == 8 {
            assert_eq!(u64_at(usize::try_from(tls_off).expect("file offset")), 0x1122_3344_5566_7788, ".tdata bytes preserved");
        }
        // `DESC` is the only writable datum in program data; `DESC.root` is at offset +8.
        let desc_root = u64_at(prog_data_off.expect("program data load") + 8);
        (filesz, memsz, align, tls_va, desc_root)
    };

    // Case 1: 8B .tdata + 8B .tbss with 8-byte aligned tdata at 0x3_0088 (not 16-aligned -> copied into meta).
    let img_unaligned = LinearGuard::new(with alloc = alloc { linux_native_image(true, 0x3_0088, 3) }, move |v| v.drop_with(alloc));
    let prog1 = RecordsProgramIn {
        name: "tls-coexist-16",
        functions: &fs,
        data: &data,
        entry: Entry::CMain { main: sym("main") },
        panic: Panic::Unwind,
        personality: None,
        tls: tls_rt,
        profile: None,
        natives: Some(&img_unaligned),
        exports: &c_exports,
        inits: &[],
        bootstrap_init: None,
        symbol_names: &[],
        producer: None,
    };
    let mut elf1 = guard_bytes(CapVec::new());
    with alloc = alloc { export_records(&prog1, Platform::LinuxArm64, &mut elf1) }.unwrap();
    let facts1 = check::elf(&elf1).unwrap();
    assert_eq!(facts1.tls, Some((8, 32, 16)), "PT_TLS: 8B .tdata, 16B C TLS + 16B Rust own+hosted slots = 32B, align 16");
    let (_, _, _, _, root1) = inspect_root(&elf1);
    assert_eq!(root1, (16 + 16) | blaze_code::tls::ROOT_OWN, "DESC.root = (p_align 16 + c_memsz 16) | ROOT_OWN");
    assert_eq!(blaze_code::tls::aarch64_hosted_root_offset_from_pt_tls(32, 16), Some(16 + 16 + 8));

    // A read-only copy cannot receive the original template's loader fixups.
    for to in [NativeFixTo::rebase(0x1_0000), NativeFixTo::Import { index: 0, addend: 0 }] {
        with alloc = alloc {
            let mut img = LinearGuard::new(linux_native_image(true, 0x3_0088, 3), move |v| v.drop_with(alloc));
            img.fixups.push(blaze_native::image::Fixup { at: 0x3_0088, to });
            let prog = RecordsProgramIn { natives: Some(&img), ..prog1 };
            assert!(matches!(export_records(&prog, Platform::LinuxArm64, &mut elf1),
                Err(ExportError::Native(crate::native_merge::MergeError::Shape {
                    what: "relocation in copied native .tdata", ..
                }))));
        }
    }

    // Case 2: 8B .tdata + 8B .tbss with 32-byte alignment (log2 = 5 -> p_align = 32, DESC.root = 32 + 16 = 48).
    let img_align32 = LinearGuard::new(with alloc = alloc { linux_native_image(true, 0x3_0080, 5) }, move |v| v.drop_with(alloc));
    let prog2 = RecordsProgramIn { natives: Some(&img_align32), ..prog1 };
    let mut elf2 = guard_bytes(CapVec::new());
    with alloc = alloc { export_records(&prog2, Platform::LinuxArm64, &mut elf2) }.unwrap();
    let facts2 = check::elf(&elf2).unwrap();
    assert_eq!(facts2.tls, Some((8, 32, 32)), "PT_TLS honors C's 32-byte alignment");
    let (_, _, _, _, root2) = inspect_root(&elf2);
    assert_eq!(root2, (32 + 16) | blaze_code::tls::ROOT_OWN, "DESC.root = (p_align 32 + c_memsz 16) | ROOT_OWN");
    assert_eq!(blaze_code::tls::aarch64_hosted_root_offset_from_pt_tls(32, 32), Some(32 + 16 + 8));

    // Control: native image with NO C TLS + Rust Space::Tls stays (0, 16, 16) with DESC.root = 16 | ROOT_OWN.
    let img_no_tls = LinearGuard::new(with alloc = alloc { linux_native_image(false, 0x3_0078, 0) }, move |v| v.drop_with(alloc));
    let prog3 = RecordsProgramIn { natives: Some(&img_no_tls), ..prog1 };
    let mut elf3 = guard_bytes(CapVec::new());
    with alloc = alloc { export_records(&prog3, Platform::LinuxArm64, &mut elf3) }.unwrap();
    let facts3 = check::elf(&elf3).unwrap();
    assert_eq!(facts3.tls, Some((0, 16, 16)));
    let (_, _, _, _, root3) = inspect_root(&elf3);
    assert_eq!(root3, 16 | blaze_code::tls::ROOT_OWN);
    assert_eq!(blaze_code::tls::aarch64_hosted_root_offset_from_pt_tls(16, 16), Some(16 + 8));
}

/// ELF native merge refusals name the exact cause: platform mismatch, missing Rust word, and
/// Mach-O `__thread_vars` in a Linux image.
#[test]
#[cfg(feature = "native")]
fn elf_native_merge_refusals_are_named() {
    use crate::native_merge::MergeError;

    let alloc = blaze_own::testing::heap().alloc();
    let (main_rec, second_rec) = tiny();
    let fs = functions(main_rec.as_slice(), second_rec.as_slice());
    let mut out = guard_bytes(CapVec::new());

    // 1. Missing Rust word export (`rust_cb` not in `exports`).
    let img = LinearGuard::new(with alloc = alloc { linux_native_image(false, 0x3_0078, 0) }, move |v| v.drop_with(alloc));
    let prog = RecordsProgramIn { natives: Some(&img), ..program(&fs, &[], None) };
    assert_eq!(
        with alloc = alloc { export_records(&prog, Platform::LinuxArm64, &mut out) },
        Err(ExportError::Native(MergeError::RustWordMissing { word: 0 }))
    );

    // 2. Wrong platform: Linux image passed to macOS export -> Platform.
    assert_eq!(
        with alloc = alloc { export_records(&prog, Platform::MacosArm64, &mut out) },
        Err(ExportError::Native(MergeError::Platform))
    );

    // 3. Mach-O ThreadVars non-empty in Linux image -> Shape.
    let mut bad_tlv = LinearGuard::new(with alloc = alloc { linux_native_image(false, 0x3_0078, 0) }, move |v| v.drop_with(alloc));
    for r in bad_tlv.regions.iter_mut() {
        if r.region == blaze_native::image::Region::ThreadVars {
            r.len = 24;
        }
    }
    let c_exports = [crate::input::CExport { name: b"rust_cb", symbol: sym("second") }];
    let prog_bad = RecordsProgramIn { natives: Some(&bad_tlv), exports: &c_exports, ..program(&fs, &[], None) };
    assert!(matches!(
        with alloc = alloc { export_records(&prog_bad, Platform::LinuxArm64, &mut out) },
        Err(ExportError::Native(MergeError::Shape { .. }))
    ));
}

/// Passing `symbol_names` emits local Mach-O `N_SECT` (`0x0e`) symbols in section 1
/// (`__TEXT,__text`) before undefined imports, shifts `LC_DYSYMTAB` (`iundefsym`, indirect
/// symtab rows), sanitizes embedded NUL bytes, stays deterministic across input orders, and
/// remains 100% byte-identical to an unnamed export when empty/NUL-only.
#[test]
fn macho_emits_local_n_sect_function_symbols() {
    let (main, second) = tiny();
    let fs = functions(main.as_slice(), second.as_slice());
    let main_sym = sym("main");
    let second_sym = sym("second");

    // Helper: parse LC_SYMTAB and LC_DYSYMTAB from a Mach-O image.
    let parse_symtab = |file: &[u8]| {
        let u16_at = |at: usize| u16::from_le_bytes(file[at..at + 2].try_into().unwrap());
        let u32_at = |at: usize| u32::from_le_bytes(file[at..at + 4].try_into().unwrap());
        let u64_at = |at: usize| u64::from_le_bytes(file[at..at + 8].try_into().unwrap());
        let ncmds = u32_at(16);
        let mut at = 32usize;
        let mut symtab = None;
        let mut dysymtab = None;
        for _ in 0..ncmds {
            let cmd = u32_at(at);
            let cmdsize = usize::try_from(u32_at(at + 4)).unwrap();
            match cmd {
                0x2 => {
                    symtab = Some((
                        usize::try_from(u32_at(at + 8)).unwrap(),  // symoff
                        usize::try_from(u32_at(at + 12)).unwrap(), // nsyms
                        usize::try_from(u32_at(at + 16)).unwrap(), // stroff
                        usize::try_from(u32_at(at + 20)).unwrap(), // strsize
                    ));
                }
                0xB => {
                    let mut fields = [0u32; 18];
                    for (i, slot) in fields.iter_mut().enumerate() {
                        *slot = u32_at(at + 8 + 4 * i);
                    }
                    dysymtab = Some(fields);
                }
                _ => {}
            }
            at += cmdsize;
        }
        let (symoff, nsyms, stroff, strsize) = symtab.expect("LC_SYMTAB present");
        let dysym = dysymtab.expect("LC_DYSYMTAB present");
        let nlist = |idx: usize| -> (u32, u8, u8, u16, u64) {
            let row = symoff + idx * 16;
            (u32_at(row), file[row + 4], file[row + 5], u16_at(row + 6), u64_at(row + 8))
        };
        let indirect_off = usize::try_from(dysym[12]).unwrap();
        let indirect_n = usize::try_from(dysym[13]).unwrap();
        assert!(indirect_n <= file.len().checked_sub(indirect_off).unwrap() / 4);
        assert!(nsyms <= file.len().checked_sub(symoff).unwrap() / 16);
        let alloc = blaze_own::testing::heap().alloc();
        let (indirect, entries) = with alloc = alloc {
            let mut indirect = LinearGuard::new(CapVec::with_capacity(indirect_n), move |v| v.drop_with(alloc));
            for k in 0..indirect_n {
                indirect.push(u32_at(indirect_off + 4 * k));
            }
            let mut entries = LinearGuard::new(CapVec::with_capacity(nsyms), move |v| v.drop_with(alloc));
            for i in 0..nsyms {
                entries.push(nlist(i));
            }
            (indirect, entries)
        };
        (symoff, nsyms, stroff, strsize, dysym, entries, indirect)
    };

    // 1. Named `main` -> single local N_SECT symbol before undefined `exit`.
    let names = [(main_sym, "my_hot_kernel")];
    let prog = RecordsProgramIn { symbol_names: &names, ..program(&fs, &[], None) };
    let file = exported(&prog, Platform::MacosArm64);
    let facts = check::macho(&file).unwrap();
    assert_eq!((facts.binds, facts.rebases), (1, 0));

    let members = [
        Member { symbol: sym("main"), record: read_v2(main.as_slice()), tier: Some(Tier::Fast) },
        Member { symbol: sym("second"), record: read_v2(second.as_slice()), tier: Some(Tier::Fast) },
    ];
    let laid = lay_out(&members, &[], main_sym, None, macho::plan(), 0, blaze_own::testing::heap().alloc()).unwrap();
    let main_placed = laid.placed.iter().find(|p| p.symbol == main_sym).unwrap();
    let second_placed = laid.placed.iter().find(|p| p.symbol == second_sym).unwrap();
    let fn_off = main_placed.at - laid.text_at;
    let expected_addr = macho::BASE + laid.text_at + fn_off;
    assert_eq!(expected_addr, macho::BASE + facts.entry);

    let (_symoff, nsyms, stroff, strsize, dysym, entries, indirect) = parse_symtab(&file);
    assert_eq!(nsyms, 2, "1 local N_SECT symbol + 1 undefined import");
    // LC_DYSYMTAB: ilocalsym=0, nlocalsym=1, iextdefsym=1, nextdefsym=0, iundefsym=1, nundefsym=1, nindirectsyms=1.
    assert_eq!(dysym[0], 0, "ilocalsym");
    assert_eq!(dysym[1], 1, "nlocalsym");
    assert_eq!(dysym[2], 1, "iextdefsym");
    assert_eq!(dysym[3], 0, "nextdefsym");
    assert_eq!(dysym[4], 1, "iundefsym");
    assert_eq!(dysym[5], 1, "nundefsym");
    assert_eq!(dysym[13], 1, "nindirectsyms");
    assert_eq!(&indirect[..], &[1u32], "indirect symtab row 0 points to undefined import at index 1");

    // Local symbol row 0: N_SECT (0x0e) in section 1 (__TEXT,__text), n_desc=0, n_value=BASE+text_at+fn_off.
    let (s0_strx, s0_type, s0_sect, s0_desc, s0_val) = entries[0];
    assert_eq!(s0_strx, 2);
    assert_eq!(s0_type, 0x0e, "N_SECT local symbol");
    assert_eq!(s0_sect, 1, "__TEXT,__text is section 1");
    assert_eq!(s0_desc, 0);
    assert_eq!(s0_val, expected_addr);

    // Undefined import row 1: N_UNDF | N_EXT (0x01) at libSystem ordinal (1 << 8).
    let (s1_strx, s1_type, s1_sect, s1_desc, s1_val) = entries[1];
    assert_eq!(s1_type, 0x01);
    assert_eq!(s1_sect, 0);
    assert_eq!(s1_desc, 1 << 8);
    assert_eq!(s1_val, 0);

    // String table starts with ` \0`, followed by `_my_hot_kernel\0` and `_exit\0`.
    let strtab = &file[stroff..stroff + strsize];
    assert_eq!(&strtab[0..2], b" \0");
    let local_start = usize::try_from(s0_strx).unwrap();
    assert_eq!(&strtab[local_start..local_start + b"_my_hot_kernel\0".len()], b"_my_hot_kernel\0");
    let import_start = usize::try_from(s1_strx).unwrap();
    assert_eq!(&strtab[import_start..import_start + b"_exit\0".len()], b"_exit\0");

    // 2. Determinism across input orders + NUL byte sanitization.
    let two_a = [(second_sym, "sec\0ond"), (main_sym, "my_hot_kernel")];
    let two_b = [(main_sym, "my_hot_kernel"), (second_sym, "sec\0ond")];
    let out_a = exported(&RecordsProgramIn { symbol_names: &two_a, ..program(&fs, &[], None) }, Platform::MacosArm64);
    let out_b = exported(&RecordsProgramIn { symbol_names: &two_b, ..program(&fs, &[], None) }, Platform::MacosArm64);
    assert_eq!(&out_a[..], &out_b[..], "Mach-O with local symbols must be byte-deterministic across input order");
    check::macho(&out_a).unwrap();
    let (_, nsyms2, stroff2, strsize2, dysym2, entries2, indirect2) = parse_symtab(&out_a);
    assert_eq!(nsyms2, 3);
    assert_eq!((dysym2[1], dysym2[4], dysym2[5]), (2, 2, 1));
    assert_eq!(&indirect2[..], &[2u32]);
    assert_eq!(entries2[1].4, macho::BASE + second_placed.at);
    let strtab2 = &out_a[stroff2..stroff2 + strsize2];
    let sec_start = usize::try_from(entries2[1].0).unwrap();
    assert_eq!(&strtab2[sec_start..sec_start + b"_second\0".len()], b"_second\0");

    // 3. Empty / NUL-only names produce bytes 100% identical to `symbol_names: &[]`.
    let baseline = exported(&program(&fs, &[], None), Platform::MacosArm64);
    let blank_names = [(main_sym, ""), (second_sym, "\0\0")];
    let blank = exported(&RecordsProgramIn { symbol_names: &blank_names, ..program(&fs, &[], None) }, Platform::MacosArm64);
    assert_eq!(&baseline[..], &blank[..], "empty/NUL-only symbol_names must be byte-identical to empty");
    with alloc = blaze_own::testing::heap().alloc() {
        laid.free();
    }
}

/// End-to-end `Space::WeakOutside` export test (Rule 23):
/// 1. ELF emits `(STB_WEAK << 4) | STT_NOTYPE` (`0x20`) for weak-only imports and `GLOBAL_FUNC`
///    (`0x12`) for strong imports.
/// 2. Mach-O sets `weak_import = 1` in `DYLD_CHAINED_IMPORT` (bit 8) and `N_WEAK_REF` (`0x0040`)
///    in `nlist_64::n_desc` for weak-only imports, and clears both for strong imports.
/// 3. Strong overrides weak in unified `lay_out`, across BOTH function orderings
///    and across Code + Data references!
#[test]
fn extern_weak_elf_macho_and_strong_overrides_weak() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let make_load_rec = |strong: &[&str], weak: &[&str]| -> RecordBytes<'static> {
            let mut r = Emitted::new_in(alloc);
            let mut at = 0u32;
            for &name in strong {
                for inst in [ADRP_X0, LDR_X0] {
                    r.code.extend_from_slice(&inst.to_le_bytes());
                }
                let idx = r.outside(name);
                r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: idx, addend: 0 });
                r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: idx, addend: 0 });
                at += 8;
            }
            for &name in weak {
                for inst in [ADRP_X0, LDR_X0] {
                    r.code.extend_from_slice(&inst.to_le_bytes());
                }
                let idx = r.weak_outside(name);
                r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: idx, addend: 0 });
                r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: idx, addend: 0 });
                at += 8;
            }
            r.code.extend_from_slice(&RET.to_le_bytes());
            declare(&mut r, &TestDeclares).unwrap();
            let Ok(sealed) = seal(r) else { panic!("record must seal") };
            encoded(&sealed, alloc)
        };

        // Case 1: fn A references `weak_only` (weak) + `shared` (weak);
        //         fn B references `strong_only` (strong) + `shared` (strong).
        let fn_a = make_load_rec(&[], &["weak_only", "shared"]);
        let fn_b = make_load_rec(&["strong_only", "shared"], &[]);
        let (rv_a, rv_b) = (read_v2(fn_a.as_slice()), read_v2(fn_b.as_slice()));

        // Verify strong-overrides-weak in BOTH function orders for unified `lay_out`.
        for pair in [
            [
                Member { symbol: sym("main"), record: rv_a, tier: Some(Tier::Fast) },
                Member { symbol: sym("helper"), record: rv_b, tier: Some(Tier::Fast) },
            ],
            [
                Member { symbol: sym("helper"), record: rv_b, tier: Some(Tier::Fast) },
                Member { symbol: sym("main"), record: rv_a, tier: Some(Tier::Fast) },
            ],
        ] {
            let Ok(laid) = lay_out(&pair, &[], sym("main"), None, elf::plan(), 0, alloc) else {
                panic!("lay_out must succeed");
            };
            assert_eq!(laid.imports.len(), 3);
            let is_weak = |name: &str| {
                let Some(imp) = laid.imports.iter().find(|imp| imp.name == name) else {
                    panic!("missing import {name}");
                };
                imp.weak
            };
            assert!(is_weak("weak_only"), "weak-only symbol must stay weak");
            assert!(!is_weak("strong_only"), "strong-only symbol must stay strong");
            assert!(!is_weak("shared"), "strong reference must override weak reference");
            laid.free();
        }

        // Verify strong-overrides-weak across Code (weak) + Data (strong), and Data (weak) alone.
        let zero_word = [0u8; 8];
        let data_sym_strong = sym("data_override");
        let data_sym_weak = sym("data_weak_only");
        let fn_c = make_load_rec(&[], &["data_override"]);
        let rv_c = read_v2(fn_c.as_slice());
        let words_strong = [DataWord { at: 0, target: Some(Target { space: Space::Outside, symbol: data_sym_strong }), addend: 0 }];
        let outside_strong = [(data_sym_strong, "data_override")];
        let words_weak = [DataWord { at: 0, target: Some(Target { space: Space::WeakOutside, symbol: data_sym_weak }), addend: 0 }];
        let outside_weak = [(data_sym_weak, "data_weak_only")];
        let datums = [
            Data { target: Target { space: Space::Static, symbol: sym("S_STRONG") }, bytes: &zero_word, align: 8, words: &words_strong, outside: &outside_strong, place: DataPlace::ReadOnly },
            Data { target: Target { space: Space::Static, symbol: sym("S_WEAK") }, bytes: &zero_word, align: 8, words: &words_weak, outside: &outside_weak, place: DataPlace::ReadOnly },
        ];
        let members_c = [Member { symbol: sym("main"), record: rv_c, tier: Some(Tier::Fast) }];
        let Ok(laid_data) = lay_out(&members_c, &datums, sym("main"), None, elf::plan(), 0, alloc) else {
            panic!("lay_out with data must succeed");
        };
        let find_weak = |name: &str| laid_data.imports.iter().find(|i| i.name == name).map(|i| i.weak);
        assert_eq!(find_weak("data_override"), Some(false), "strong data ref overrides weak code ref");
        assert_eq!(find_weak("data_weak_only"), Some(true), "weak-only data ref stays weak");

        // Export ELF and inspect `.dynsym` `st_info` for each symbol!
        let fs = [
            RecordFunction { symbol: sym("main"), record: rv_a, tier: Tier::Fast },
            RecordFunction { symbol: sym("helper"), record: rv_b, tier: Tier::Fast },
        ];
        let prog = program(&fs, &[], None);
        let elf_bytes = exported(&prog, Platform::LinuxArm64);
        assert!(check::elf(&elf_bytes).is_ok(), "exported ELF with weak imports must validate");
        let u16_at = |b: &[u8], o: usize| u16::from_le_bytes([b[o], b[o + 1]]);
        let u32_at = |b: &[u8], o: usize| u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]]);
        let u64_at = |b: &[u8], o: usize| {
            let mut buf = [0u8; 8];
            buf.copy_from_slice(&b[o..o + 8]);
            u64::from_le_bytes(buf)
        };
        let e_phoff = usize::try_from(u64_at(&elf_bytes, 32)).unwrap_or(0);
        let e_phnum = usize::from(u16_at(&elf_bytes, 56));
        let mut dyn_off = 0usize;
        let mut dyn_sz = 0usize;
        let mut meta_vaddr = 0u64;
        let mut meta_off = 0u64;
        for i in 0..e_phnum {
            let p = e_phoff + i * 56;
            let p_type = u32_at(&elf_bytes, p);
            let p_off = u64_at(&elf_bytes, p + 8);
            let p_vaddr = u64_at(&elf_bytes, p + 16);
            let p_filesz = u64_at(&elf_bytes, p + 32);
            if p_type == 2 {
                // PT_DYNAMIC
                dyn_off = usize::try_from(p_off).unwrap_or(0);
                dyn_sz = usize::try_from(p_filesz).unwrap_or(0);
            } else if p_type == 1 {
                // Last PT_LOAD holds meta (dynsym/dynstr)
                meta_off = p_off;
                meta_vaddr = p_vaddr;
            }
        }
        let mut symtab_va = 0u64;
        let mut strtab_va = 0u64;
        let mut hash_va = 0u64;
        let mut cur = dyn_off;
        while cur + 16 <= dyn_off + dyn_sz {
            let tag = u64_at(&elf_bytes, cur);
            let val = u64_at(&elf_bytes, cur + 8);
            match tag {
                4 => hash_va = val,   // DT_HASH
                5 => strtab_va = val, // DT_STRTAB
                6 => symtab_va = val, // DT_SYMTAB
                0 => break,
                _ => {}
            }
            cur += 16;
        }
        let va_to_off = |va: u64| usize::try_from(va - meta_vaddr + meta_off).unwrap_or(0);
        let symtab_off = va_to_off(symtab_va);
        let strtab_off = va_to_off(strtab_va);
        let nchain = usize::try_from(u32_at(&elf_bytes, va_to_off(hash_va) + 4)).unwrap_or(0);
        let mut elf_info_weak_only = None;
        let mut elf_info_strong_only = None;
        let mut elf_info_shared = None;
        for i in 1..nchain {
            let s = symtab_off + i * 24;
            let st_name = usize::try_from(u32_at(&elf_bytes, s)).unwrap_or(0);
            let st_info = elf_bytes[s + 4];
            let start = strtab_off + st_name;
            let mut end = start;
            while end < elf_bytes.len() && elf_bytes[end] != 0 {
                end += 1;
            }
            let name = core::str::from_utf8(&elf_bytes[start..end]).unwrap_or("");
            match name {
                "weak_only" => elf_info_weak_only = Some(st_info),
                "strong_only" => elf_info_strong_only = Some(st_info),
                "shared" => elf_info_shared = Some(st_info),
                _ => {}
            }
        }
        assert_eq!(elf_info_weak_only, Some(0x20), "weak_only must be (STB_WEAK << 4) | STT_NOTYPE");
        assert_eq!(elf_info_strong_only, Some(0x12), "strong_only must be GLOBAL_FUNC");
        assert_eq!(elf_info_shared, Some(0x12), "shared (strong+weak) must be GLOBAL_FUNC");

        // Export Mach-O and inspect BOTH `DYLD_CHAINED_IMPORT` `weak_import` bit AND `nlist_64::n_desc`!
        let macho_bytes = exported(&prog, Platform::MacosArm64);
        assert!(check::macho(&macho_bytes).is_ok(), "exported Mach-O with weak imports must validate");
        let ncmds = usize::try_from(u32_at(&macho_bytes, 16)).unwrap_or(0);
        let mut off = 32usize;
        let mut fixups_off = 0usize;
        let mut symoff = 0usize;
        let mut nsyms = 0usize;
        let mut stroff = 0usize;
        for _ in 0..ncmds {
            let cmd = u32_at(&macho_bytes, off);
            let sz = usize::try_from(u32_at(&macho_bytes, off + 4)).unwrap_or(0);
            if cmd == macho::LC_DYLD_CHAINED_FIXUPS {
                fixups_off = usize::try_from(u32_at(&macho_bytes, off + 8)).unwrap_or(0);
            } else if cmd == macho::LC_SYMTAB {
                symoff = usize::try_from(u32_at(&macho_bytes, off + 8)).unwrap_or(0);
                nsyms = usize::try_from(u32_at(&macho_bytes, off + 12)).unwrap_or(0);
                stroff = usize::try_from(u32_at(&macho_bytes, off + 16)).unwrap_or(0);
            }
            off += sz;
        }
        let imports_off = fixups_off + usize::try_from(u32_at(&macho_bytes, fixups_off + 8)).unwrap_or(0);
        let symbols_off = fixups_off + usize::try_from(u32_at(&macho_bytes, fixups_off + 12)).unwrap_or(0);
        let imports_count = usize::try_from(u32_at(&macho_bytes, fixups_off + 16)).unwrap_or(0);
        assert_eq!(imports_count, 3);
        let mut chain_weak_only = None;
        let mut chain_strong_only = None;
        let mut chain_shared = None;
        for i in 0..imports_count {
            let word = u32_at(&macho_bytes, imports_off + i * 4);
            let weak_bit = ((word >> 8) & 1) != 0;
            let name_off = usize::try_from(word >> 9).unwrap_or(0);
            let start = symbols_off + name_off;
            let mut end = start;
            while end < macho_bytes.len() && macho_bytes[end] != 0 {
                end += 1;
            }
            let name = core::str::from_utf8(&macho_bytes[start..end]).unwrap_or("");
            match name {
                "_weak_only" => chain_weak_only = Some(weak_bit),
                "_strong_only" => chain_strong_only = Some(weak_bit),
                "_shared" => chain_shared = Some(weak_bit),
                _ => {}
            }
        }
        assert_eq!(chain_weak_only, Some(true), "Mach-O chained import weak_only must have weak_import=1");
        assert_eq!(chain_strong_only, Some(false), "Mach-O chained import strong_only must have weak_import=0");
        assert_eq!(chain_shared, Some(false), "Mach-O chained import shared must have weak_import=0");

        // Also verify `nlist_64` `N_WEAK_REF` (`0x0040`) matches!
        let mut nlist_weak_only = None;
        let mut nlist_strong_only = None;
        let mut nlist_shared = None;
        for i in 0..nsyms {
            let row = symoff + i * 16;
            let strx = usize::try_from(u32_at(&macho_bytes, row)).unwrap_or(0);
            let n_desc = u16_at(&macho_bytes, row + 6);
            let start = stroff + strx;
            let mut end = start;
            while end < macho_bytes.len() && macho_bytes[end] != 0 {
                end += 1;
            }
            let name = core::str::from_utf8(&macho_bytes[start..end]).unwrap_or("");
            let has_weak_ref = (n_desc & 0x0040) != 0;
            match name {
                "_weak_only" => nlist_weak_only = Some(has_weak_ref),
                "_strong_only" => nlist_strong_only = Some(has_weak_ref),
                "_shared" => nlist_shared = Some(has_weak_ref),
                _ => {}
            }
        }
        assert_eq!(nlist_weak_only, Some(true));
        assert_eq!(nlist_strong_only, Some(false));
        assert_eq!(nlist_shared, Some(false));
        laid_data.free();
    }
}

#[test]
fn unused_strong_outside_target_does_not_override_weak_import() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // Build a record with a USED `WeakOutside("opt_sym")` load site and an UNUSED strong
        // `Outside("opt_sym")` target retained in the target table by `seal`.
        let make_rec = |use_strong: bool| {
            let mut r = Emitted::new_in(alloc);
            let code = if use_strong {
                &[STP, MOV_FP, ADRP_X0, LDR_X0, ADRP_X16, LDR_X16, LDP, RET][..]
            } else {
                &[STP, MOV_FP, ADRP_X0, LDR_X0, LDP, RET][..]
            };
            for &inst in code {
                r.code.extend_from_slice(&inst.to_le_bytes());
            }
            let weak_idx = r.weak_outside("opt_sym");
            let strong_idx = r.outside("opt_sym");
            r.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::GotPage21, target: weak_idx, addend: 0 });
            r.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::GotPageOff12, target: weak_idx, addend: 0 });
            if use_strong {
                r.relocs.push(Reloc { at: 16, in_relro: false, kind: RelocKind::GotPage21, target: strong_idx, addend: 0 });
                r.relocs.push(Reloc { at: 20, in_relro: false, kind: RelocKind::GotPageOff12, target: strong_idx, addend: 0 });
            }
            declare(&mut r, &TestDeclares).unwrap();
            encoded(&seal(r).unwrap(), alloc)
        };

        let only_weak_used = make_rec(false);
        let laid_weak = lay_out(
            &[Member { symbol: sym("main"), record: read_v2(only_weak_used.as_slice()), tier: Some(Tier::Fast) }],
            &[],
            sym("main"),
            None,
            elf::plan(),
            0,
            alloc,
        )
        .expect("layout with unused strong target should succeed");
        assert_eq!(laid_weak.imports.len(), 1);
        assert_eq!(laid_weak.imports[0].name, "opt_sym");
        assert!(
            laid_weak.imports[0].weak,
            "unused strong target must not override a referenced weak import",
        );

        // Control: once a site actually references the strong target, strong overrides weak.
        let both_used = make_rec(true);
        let laid_strong = lay_out(
            &[Member { symbol: sym("main"), record: read_v2(both_used.as_slice()), tier: Some(Tier::Fast) }],
            &[],
            sym("main"),
            None,
            elf::plan(),
            0,
            alloc,
        )
        .expect("layout with both strong and weak used should succeed");
        assert_eq!(laid_strong.imports.len(), 1);
        assert_eq!(laid_strong.imports[0].name, "opt_sym");
        assert!(!laid_strong.imports[0].weak, "control: referenced strong target must override weak");
        laid_weak.free();
        laid_strong.free();
    }
}

#[test]
fn macho_refuses_out_of_range_chained_import_index() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let (main, second) = tiny();
        let members = [
            Member { symbol: sym("main"), record: read_v2(main.as_slice()), tier: Some(Tier::Fast) },
            Member { symbol: sym("second"), record: read_v2(second.as_slice()), tier: Some(Tier::Fast) },
        ];
        let mut laid = lay_out(&members, &[], sym("main"), None, macho::plan(), 0x1000, alloc).unwrap();
        let eh = crate::eh_out::eh_sections(&laid, &members, None, Platform::MacosArm64).unwrap();
        let mut out = blaze_own::cap::Vec::new();
        // Control: valid laid-out program writes cleanly.
        macho::write(&laid, &eh, "valid", &[0u8; 32], &mut out).expect("valid macho write");

        // Corrupt a Bind fixup to point past `laid.imports.len()`.
        let bind = laid
            .fixups
            .iter_mut()
            .find(|f| matches!(f.to, FixTo::Bind { .. }))
            .expect("tiny program must have a Bind fixup");
        bind.to = FixTo::Bind { import: 99 };
        out.clear();
        let err = macho::write(&laid, &eh, "invalid", &[0u8; 32], &mut out)
            .expect_err("out-of-range Bind import index must fail with typed ExportError");
        assert!(
            matches!(err, ExportError::TooLarge { len: 99, .. }),
            "expected ExportError::TooLarge for index 99, got {err:?}",
        );

        // Also test `macho::chained_fixups` directly with an out-of-range `Chain::Bind`.
        let segs = [macho::ChainSeg { vm: 0x4000, vm_size: 0x4000, fixups: true }];
        let fixups = [(0x4000u64, macho::Chain::Bind { import: 1 })];
        let imports = [macho::ChainImport { lead: b"_", name: b"exit", ordinal: 1, weak: false, addend: 0 }];
        let chain_err = match macho::chained_fixups(
            &fixups,
            |c: &(u64, macho::Chain)| *c,
            &segs,
            macho::ImportRows::Plain,
            &imports,
        ) {
            Err(macho::ChainError::Format(error)) => error,
            Err(error) => panic!("unexpected chained fixup failure: {error:?}"),
            Ok((data, words)) => {
                data.free();
                words.free();
                panic!("chained_fixups must reject out-of-range bind ordinal");
            }
        };
        assert_eq!(chain_err.len, 1);
        assert_eq!(chain_err.at, Some(0x4000));
        out.free();
        eh.free();
        laid.free();
    }
}

/// Real multi-threaded [`crate::ExportRunner`] backed by `std::thread::scope` for verifying
/// byte-for-byte determinism across worker counts and measuring multi-core scaling.
pub(crate) struct ThreadExportRunner {
    workers: usize,
    ignore_min_chunk: bool,
    began: std::time::Instant,
}

impl ThreadExportRunner {
    pub(crate) fn new(workers: usize) -> Self {
        Self { workers: workers.max(1), ignore_min_chunk: false, began: std::time::Instant::now() }
    }

    pub(crate) fn new_forced(workers: usize) -> Self {
        Self { ignore_min_chunk: true, ..Self::new(workers) }
    }
}

impl crate::ExportRunner for ThreadExportRunner {
    fn for_each_chunk_mut<T: Send, F>(&self, out: &mut [T], min_chunk: usize, f: F)
    where
        F: Fn(usize, &mut [T]) + Sync,
    {
        let min_chunk = if self.ignore_min_chunk { 1 } else { min_chunk.max(1) };
        if self.workers <= 1 || out.len() <= min_chunk {
            if !out.is_empty() {
                f(0, out);
            }
            return;
        }
        let max_chunks = (out.len() / min_chunk).max(1);
        let num_chunks = self.workers.min(max_chunks);
        let chunk_len = out.len() / num_chunks + usize::from(out.len() % num_chunks != 0);
        let f_ref = &f;
        std::thread::scope(|s| {
            let mut rest = out;
            let mut start = 0usize;
            while !rest.is_empty() {
                let take = chunk_len.min(rest.len());
                let (head, tail) = rest.split_at_mut(take);
                let chunk_start = start;
                s.spawn(move || f_ref(chunk_start, head));
                start += take;
                rest = tail;
            }
        });
    }

    fn map_splits_mut<T: Send, R: Send, F>(
        &self,
        buf: &mut [T],
        splits: &[usize],
        results: &mut [Option<R>],
        f: F,
    ) where
        F: Fn(usize, &mut [T]) -> R + Sync,
    {
        let num_parts = splits.len().saturating_sub(1);
        if self.workers <= 1 || num_parts <= 1 {
            crate::SequentialExportRunner.map_splits_mut(buf, splits, results, f);
            return;
        }
        let num_workers = self.workers.min(num_parts);
        let parts_per_worker = num_parts / num_workers + usize::from(num_parts % num_workers != 0);
        let f_ref = &f;
        std::thread::scope(|s| {
            let mut rest_buf = buf;
            let mut rest_res = results;
            let mut w_start = 0usize;
            while w_start < num_parts {
                let w_end = (w_start + parts_per_worker).min(num_parts);
                let byte_len = splits[w_end] - splits[w_start];
                let res_len = w_end - w_start;
                let (buf_head, buf_tail) = rest_buf.split_at_mut(byte_len);
                let (res_head, res_tail) = rest_res.split_at_mut(res_len);
                let part_splits = &splits[w_start..=w_end];
                let base_part = w_start;
                s.spawn(move || {
                    let mut cur_buf = buf_head;
                    let mut prev = part_splits[0];
                    for (local_i, &end) in part_splits.iter().skip(1).enumerate() {
                        let (part_slice, tail) = cur_buf.split_at_mut(end - prev);
                        res_head[local_i] = Some(f_ref(base_part + local_i, part_slice));
                        cur_buf = tail;
                        prev = end;
                    }
                });
                rest_buf = buf_tail;
                rest_res = res_tail;
                w_start = w_end;
            }
        });
    }

    fn now_ns(&self) -> u64 {
        u64::try_from(self.began.elapsed().as_nanos()).unwrap_or(u64::MAX)
    }
}

fn collect_vec<T>(items: impl IntoIterator<Item = T>) -> CapVec<T> using alloc: Alloc<'_> {
    let mut out = CapVec::new();
    out.extend_from_iter(items);
    out
}

fn make_synthetic_export_records(
    num_fns: usize,
    nops_per_fn: usize,
) -> (CapVec<(Symbol, CapVec<u8>)>, CapVec<(Symbol, CapString)>) using alloc: Alloc<'_> {
    let mut records = CapVec::with_capacity(num_fns);
    let mut names = CapVec::with_capacity(num_fns);
    let mut name = FixedString::<64>::new();
    let mut syms = CapVec::with_capacity(num_fns);
    for i in 0..num_fns {
        if i == 0 {
            syms.push(sym("main"));
        } else {
            name.clear();
            write!(&mut name, "crate_bench::mod_{}::func_{i}", i % 32).unwrap();
            syms.push(Symbol::of_name(name.as_str()));
        }
    }
    for i in 0..num_fns {
        let mut r = Emitted::new_in(alloc);
        r.code.extend_from_slice(&STP.to_le_bytes());
        r.code.extend_from_slice(&MOV_FP.to_le_bytes());
        // Direct call to next function in ring (relocation + BL relaxation) and outside import on fn 0.
        let callee_sym = syms[(i + 1) % num_fns];
        let call_at = u32::try_from(r.code.len()).unwrap();
        let t_callee = u32::try_from(r.targets.len()).unwrap();
        r.targets.push(Target { space: Space::Func, symbol: callee_sym });
        r.code.extend_from_slice(&ADRP_X16.to_le_bytes());
        r.code.extend_from_slice(&LDR_X16.to_le_bytes());
        r.code.extend_from_slice(&BLR_X16.to_le_bytes());
        r.relocs.push(Reloc { at: call_at, in_relro: false, kind: RelocKind::GotPage21, target: t_callee, addend: 0 });
        r.relocs.push(Reloc { at: call_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t_callee, addend: 0 });
        if i == 0 {
            let exit_at = u32::try_from(r.code.len()).unwrap();
            let t_exit = r.outside("exit");
            r.code.extend_from_slice(&ADRP_X16.to_le_bytes());
            r.code.extend_from_slice(&LDR_X16.to_le_bytes());
            r.code.extend_from_slice(&BLR_X16.to_le_bytes());
            r.relocs.push(Reloc { at: exit_at, in_relro: false, kind: RelocKind::GotPage21, target: t_exit, addend: 0 });
            r.relocs.push(Reloc { at: exit_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t_exit, addend: 0 });
        }
        // Make every 8th pair share identical code to exercise parallel BLAKE3 folding too!
        let unique_imm = if i % 8 == 7 { i - 1 } else { i };
        let movz = 0x5280_0000u32 | ((u32::try_from(unique_imm & 0xFFFF).unwrap()) << 5);
        r.code.extend_from_slice(&movz.to_le_bytes());
        for _ in 0..nops_per_fn {
            r.code.extend_from_slice(&NOP.to_le_bytes());
        }
        r.code.extend_from_slice(&LDP.to_le_bytes());
        r.code.extend_from_slice(&RET.to_le_bytes());
        declare(&mut r, &TestDeclares).unwrap();
        let sealed = seal(r).expect("synthetic record seals");
        records.push((syms[i], encoded(&sealed, alloc).into_vec()));
        name.clear();
        write!(&mut name, "bench::m{}::fn_{i}", i % 32).unwrap();
        names.push((syms[i], CapString::from_str(name.as_str())));
    }
    syms.free();
    (records, names)
}

enum FailingExportRunner {
    Chunk(crate::RunnerError),
    Split(crate::RunnerError),
}

impl crate::ExportRunner for FailingExportRunner {
    fn for_each_chunk_mut<T: Send, F>(&self, _: &mut [T], _: usize, _: F)
    where
        F: Fn(usize, &mut [T]) + Sync,
    {
        panic!("export bypassed the fallible chunk runner");
    }

    fn map_splits_mut<T: Send, R: Send, F>(
        &self, _: &mut [T], _: &[usize], _: &mut [Option<R>], _: F,
    ) where
        F: Fn(usize, &mut [T]) -> R + Sync,
    {
        panic!("export bypassed the fallible split runner");
    }

    fn try_for_each_chunk_mut<T: Send, F>(
        &self, out: &mut [T], _: usize, f: F,
    ) -> Result<(), crate::RunnerError>
    where
        F: Fn(usize, &mut [T]) + Sync,
    {
        match self {
            Self::Chunk(error) => {
                if let Some(first) = out.get_mut(..1) {
                    f(0, first);
                }
                Err(*error)
            }
            Self::Split(_) => {
                if !out.is_empty() {
                    f(0, out);
                }
                Ok(())
            }
        }
    }

    fn try_map_splits_mut<T: Send, R: Send, F>(
        &self, _: &mut [T], _: &[usize], _: &mut [Option<R>], _: F,
    ) -> Result<(), crate::RunnerError>
    where
        F: Fn(usize, &mut [T]) -> R + Sync,
    {
        match self {
            Self::Chunk(_) => panic!("expected chunk work before split work"),
            Self::Split(error) => Err(*error),
        }
    }
}

#[test]
fn export_records_par_rejects_partial_chunk_work() {
    let (main, second) = tiny();
    let funcs = functions(main.as_slice(), second.as_slice());
    let prog = program(&funcs, &[], None);
    let mut out = guard_bytes(CapVec::new());
    let failure = crate::RunnerError {
        scope: "export", task: "chunk", kind: crate::RunnerErrorKind::Panicked,
    };
    for runner in [FailingExportRunner::Chunk(failure), FailingExportRunner::Split(failure)] {
        let result = with alloc = blaze_own::testing::heap().alloc() {
            crate::export_records_par(&prog, Platform::MacosArm64, &mut out, &runner)
        };
        assert!(matches!(result, Err(ExportError::Runner { what, error }) if !what.is_empty() && error == failure));
        assert!(out.is_empty());
    }
}

#[test]
fn export_par_bit_identical_across_worker_counts_macho_and_elf() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // 400 functions × ~12 KiB (~4.8 MiB text) crosses multiple 2 MiB parallel reloc partitions,
        // parallel BLAKE3 fold chunks, parallel Mach-O/ELF __text writes, and >1,200 4 KiB sign pages!
        let (records, owned_names) = make_synthetic_export_records(400, 3000);
        let funcs = collect_vec(records
            .iter()
            .map(|(s, bytes)| RecordFunction {
                symbol: *s,
                record: read_v2(bytes.as_slice()),
                tier: Tier::Fast,
            }));
        let sym_names = collect_vec(owned_names
            .iter()
            .map(|(s, name)| (*s, name.as_str())));
        let prog = RecordsProgramIn {
            name: "par_det_test",
            functions: &funcs,
            data: &[],
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &sym_names,
            producer: None,
        };

        for platform in [Platform::MacosArm64, Platform::LinuxArm64] {
            let mut seq_out = guard_bytes(CapVec::new());
            let (seq_exp, _) = crate::export_records_par(&prog, platform, &mut seq_out, &crate::SequentialExportRunner)
                .expect("sequential export_records_par must succeed");
            match platform {
                Platform::MacosArm64 => {
                    check::macho(&seq_out).expect("sequential Mach-O must validate");
                }
                Platform::LinuxArm64 | Platform::LinuxX86_64 => {
                    check::elf(&seq_out).expect("sequential ELF must validate");
                }
                Platform::WindowsX86_64 | Platform::WindowsArm64 => {
                    crate::pe::verify_pe32plus(&seq_out).expect("sequential PE32+ must validate");
                }
            }
            for workers in [2usize, 4, 8] {
                let runner = ThreadExportRunner::new(workers);
                let mut par_out = guard_bytes(CapVec::new());
                let (par_exp, times) = crate::export_records_par(&prog, platform, &mut par_out, &runner)
                    .expect("parallel export_records_par must succeed");
                assert_eq!(
                    par_exp, seq_exp,
                    "{platform:?} Exported metadata mismatch at {workers} workers"
                );
                assert_eq!(
                    par_out.as_slice(),
                    seq_out.as_slice(),
                    "{platform:?} output bytes differ between 1 and {workers} workers (Rule 25!)"
                );
                assert!(
                    times.fold_ns + times.reloc_ns + times.write_ns + times.sign_ns > 0,
                    "expected non-zero sub-phase timings"
                );
            }
        }
        sym_names.free();
        funcs.free();
        records.drop_with_fn(alloc, |(_, bytes)| bytes.drop_with(alloc));
        owned_names.drop_with_fn(alloc, |(_, name)| name.drop_with(alloc));
    }
}

/// Scaling benchmark measuring `blaze_export::export_records_par` on a realistic 64 MiB / 8,000-function
/// Mach-O ARM64 binary across 1 vs 8 vs 16 threads (Rule 16 & Rule 84: quotes concurrency count
/// and per-core throughput).
#[test]
#[ignore]
fn export_par_scaling_benchmark() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // 8,000 functions × ~8 KiB = ~64 MiB Mach-O binary (~16,400 4 KiB sign pages, 32 reloc splits).
        let num_fns = 8_000usize;
        let (records, owned_names) = make_synthetic_export_records(num_fns, 2040);
        let mut funcs = CapVec::with_capacity(records.len());
        for (s, bytes) in records.iter() {
            funcs.push(RecordFunction {
                symbol: *s,
                record: read_v2(bytes.as_slice()),
                tier: Tier::Fast,
            });
        }
        let mut sym_names = CapVec::with_capacity(owned_names.len());
        for (s, name) in owned_names.iter() {
            sym_names.push((*s, name.as_str()));
        }
        let prog = RecordsProgramIn {
            name: "bench_64m",
            functions: funcs.as_slice(),
            data: &[],
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: sym_names.as_slice(),
            producer: None,
        };

        // Warm up JIT/caches across parallel code paths before measuring warm 1 vs 4 vs 8 vs 16 scaling.
        {
            let mut warm = guard_bytes(CapVec::new());
            let warm_runner = ThreadExportRunner::new(8);
            crate::export_records_par(&prog, Platform::MacosArm64, &mut warm, &warm_runner)
                .expect("warmup export_records_par succeeds");
        }

        let mut baseline_bytes: Option<TestBytes> = None;
        let mut seq_ms = 0.0f64;
        for workers in [1u16, 4, 8, 16] {
            let runner = ThreadExportRunner::new(usize::from(workers));
            let mut out = guard_bytes(CapVec::new());
            let t0 = std::time::Instant::now();
            let (exp, times) = crate::export_records_par(&prog, Platform::MacosArm64, &mut out, &runner)
                .expect("export_records_par succeeds");
            let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
            let mb = f64::from(u32::try_from(exp.len).expect("64 MiB fixture")) / (1024.0 * 1024.0);
            let mb_per_s_total = mb / (elapsed_ms / 1000.0);
            let mb_per_s_per_core = mb_per_s_total / f64::from(workers);
            if workers == 1 {
                seq_ms = elapsed_ms;
                baseline_bytes = Some(out);
            } else {
                assert_eq!(
                    out.as_slice(),
                    baseline_bytes.as_ref().unwrap().as_slice(),
                    "bit-identical mismatch at {workers} workers"
                );
            }
            let ms = |ns| std::time::Duration::from_nanos(ns).as_secs_f64() * 1000.0;
            let speedup = seq_ms / elapsed_ms;
            eprintln!(
                "export_par ({num_fns} fns, {mb:.1} MiB) workers={workers:>2}: wall={elapsed_ms:6.1}ms ({speedup:4.2}x) | {mb_per_s_total:7.1} MB/s ({mb_per_s_per_core:6.1} MB/s/core) | eh_room={:.1}ms order={:.1}ms fold={:.1}ms reloc={:.1}ms fixups={:.1}ms eh={:.1}ms write={:.1}ms uuid={:.1}ms sign={:.1}ms",
                ms(times.eh_room_ns),
                ms(times.order_ns),
                ms(times.fold_ns),
                ms(times.reloc_ns),
                ms(times.fixups_ns),
                ms(times.eh_sections_ns),
                ms(times.write_ns),
                ms(times.uuid_ns),
                ms(times.sign_ns),
            );
        }
        sym_names.free();
        funcs.free();
        records.drop_with_fn(alloc, |(_, bytes)| bytes.drop_with(alloc));
        owned_names.drop_with_fn(alloc, |(_, name)| name.drop_with(alloc));
    }
}

/// Verifies `parallel_blake3_seeded` matches sequential `blaze_ids::Hasher::new` bit-for-bit
/// across every 256 KiB Merkle stripe boundary and worker count (Rule 25).
#[test]
fn par_blake3_seeded_matches_sequential_exact_boundaries() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let seed = [0xA5u8; 32];
        let lengths = [
            0usize,
            1,
            31,
            1024,
            STRIPE - 33,
            STRIPE - 32,
            STRIPE - 31,
            2 * STRIPE - 32,
            2 * STRIPE - 31,
            3 * STRIPE,
            4 * STRIPE - 32,
            5 * STRIPE + 17,
        ];
        let max_len = *lengths.iter().max().unwrap();
        let mut payload = blaze_own::cap::Vec::with_capacity(max_len);
        for i in 0..max_len {
            payload.push((i.wrapping_mul(131) ^ (i >> 7)).to_le_bytes()[0]);
        }
        for &len in &lengths {
            let slice = &payload.as_slice()[..len];
            let mut h = blaze_ids::Hasher::new("blaze-export par blake3 test 1");
            h.update(&seed);
            h.update(slice);
            let expected = h.finish().0;
            for workers in [1usize, 4, 8] {
                let runner = ThreadExportRunner::new_forced(workers);
                let got = crate::par::parallel_blake3_seeded(
                    "blaze-export par blake3 test 1",
                    &seed,
                    slice,
                    &runner,
                ).unwrap();
                assert_eq!(got, expected, "parallel_blake3_seeded mismatch at len={len}, workers={workers}");
            }
        }
        payload.free();
    }
}

/// Verifies 2-pass `parallel_prefix_sum_u64` matches exact sequential prefix sum across block
/// boundaries and worker counts (Rule 25).
#[test]
fn par_prefix_sum_matches_sequential_exact() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        for len in [0usize, 1, 7, 511, 512, 513, 1024, 2500, 4099] {
            let mut values = blaze_own::cap::Vec::with_capacity(len);
            for i in 0..len {
                values.push(((crate::par::usize_to_u64(i) * 37 + 16) % 4096) & !15u64);
            }
            let mut expected = blaze_own::cap::Vec::with_capacity(len);
            let mut acc = 0u64;
            for &v in values.iter() {
                expected.push(acc);
                acc += v;
            }
            for workers in [1usize, 4, 8] {
                let runner = ThreadExportRunner::new_forced(workers);
                let mut got = blaze_own::cap::Vec::from_elem(0u64, len);
                let total = crate::par::parallel_prefix_sum_u64(values.as_slice(), got.as_mut_slice(), &runner).unwrap();
                assert_eq!(total, acc, "prefix sum total mismatch at len={len}, workers={workers}");
                assert_eq!(got.as_slice(), expected.as_slice(), "prefix sum offsets mismatch at len={len}, workers={workers}");
                got.free();
            }
            expected.free();
            values.free();
        }
    }
}

fn make_synthetic_x86_64_records(
    num_fns: usize,
    nops_per_fn: usize,
) -> (CapVec<(Symbol, CapVec<u8>)>, CapVec<(Symbol, CapString)>) using alloc: Alloc<'_> {
    let mut records = CapVec::with_capacity(num_fns);
    let mut names = CapVec::with_capacity(num_fns);
    let mut syms = CapVec::with_capacity(num_fns);
    let mut scratch = FixedString::<64>::new();
    for i in 0..num_fns {
        if i == 0 {
            syms.push(sym("main"));
        } else {
            scratch.clear();
            assert_eq!(write!(&mut scratch, "x64_bench::mod_{}::func_{i}", i % 32), Ok(()));
            syms.push(Symbol::of_name(scratch.as_str()));
        }
    }
    for i in 0..num_fns {
        let mut r = Emitted::new_in(alloc);
        // Every 6th function (for i >= 6, i % 6 == 0) is an exact ICF duplicate of `i - 3`
        // (which has `(i - 3) % 6 == 3`, never a dup), while every `i % 6 == 1` (for i >= 7) has
        // identical code bytes to `i - 4` (`(i - 4) % 6 == 3`) but calls a DIFFERENT callee
        // (proving parallel radix ICF hashes relocations & targets and only folds truly equal records!).
        let is_exact_dup = i >= 6 && i % 6 == 0;
        let is_code_only_twin = i >= 7 && i % 6 == 1;
        let callee_sym = if is_exact_dup {
            syms[((i - 3) + 1) % num_fns]
        } else {
            syms[(i + 1) % num_fns]
        };
        let imm_id = if is_exact_dup {
            i - 3
        } else if is_code_only_twin {
            i - 4
        } else {
            i
        };
        r.code.extend_from_slice(&[
            0x55, // push rbp
            0x48, 0x89, 0xE5, // mov rbp, rsp
            0xE8, 0, 0, 0, 0, // call rel32 (Pc32 at 5)
            0xFF, 0x15, 0, 0, 0, 0, // call [rip+disp32] (GotPc32 at 11 -> GOTPCRELX relax 90 E8)
        ]);
        let t_callee = u32::try_from(r.targets.len()).unwrap();
        r.targets.push(Target { space: Space::Func, symbol: callee_sym });
        r.relocs.push(Reloc { at: 5, in_relro: false, kind: RelocKind::Pc32, target: t_callee, addend: -4 });
        r.relocs.push(Reloc { at: 11, in_relro: false, kind: RelocKind::GotPc32, target: t_callee, addend: -4 });
        if i == 0 {
            let exit_at = u32::try_from(r.code.len()).unwrap();
            r.code.extend_from_slice(&[0xE8, 0, 0, 0, 0]);
            let t_exit = r.outside("exit");
            r.relocs.push(Reloc { at: exit_at + 1, in_relro: false, kind: RelocKind::Pc32, target: t_exit, addend: -4 });
        }
        // mov eax, imm32
        r.code.push(0xB8);
        r.code.extend_from_slice(&(u32::try_from(imm_id).unwrap()).to_le_bytes());
        for _ in 0..nops_per_fn {
            r.code.push(0x90);
        }
        r.code.extend_from_slice(&[0x5D, 0xC3]); // pop rbp; ret
        declare(&mut r, &TestDeclares).unwrap();
        let sealed = blaze_tier::record::seal_x86_64(r).expect("synthetic x86-64 record seals");
        records.push((syms[i], encoded(&sealed, alloc).into_vec()));
        scratch.clear();
        write!(&mut scratch, "x64::m{}::fn_{i}", i % 32).unwrap();
        names.push((syms[i], CapString::from_str(scratch.as_str())));
    }
    syms.free();
    (records, names)
}

fn assert_padded_sink_determinism(program: &RecordsProgramIn<'_>, platform: Platform) {
    let alloc = blaze_own::testing::heap().alloc();
    let mut baseline = None;
    for (workers, shuffled) in [(1, false), (4, false), (8, false), (1, true), (4, true), (8, true)] {
        let mut functions = with alloc = alloc {
            LinearGuard::new(CapVec::from_slice(program.functions), move |v| v.drop_with(alloc))
        };
        if shuffled {
            functions.reverse();
            let shift = functions.len() / 3;
            functions.rotate_left(shift);
        }
        let input = RecordsProgramIn { functions: &functions, ..*program };
        let runner = ThreadExportRunner::new_forced(workers);
        let mut image = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        let (exported, times, slots) = crate::export_records_par_into_sink_with_slots(
            &input, &[], platform, crate::IncrementalLayoutConfig::PADDED,
            &mut crate::VecImageSink::new(&mut image, alloc), alloc, &runner,
        ).expect("vector sink").expect("padded export");
        let slots = slots.expect("padded slot table");
        let encoded = guard_bytes(with alloc = alloc { slots.encode().expect("encode BLZSLT01") });
        let mut slice_bytes = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        let (slice_exported, slice_times, slice_slots) = crate::export_records_par_into_slices_with_slots(
            &input, &[], platform, crate::IncrementalLayoutConfig::PADDED,
            &mut crate::MemSliceSink::new(&mut slice_bytes, alloc), alloc, &runner,
        ).expect("slice sink").expect("padded slice export");
        let slice_encoded = guard_bytes(with alloc = alloc { slice_slots.expect("padded slice slot table").encode().expect("encode slice slots") });
        assert_eq!(slice_times.aot_io_backend, crate::BulkIoBackend::InMemory);
        assert_eq!(slice_exported, exported);
        assert_eq!(slice_bytes.as_slice(), image.as_slice(), "{platform:?}, {workers} workers, shuffled={shuffled}");
        assert_eq!(slice_encoded.as_slice(), encoded.as_slice(), "{platform:?}, {workers} workers, shuffled={shuffled}");
        drop(slice_bytes);
        assert_eq!(&encoded[..8], b"BLZSLT01");
        assert_eq!(&encoded[8..12], &5u32.to_le_bytes());
        assert!(times.aot_parallel_mmap_atoms > 0);
        assert_eq!(times.aot_full_relink_count, 1);
        assert_eq!(crate::summarize_records_incremental(&input, &slots, image.len()).unwrap(), exported);
        match platform {
            Platform::MacosArm64 => { check::macho(&image).unwrap(); }
            Platform::LinuxArm64 => { check::elf(&image).unwrap(); }
            Platform::LinuxX86_64 => { check::elf_x86_64(&image).unwrap(); }
            Platform::WindowsX86_64 | Platform::WindowsArm64 => { crate::pe::verify_pe32plus(&image).unwrap(); }
        }
        match &baseline {
            None => baseline = Some((image, encoded)),
            Some((base_image, base_slots)) => {
                assert_eq!(image.as_slice(), base_image.as_slice(), "{platform:?}, {workers} workers, shuffled={shuffled}");
                assert_eq!(encoded.as_slice(), base_slots.as_slice(), "{platform:?}, {workers} workers, shuffled={shuffled}");
            }
        }
    }
}

#[test]
fn padded_sink_and_slots_are_deterministic_across_workers_and_input_orders() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        for platform in [Platform::MacosArm64, Platform::LinuxArm64, Platform::LinuxX86_64] {
            let (records, names) = if platform.is_x86_64() {
                make_synthetic_x86_64_records(128, 16)
            } else {
                make_synthetic_export_records(128, 16)
            };
            let mut functions = LinearGuard::new(CapVec::with_capacity(records.len()), move |v| v.drop_with(alloc));
            for (symbol, bytes) in records.iter() {
                functions.push(RecordFunction { symbol: *symbol, record: read_v2(bytes), tier: Tier::Optimized });
            }
            let mut symbol_names = LinearGuard::new(CapVec::with_capacity(names.len()), move |v| v.drop_with(alloc));
            for (symbol, name) in names.iter() {
                symbol_names.push((*symbol, name.as_str()));
            }
            let program = RecordsProgramIn {
                name: "padded-determinism", functions: &functions, data: &[],
                entry: Entry::CMain { main: sym("main") }, panic: Panic::Abort,
                personality: None, tls: None, profile: None, natives: None, exports: &[],
                inits: &[], bootstrap_init: None, symbol_names: &symbol_names, producer: None,
            };
            assert_padded_sink_determinism(&program, platform);
            drop(functions);
            drop(symbol_names);
            records.drop_with_fn(alloc, |(_, bytes)| bytes.drop_with(alloc));
            names.drop_with_fn(alloc, |(_, name)| name.drop_with(alloc));
        }
    }
}

/// Rule 23 + Rule 25 proof: verifies `mold`-style parallel prefix-sum direct-write linker and
/// 256-way parallel radix ICF produce 100% bit-for-bit identical output across `workers = 1` vs
/// `workers = 4` on Mach-O ARM64 (with SlotTable capture), ELF ARM64, and ELF x86-64, with
/// exact ICF folding of duplicate records across >= 1,000 functions.
#[test]
fn mold_parallel_linker_bit_identical_macho_arm64_elf_arm64_and_elf_x86_64() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {

        // 1. ARM64 (Mach-O ARM64 + SlotTable, and ELF ARM64) with 1,200 functions (> 512 radix ICF
        //    threshold, including exact ICF duplicates).
        let (mut records, owned_names) = make_synthetic_export_records(1_200, 128);
        // Make every 10th function (for i >= 20) an exact ICF duplicate of `i - 10` (same code & callee).
        for i in (20..1_200).step_by(10) {
            let dup = CapVec::from_slice(records[i - 10].1.as_slice());
            replace_linear(&mut records[i].1, dup).free();
        }
        let mut funcs = CapVec::with_capacity(records.len());
        for (s, bytes) in records.iter() {
            funcs.push(RecordFunction {
                symbol: *s,
                record: read_v2(bytes.as_slice()),
                tier: Tier::Fast,
            });
        }
        let mut sym_names = CapVec::with_capacity(owned_names.len());
        for (s, name) in owned_names.iter() {
            sym_names.push((*s, name.as_str()));
        }
        let prog = RecordsProgramIn {
            name: "mold_par_det_a64",
            functions: funcs.as_slice(),
            data: &[],
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: sym_names.as_slice(),
            producer: None,
        };

        for platform in [Platform::MacosArm64, Platform::LinuxArm64] {
            let mut out_1 = guard_bytes(CapVec::new());
            let mut out_4 = guard_bytes(CapVec::new());
            let r1 = ThreadExportRunner::new(1);
            let r4 = ThreadExportRunner::new_forced(4);
            let (exp_1, _, slots_1) = crate::export_records_par_with_slots(&prog, platform, &mut out_1, &r1)
                .expect("workers=1 export succeeds");
            let (exp_4, _, slots_4) = crate::export_records_par_with_slots(&prog, platform, &mut out_4, &r4)
                .expect("workers=4 export succeeds");
            assert!(exp_1.folded >= 100, "{platform:?} expected parallel radix ICF to fold >=100 exact duplicates, got {}", exp_1.folded);
            assert_eq!(exp_1, exp_4, "{platform:?} Exported metadata mismatch between 1 and 4 workers");
            assert_eq!(out_1.as_slice(), out_4.as_slice(), "{platform:?} output bytes differ between 1 and 4 workers");
            assert_eq!(slots_1, slots_4, "{platform:?} direct-write SlotTable differs between 1 and 4 workers");
            match platform {
                Platform::MacosArm64 => { check::macho(&out_4).expect("Mach-O ARM64 validates"); }
                Platform::LinuxArm64 | Platform::LinuxX86_64 => { check::elf(&out_4).expect("ELF ARM64 validates"); }
                Platform::WindowsX86_64 | Platform::WindowsArm64 => { crate::pe::verify_pe32plus(&out_4).expect("PE32+ validates"); }
            }
        }

        // 2. ELF x86-64 with 1,200 functions (`Pc32`, `GotPc32` GOTPCRELX relax, PLT stub, exact ICF
        //    duplicates + same-code/different-callee non-duplicates).
        let (x64_records, x64_names) = make_synthetic_x86_64_records(1_200, 256);
        let mut x64_funcs = CapVec::with_capacity(x64_records.len());
        for (s, bytes) in x64_records.iter() {
            x64_funcs.push(RecordFunction {
                symbol: *s,
                record: read_v2(bytes.as_slice()),
                tier: Tier::Optimized,
            });
        }
        let mut x64_sym_names = CapVec::with_capacity(x64_names.len());
        for (s, name) in x64_names.iter() {
            x64_sym_names.push((*s, name.as_str()));
        }
        let x64_prog = RecordsProgramIn {
            name: "mold_par_det_x64",
            functions: x64_funcs.as_slice(),
            data: &[],
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: x64_sym_names.as_slice(),
            producer: None,
        };
        let mut x64_out_1 = guard_bytes(CapVec::new());
        let mut x64_out_4 = guard_bytes(CapVec::new());
        let (x64_exp_1, _) = crate::export_records_par(&x64_prog, Platform::LinuxX86_64, &mut x64_out_1, &ThreadExportRunner::new(1))
            .expect("x86-64 workers=1 succeeds");
        let (x64_exp_4, _) = crate::export_records_par(&x64_prog, Platform::LinuxX86_64, &mut x64_out_4, &ThreadExportRunner::new_forced(4))
            .expect("x86-64 workers=4 succeeds");
        assert!(x64_exp_1.folded >= 190, "x86-64 parallel radix ICF must fold exact duplicates, got {}", x64_exp_1.folded);
        assert!(x64_exp_1.folded < 250, "x86-64 parallel radix ICF must NOT fold same-code/different-callee fns, got {}", x64_exp_1.folded);
        assert_eq!(x64_exp_1, x64_exp_4, "x86-64 Exported metadata mismatch between 1 and 4 workers");
        assert_eq!(x64_out_1.as_slice(), x64_out_4.as_slice(), "ELF x86-64 bytes differ between 1 and 4 workers");
        check::elf(&x64_out_4).expect("ELF x86-64 validates");
        x64_sym_names.free();
        x64_funcs.free();
        x64_records.drop_with_fn(alloc, |(_, bytes)| bytes.drop_with(alloc));
        x64_names.drop_with_fn(alloc, |(_, name)| name.drop_with(alloc));
        sym_names.free();
        funcs.free();
        records.drop_with_fn(alloc, |(_, bytes)| bytes.drop_with(alloc));
        owned_names.drop_with_fn(alloc, |(_, name)| name.drop_with(alloc));
    }
}

#[test]
fn init_plan_presence_and_reservation() {
    let statics = [InitStatic { symbol: sym("INIT"), priority: None }];
    assert_eq!(InitPlan::default().native_inits_len, 0);
    for (platform, elf) in [
        (Platform::LinuxArm64, true),
        (Platform::LinuxX86_64, true),
        (Platform::MacosArm64, false),
        (Platform::WindowsArm64, false),
        (Platform::WindowsX86_64, false),
    ] {
        for (tls_init_fn, bootstrap_init_fn, fixed_bytes) in [
            (None, None, 0),
            (Some(sym("tls")), None, 8),
            (None, Some(sym("bootstrap")), 8),
            (Some(sym("tls")), Some(sym("bootstrap")), 16),
        ] {
            for has_static in [false, true] {
                for native_inits_len in [0, 24] {
                    let plan = InitPlan {
                        platform,
                        tls_init_fn,
                        bootstrap_init_fn,
                        statics: if has_static { &statics } else { &[] },
                        native_inits_len,
                        ..InitPlan::default()
                    };
                    let rust = fixed_bytes != 0 || has_static;
                    assert_eq!(plan.fixed_slot_bytes(), fixed_bytes);
                    assert_eq!(plan.has_rust_inits(), rust);
                    assert_eq!(plan.has_inits(), rust || native_inits_len != 0);
                    assert_eq!(plan.native_tail_len(), if elf && rust { native_inits_len } else { 0 });
                }
            }
        }
    }
}

fn elf_program_headers(file: &[u8]) -> core::slice::ChunksExact<'_, u8> {
    let start = usize::try_from(r64(file, 32)).expect("e_phoff");
    let count = usize::from(r16(file, 56));
    file[start..start + count * 56].chunks_exact(56)
}

fn elf_dynamic_tag(file: &[u8], tag: u64) -> u64 {
    let ph = elf_program_headers(file).find(|p| r32(p, 0) == elf::PT_DYNAMIC).expect("PT_DYNAMIC");
    let start = usize::try_from(r64(ph, 8)).expect("p_offset");
    let len = usize::try_from(r64(ph, 32)).expect("p_filesz");
    let entry = file[start..start + len].chunks_exact(16)
        .take_while(|d| r64(d, 0) != elf::DT_NULL)
        .find(|d| r64(d, 0) == tag)
        .unwrap_or_else(|| panic!("missing ELF dynamic tag {tag}"));
    r64(entry, 8)
}

fn elf_file_offset(file: &[u8], va: u64) -> usize {
    for ph in elf_program_headers(file).filter(|p| r32(p, 0) == elf::PT_LOAD) {
        let base = r64(ph, 16);
        if va >= base && va - base < r64(ph, 32) {
            return usize::try_from(r64(ph, 8) + (va - base)).expect("PT_LOAD file offset");
        }
    }
    panic!("address {va:#x} outside file-backed PT_LOAD segments");
}

/// Read DT_INIT_ARRAY, DT_INIT_ARRAYSZ and each (slot offset, target) from AArch64 RELA.
fn read_elf_init_targets(file: &[u8]) -> (u64, u64, CapVec<(u64, u64)>) using alloc: Alloc<'_> {
    let init_va = elf_dynamic_tag(file, 25);
    let init_sz = elf_dynamic_tag(file, 27);
    let rela_off = elf_file_offset(file, elf_dynamic_tag(file, elf::DT_RELA));
    let relasz = usize::try_from(elf_dynamic_tag(file, elf::DT_RELASZ)).expect("DT_RELASZ");
    let mut slots = CapVec::new();
    for rela in file[rela_off..rela_off + relasz].chunks_exact(24) {
        let at = r64(rela, 0);
        if at >= init_va && at - init_va < init_sz {
            assert_eq!(r64(rela, 8), elf::R_AARCH64_RELATIVE);
            slots.push((at - init_va, r64(rela, 16)));
        }
    }
    slots.sort_unstable_by_key(|&(slot_off, _)| slot_off);
    (init_va, init_sz, slots)
}

#[test]
fn elf_dylib_bootstrap_only_reserves_dt_init_array() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let bootstrap = sym("bootstrap");
        let code = rec(&[NOP, RET], &[], &[]);
        let functions = [
            RecordFunction { symbol: bootstrap, record: read_v2(code.as_slice()), tier: Tier::Fast },
        ];
        let prog = RecordsProgramIn {
            natives: None,
            exports: &[],
            bootstrap_init: Some(bootstrap),
            inits: &[],
            tls: None,
            ..program(&functions, &[], None)
        };
        let mut so = guard_bytes(CapVec::new());
        let symbols = [("bootstrap", bootstrap)];
        export_records_dylib(&prog, Platform::LinuxArm64, &symbols, "libboot.so", &mut so)
            .expect("bootstrap-only ELF dylib must reserve DT_INIT_ARRAY without HeaderRoom failure");

        let table = |tag| elf_file_offset(&so, elf_dynamic_tag(&so, tag));
        let (_, shndx, bootstrap_at) = lookup_elf_sysv_hash(
            &so,
            table(4), // DT_HASH
            table(elf::DT_SYMTAB),
            table(elf::DT_STRTAB),
            usize::try_from(elf_dynamic_tag(&so, elf::DT_STRSZ)).expect("DT_STRSZ"),
            b"bootstrap",
        ).expect("exported bootstrap function");
        assert_ne!(shndx, 0);
        let (_, size, slots) = read_elf_init_targets(&so);
        assert_eq!(size, 8, "DT_INIT_ARRAYSZ must cover the 8-byte bootstrap slot");
        assert_eq!(slots.as_slice(), &[(0, bootstrap_at)]);
        slots.free();
    }
}

#[cfg(feature = "native")]
#[test]
fn elf_dylib_bootstrap_precedes_native_init_without_rust_statics() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let img = LinearGuard::new(linux_native_image(false, 0x3_0078, 0), move |v| v.drop_with(alloc));
        let bootstrap = sym("bootstrap");
        let code = rec(&[NOP, RET], &[], &[]);
        let callback = rec(&[MOV_W0_42, RET], &[], &[]);
        let functions = [
            RecordFunction { symbol: sym("rust_cb"), record: read_v2(callback.as_slice()), tier: Tier::Fast },
            RecordFunction { symbol: bootstrap, record: read_v2(code.as_slice()), tier: Tier::Fast },
        ];
        let exports = [CExport { name: b"rust_cb", symbol: sym("rust_cb") }];
        let prog = RecordsProgramIn {
            natives: Some(&img),
            exports: &exports,
            bootstrap_init: Some(bootstrap),
            inits: &[],
            tls: None,
            ..program(&functions, &[], None)
        };
        let mut so = guard_bytes(CapVec::new());
        let symbols = [("rust_cb", sym("rust_cb")), ("bootstrap", bootstrap)];
        export_records_dylib(&prog, Platform::LinuxArm64, &symbols, "libinit.so", &mut so)
            .expect("ELF dylib with bootstrap and native constructors");

        // Resolve both targets independently of the init array and its relocation addends.
        let table = |tag| elf_file_offset(&so, elf_dynamic_tag(&so, tag));
        let (_, shndx, bootstrap_at) = lookup_elf_sysv_hash(
            &so,
            table(4), // DT_HASH
            table(elf::DT_SYMTAB),
            table(elf::DT_STRTAB),
            usize::try_from(elf_dynamic_tag(&so, elf::DT_STRSZ)).expect("DT_STRSZ"),
            b"bootstrap",
        ).expect("exported bootstrap function");
        assert_ne!(shndx, 0);
        let native_text = elf_program_headers(&so)
            .filter(|p| r32(p, 0) == elf::PT_LOAD && r32(p, 4) & elf::PF_X != 0)
            .nth(1)
            .expect("native executable PT_LOAD");
        let shift = r64(native_text, 16) - img.region(Region::Text).expect("native text").at;
        let c_init = img.exports.iter().find(|(name, _)| *name == b"c_init").expect("native c_init").1;
        let (_, size, slots) = read_elf_init_targets(&so);
        assert_eq!(size, 16, "DT_INIT_ARRAYSZ");
        assert_eq!(slots.as_slice(), &[(0, bootstrap_at), (8, c_init + shift)]);
        slots.free();
    }
}

/// Rust `#[link_section = ".init_array..."]` statics are sorted by ascending numeric priority
/// (e.g. `.init_array.00098` -> `.init_array.00099` -> unsuffixed `.init_array`), emitted into
/// ELF `DT_INIT_ARRAY` / `DT_INIT_ARRAYSZ` with `R_AARCH64_RELATIVE` relocations, merged cleanly
/// into one contiguous `DT_INIT_ARRAY` alongside native C `Region::Inits` when both are present,
/// and emitted into Mach-O `__DATA_CONST,__mod_init_func` after macOS TLS init.
#[test]
fn rust_init_array_elf_priority_native_merge_and_macho() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // Four distinct functions with distinct code so folding keeps separate addresses.
        let main_bytes = rec(&[MOV_W0_42, RET], &[], &[]);
        let init98_bytes = rec(&[NOP, RET], &[], &[]);
        let init99_bytes = rec(&[NOP, NOP, RET], &[], &[]);
        let init_plain_bytes = rec(&[NOP, NOP, NOP, RET], &[], &[]);
        let rust_cb_bytes = rec(&[NOP, NOP, NOP, NOP, RET], &[], &[]);

        let fs = [
            RecordFunction { symbol: sym("main"), record: read_v2(main_bytes.as_slice()), tier: Tier::Fast },
            RecordFunction { symbol: sym("init_98"), record: read_v2(init98_bytes.as_slice()), tier: Tier::Fast },
            RecordFunction { symbol: sym("init_99"), record: read_v2(init99_bytes.as_slice()), tier: Tier::Fast },
            RecordFunction { symbol: sym("init_plain"), record: read_v2(init_plain_bytes.as_slice()), tier: Tier::Fast },
            RecordFunction { symbol: sym("rust_cb"), record: read_v2(rust_cb_bytes.as_slice()), tier: Tier::Fast },
        ];
        let zero8 = [0u8; 8];
        let w98 = [DataWord { at: 0, target: Some(Target { space: Space::Func, symbol: sym("init_98") }), addend: 0 }];
        let w99 = [DataWord { at: 0, target: Some(Target { space: Space::Func, symbol: sym("init_99") }), addend: 0 }];
        let wplain = [DataWord { at: 0, target: Some(Target { space: Space::Func, symbol: sym("init_plain") }), addend: 0 }];
        let data = [
            Data { target: Target { space: Space::Static, symbol: sym("INIT_PLAIN") }, bytes: &zero8, align: 8, words: &wplain, outside: &[], place: DataPlace::ReadOnly },
            Data { target: Target { space: Space::Static, symbol: sym("INIT_99") }, bytes: &zero8, align: 8, words: &w99, outside: &[], place: DataPlace::ReadOnly },
            Data { target: Target { space: Space::Static, symbol: sym("INIT_98") }, bytes: &zero8, align: 8, words: &w98, outside: &[], place: DataPlace::ReadOnly },
        ];
        // Given deliberately out of priority order; reversed input must produce byte-identical output.
        let inits_a = [
            InitStatic { symbol: sym("INIT_PLAIN"), priority: None },
            InitStatic { symbol: sym("INIT_99"), priority: Some(99) },
            InitStatic { symbol: sym("INIT_98"), priority: Some(98) },
        ];
        let inits_b = [inits_a[2], inits_a[1], inits_a[0]];

        // 1. Pure-Rust ELF with 3 Rust .init_array statics (no native C image).
        let prog_pure_a = RecordsProgramIn {
            name: "elf-rust-inits",
            functions: &fs,
            data: &data,
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Unwind,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &inits_a,
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };
        let prog_pure_b = RecordsProgramIn { inits: &inits_b, ..prog_pure_a };
        let mut pure_a = guard_bytes(CapVec::new());
        let mut pure_b = guard_bytes(CapVec::new());
        export_records(&prog_pure_a, Platform::LinuxArm64, &mut pure_a).expect("pure Rust ELF export");
        export_records(&prog_pure_b, Platform::LinuxArm64, &mut pure_b).expect("pure Rust ELF export (reversed)");
        assert_eq!(&pure_a[..], &pure_b[..], "ELF Rust init_array export must be deterministic across input orders");
        let pure_facts = check::elf(&pure_a).expect("check::elf pure Rust inits");
        let (pure_va, pure_sz, pure_slots) = read_elf_init_targets(&pure_a);
        assert_eq!(pure_facts.init_array, Some((pure_va, 24)), "DT_INIT_ARRAYSZ must cover all 3 Rust inits (24 bytes)");
        assert_eq!(pure_sz, 24);
        assert_eq!(pure_slots.len(), 3);
        assert_eq!([pure_slots[0].0, pure_slots[1].0, pure_slots[2].0], [0, 8, 16]);
        // Verify exact priority ordering by checking the code length at each target function address.
        // init_98 has 2 insts (NOP, RET), init_99 has 3 (NOP, NOP, RET), init_plain has 4 (NOP, NOP, NOP, RET).
        let inst_at = |file: &[u8], va: u64| r32(file, usize::try_from(va).expect("instruction offset"));
        assert_eq!(inst_at(&pure_a, pure_slots[0].1 + 4), RET, "slot 0 must be init_98 (priority 98)");
        assert_eq!(inst_at(&pure_a, pure_slots[1].1 + 8), RET, "slot 1 must be init_99 (priority 99)");
        assert_eq!(inst_at(&pure_a, pure_slots[2].1 + 12), RET, "slot 2 must be init_plain (unsuffixed)");

        // 2. ELF with BOTH Rust .init_array statics AND native C Region::Inits -> ONE contiguous DT_INIT_ARRAY!
        #[cfg(feature = "native")]
        {
            let img = LinearGuard::new(linux_native_image(true, 0x3_0080, 3), move |v| v.drop_with(alloc));
            let c_exports = [crate::input::CExport { name: b"rust_cb", symbol: sym("rust_cb") }];
            let prog_both = RecordsProgramIn { natives: Some(&img), exports: &c_exports, ..prog_pure_a };
            let mut both = guard_bytes(CapVec::new());
            export_records(&prog_both, Platform::LinuxArm64, &mut both).expect("ELF Rust + native C inits export");
            let both_facts = check::elf(&both).expect("check::elf Rust + native C inits");
            let (both_va, both_sz, both_slots) = read_elf_init_targets(&both);
            assert_eq!(both_facts.init_array, Some((both_va, 32)), "DT_INIT_ARRAYSZ must merge 24B Rust + 8B C = 32B");
            assert_eq!(both_sz, 32);
            assert_eq!(both_slots.len(), 4, "all 4 init_array slots must have R_AARCH64_RELATIVE relocations");
            assert_eq!([both_slots[0].0, both_slots[1].0, both_slots[2].0, both_slots[3].0], [0, 8, 16, 24]);
            assert_eq!(inst_at(&both, both_slots[0].1 + 4), RET, "slot 0 is Rust init_98");
            assert_eq!(inst_at(&both, both_slots[1].1 + 8), RET, "slot 1 is Rust init_99");
            assert_eq!(inst_at(&both, both_slots[2].1 + 12), RET, "slot 2 is Rust init_plain");
            assert!(both_slots[3].1 > both_va, "slot 3 points to shifted native C c_init");
            both_slots.free();
        }

        // 3. Mach-O with Rust __mod_init_func statics emits 24-byte __DATA_CONST,__mod_init_func.
        let mut mac_out = guard_bytes(CapVec::new());
        export_records(&prog_pure_a, Platform::MacosArm64, &mut mac_out).expect("Mach-O Rust inits export");
        let mac_facts = check::macho(&mac_out).expect("check::macho Rust inits");
        assert!(matches!(mac_facts.mod_init, Some((_, 24))), "Mach-O must emit 24-byte __DATA_CONST,__mod_init_func");

        // 4. Refusals: missing static datum and invalid (zeroed / non-8-byte) datum.
        let missing_init = [InitStatic { symbol: sym("NO_SUCH_INIT"), priority: Some(98) }];
        let mut err_out = guard_bytes(CapVec::new());
        assert_eq!(
            export_records(&RecordsProgramIn { inits: &missing_init, ..prog_pure_a }, Platform::LinuxArm64, &mut err_out),
            Err(ExportError::InitNotPlaced { symbol: sym("NO_SUCH_INIT") })
        );
        let bad_zero = [Data { target: Target { space: Space::Static, symbol: sym("BAD_ZERO") }, bytes: &[], align: 8, words: &[], outside: &[], place: DataPlace::Zeroed { len: 8 } }];
        let bad_zero_init = [InitStatic { symbol: sym("BAD_ZERO"), priority: None }];
        assert!(matches!(
            export_records(&RecordsProgramIn { data: &bad_zero, inits: &bad_zero_init, ..prog_pure_a }, Platform::LinuxArm64, &mut err_out),
            Err(ExportError::InitBadDatum { symbol, .. }) if symbol == sym("BAD_ZERO")
        ));
        assert_eq!(
            export_records(&RecordsProgramIn { bootstrap_init: Some(sym("NO_SUCH_BOOTSTRAP")), ..prog_pure_a }, Platform::LinuxArm64, &mut err_out),
            Err(ExportError::BootstrapInitNotPlaced { symbol: sym("NO_SUCH_BOOTSTRAP") })
        );
        pure_slots.free();
    }
}

/// A standalone Linux AArch64 ELF exported with NO native image still declares
/// `DT_NEEDED libc.so.6`, `DT_NEEDED libm.so.6`, and `DT_NEEDED libgcc_s.so.1` so Rust math
/// (`log2`, etc.) and unwinder/compiler-rt calls (`_Unwind_DeleteException`, `__*ti*`) bind at
/// load time without requiring explicit native library flags.
#[test]
fn elf_without_native_image_needs_libc_libm_and_libgcc_s() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let main_rec = rec(&[STP, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, LDP, RET], &[], &[(8, "log2")]);
        let fs = [RecordFunction { symbol: sym("main"), record: read_v2(main_rec.as_slice()), tier: Tier::Fast }];
        let prog = RecordsProgramIn {
            name: "elf-libm",
            functions: &fs,
            data: &[],
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };
        let mut out = guard_bytes(CapVec::new());
        export_records(&prog, Platform::LinuxArm64, &mut out).expect("export Linux ELF");
        let facts = check::elf(&out).expect("check::elf");
        assert_eq!(facts.needed, 3, "DT_NEEDED: libc.so.6, libm.so.6, libgcc_s.so.1");

        let u16_at = |at: usize| u16::from_le_bytes(out[at..at + 2].try_into().expect("u16"));
        let u32_at = |at: usize| u32::from_le_bytes(out[at..at + 4].try_into().expect("u32"));
        let u64_at = |at: usize| u64::from_le_bytes(out[at..at + 8].try_into().expect("u64"));
        let phoff = usize::try_from(u64_at(32)).expect("phoff");
        let phnum = usize::from(u16_at(56));
        let mut loads = CapVec::new();
        let mut dyn_ph = None;
        for k in 0..phnum {
            let p = phoff + 56 * k;
            let kind = u32_at(p);
            let off = u64_at(p + 8);
            let va = u64_at(p + 16);
            let filesz = u64_at(p + 32);
            match kind {
                1 => loads.push((off, va, filesz)),
                2 => dyn_ph = Some((usize::try_from(off).expect("dyn off"), usize::try_from(filesz).expect("dyn len"))),
                _ => {}
            }
        }
        let (dyn_off, dyn_len) = dyn_ph.expect("PT_DYNAMIC");
        let mut strtab_va = None;
        let mut needed_offs = CapVec::new();
        let mut off = 0usize;
        while off + 16 <= dyn_len {
            let tag = u64_at(dyn_off + off);
            let val = u64_at(dyn_off + off + 8);
            match tag {
                0 => break,
                1 => needed_offs.push(usize::try_from(val).expect("needed off")),
                5 => strtab_va = Some(val),
                _ => {}
            }
            off += 16;
        }
        let strtab_va = strtab_va.expect("DT_STRTAB");
        let strtab_off = loads
            .iter()
            .find_map(|&(p_off, p_va, p_filesz)| {
                (strtab_va >= p_va && strtab_va < p_va + p_filesz)
                    .then(|| usize::try_from(p_off + (strtab_va - p_va)).expect("strtab off"))
            })
            .expect("DT_STRTAB in PT_LOAD");
        let mut needed_names = CapVec::new();
        for &name_off in needed_offs.iter() {
            let start = strtab_off + name_off;
            let len = out[start..].iter().position(|&b| b == 0).expect("NUL");
            needed_names.push(&out[start..start + len]);
        }
        assert_eq!(&needed_names[..], &[&b"libc.so.6"[..], &b"libm.so.6"[..], &b"libgcc_s.so.1"[..]]);
        needed_names.free();
        needed_offs.free();
        loads.free();
    }
}

/// Walks a Mach-O `LC_DYLD_EXPORTS_TRIE` blob to look up `name` -> `(flags, address)`.
fn lookup_macho_export_trie(trie: &[u8], name: &[u8]) -> Option<(u64, u64)> {
    fn read_uleb(buf: &[u8], at: &mut usize) -> Option<u64> {
        let mut value = 0u64;
        let mut shift = 0u32;
        loop {
            let byte = *buf.get(*at)?;
            *at += 1;
            value |= u64::from(byte & 0x7f).checked_shl(shift)?;
            if byte & 0x80 == 0 {
                return Some(value);
            }
            shift = shift.checked_add(7)?;
        }
    }
    let mut node = 0usize;
    let mut rest = name;
    loop {
        let mut p = node;
        let terminal = usize::try_from(read_uleb(trie, &mut p)?).ok()?;
        if rest.is_empty() {
            if terminal == 0 {
                return None;
            }
            let flags = read_uleb(trie, &mut p)?;
            let addr = read_uleb(trie, &mut p)?;
            return Some((flags, addr));
        }
        p = p.checked_add(terminal)?;
        let count = *trie.get(p)?;
        p += 1;
        let mut next: Option<(usize, usize)> = None;
        for _ in 0..count {
            let tail = trie.get(p..)?;
            let nul = tail.iter().position(|&b| b == 0)?;
            let label = tail.get(..nul)?;
            p = p.checked_add(nul + 1)?;
            let offset = usize::try_from(read_uleb(trie, &mut p)?).ok()?;
            if next.is_none() && rest.starts_with(label) {
                next = Some((offset, label.len()));
            }
        }
        let (offset, len) = next?;
        node = offset;
        rest = rest.get(len..)?;
    }
}

/// Walks an ELF SysV `DT_HASH` table to look up `name` -> `(st_info, st_shndx, st_value)`.
fn lookup_elf_sysv_hash(
    file: &[u8],
    hash_off: usize,
    dynsym_off: usize,
    dynstr_off: usize,
    dynstr_len: usize,
    name: &[u8],
) -> Option<(u8, u16, u64)> {
    use crate::bytes;
    let mut h: u32 = 0;
    for &b in name {
        h = (h << 4).wrapping_add(u32::from(b));
        let g = h & 0xF000_0000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= !g;
    }
    let nbucket = bytes::get32(file, hash_off);
    let nchain = bytes::get32(file, hash_off + 4);
    if nbucket == 0 || nchain == 0 {
        return None;
    }
    let bucket_idx = usize::try_from(h % nbucket).ok()?;
    let buckets_off = hash_off + 8;
    let chains_off = buckets_off + usize::try_from(nbucket).ok()? * 4;
    let mut sym_idx = bytes::get32(file, buckets_off + bucket_idx * 4);
    let mut steps = 0u32;
    while sym_idx != 0 && sym_idx < nchain && steps < nchain {
        steps += 1;
        let sym_at = dynsym_off + usize::try_from(sym_idx).ok()? * 24;
        let st_name = usize::try_from(bytes::get32(file, sym_at)).ok()?;
        let st_info = *file.get(sym_at + 4)?;
        let st_shndx = bytes::get16(file, sym_at + 6);
        let st_value = bytes::get64(file, sym_at + 8);
        if st_name < dynstr_len {
            let tail = file.get(dynstr_off + st_name..dynstr_off + dynstr_len)?;
            let nul = tail.iter().position(|&b| b == 0)?;
            if tail.get(..nul) == Some(name) {
                return Some((st_info, st_shndx, st_value));
            }
        }
        sym_idx = bytes::get32(file, chains_off + usize::try_from(sym_idx).ok()? * 4);
    }
    None
}

/// `export_dylib` exports both a function (`blaze_proc_macro_expand`) and a static
/// (`__rustc_proc_macro_decls_blaze__`) as a valid Mach-O `MH_DYLIB` on macOS arm64 (no
/// `__PAGEZERO`, `__TEXT` at `vmaddr = 0`, `LC_ID_DYLIB`, `LC_DYLD_EXPORTS_TRIE` containing
/// `_blaze_proc_macro_expand` and `___rustc_proc_macro_decls_blaze__`, valid ad-hoc
/// `LC_CODE_SIGNATURE` with `execSegFlags == 0`) and as a valid ELF `ET_DYN` `.so` on Linux arm64.
#[test]
fn export_dylib_macos_and_linux_exports_func_and_static() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let expand_sym = sym("blaze_proc_macro_expand");
        let decls_sym = sym("__rustc_proc_macro_decls_blaze__");
        let expand_rec = rec(&[MOV_W0_42, RET], &[], &[]);
        let decls_target = Target { space: Space::Static, symbol: decls_sym };
        let decls_words = [DataWord { at: 0, target: Some(Target { space: Space::Func, symbol: expand_sym }), addend: 0 }];
        let decls_bytes = [0u8; 16];
        let funcs = [RecordFunction {
            symbol: expand_sym,
            record: read_v2(expand_rec.as_slice()),
            tier: Tier::Fast,
        }];
        let data = [Data {
            target: decls_target,
            bytes: &decls_bytes,
            align: 8,
            words: &decls_words,
            outside: &[],
            place: DataPlace::ReadOnly,
        }];
        let custom_producer = "blaze 0.0.0 (nightly-2026-10-27) tier=optimized";
        // `Entry::Hosted` (with no `main` in `functions`) MUST be accepted by `export_records_dylib`.
        let prog = RecordsProgramIn {
            name: "blaze_pm_test",
            functions: &funcs,
            data: &data,
            entry: Entry::Hosted { start: sym("unused_hosted_entry") },
            panic: Panic::Unwind,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: Some(custom_producer),
        };
        let exported_syms = [
            ("blaze_proc_macro_expand", expand_sym),
            ("__rustc_proc_macro_decls_blaze__", decls_sym),
        ];

        // --- macOS arm64 MH_DYLIB ---
        let install_name = "@rpath/blaze_pm.dylib";
        let mut dylib_a = guard_bytes(CapVec::new());
        let mut dylib_b = guard_bytes(CapVec::new());
        let meta_a = export_records_dylib(&prog, Platform::MacosArm64, &exported_syms, install_name, &mut dylib_a)
            .expect("macOS export_records_dylib must succeed");
        let meta_b = export_records_dylib(&prog, Platform::MacosArm64, &exported_syms, install_name, &mut dylib_b)
            .expect("macOS export_records_dylib repeat must succeed");
        assert_eq!(dylib_a.as_slice(), dylib_b.as_slice(), "macOS export_dylib must be byte-deterministic");
        assert_eq!(meta_a, meta_b);
        assert_eq!(read_producer(&dylib_a), Some(custom_producer), "Mach-O dylib carries exact __blaze_ver stamp");

        // Mach-O header checks: MH_DYLIB (6), flags include MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL, no MH_PIE.
        assert_eq!(bytes::get32(&dylib_a, 0), 0xFEED_FACF, "MH_MAGIC_64");
        assert_eq!(bytes::get32(&dylib_a, 4), 0x0100_000C, "CPU_TYPE_ARM64");
        assert_eq!(bytes::get32(&dylib_a, 12), 6, "filetype must be MH_DYLIB (6)");
        let flags = bytes::get32(&dylib_a, 24);
        assert_eq!(flags & (0x1 | 0x4 | 0x80), 0x1 | 0x4 | 0x80, "MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL");
        assert_eq!(flags & 0x20_0000, 0, "MH_DYLIB must not set MH_PIE");

        let ncmds = bytes::get32(&dylib_a, 16);
        let mut at = 32usize;
        let mut saw_pagezero = false;
        let mut saw_main = false;
        let mut saw_dylinker = false;
        let mut text_vm: Option<(u64, u64)> = None;
        let mut text_sect: Option<(u64, u64)> = None;
        let mut const_sect: Option<(u64, u64)> = None;
        let mut id_dylib: Option<&[u8]> = None;
        let mut saw_libsystem = false;
        let mut exports_trie: Option<(usize, usize)> = None;
        let mut symtab: Option<(usize, u32, usize, usize)> = None;
        let mut dysymtab_extdef: Option<(u32, u32)> = None;
        let mut signature: Option<(usize, usize)> = None;
        for _ in 0..ncmds {
            let cmd = bytes::get32(&dylib_a, at);
            let cmdsize = usize::try_from(bytes::get32(&dylib_a, at + 4)).expect("cmdsize");
            match cmd {
                0x19 => {
                    let seg_name = &dylib_a[at + 8..at + 24];
                    if seg_name.starts_with(b"__PAGEZERO\0") {
                        saw_pagezero = true;
                    }
                    let vmaddr = bytes::get64(&dylib_a, at + 24);
                    let filesize = bytes::get64(&dylib_a, at + 48);
                    let nsects = usize::try_from(bytes::get32(&dylib_a, at + 64)).expect("nsects");
                    if seg_name.starts_with(b"__TEXT\0") {
                        text_vm = Some((vmaddr, filesize));
                    }
                    for k in 0..nsects {
                        let s = at + 72 + k * 80;
                        let sect_name = &dylib_a[s..s + 16];
                        let s_addr = bytes::get64(&dylib_a, s + 32);
                        let s_size = bytes::get64(&dylib_a, s + 40);
                        if sect_name.starts_with(b"__text\0") {
                            text_sect = Some((s_addr, s_size));
                        } else if sect_name.starts_with(b"__const\0") {
                            const_sect = Some((s_addr, s_size));
                        }
                    }
                }
                0x8000_0028 => saw_main = true,
                0xE => saw_dylinker = true,
                0xD => {
                    let name_off = usize::try_from(bytes::get32(&dylib_a, at + 8)).expect("LC_ID_DYLIB name off");
                    let tail = &dylib_a[at + name_off..at + cmdsize];
                    let nul = tail.iter().position(|&b| b == 0).expect("NUL in LC_ID_DYLIB");
                    id_dylib = Some(&tail[..nul]);
                }
                0xC => {
                    let name_off = usize::try_from(bytes::get32(&dylib_a, at + 8)).expect("LC_LOAD_DYLIB name off");
                    let tail = &dylib_a[at + name_off..at + cmdsize];
                    let nul = tail.iter().position(|&b| b == 0).expect("NUL in LC_LOAD_DYLIB");
                    if &tail[..nul] == b"/usr/lib/libSystem.B.dylib" {
                        saw_libsystem = true;
                    }
                }
                0x8000_0033 => {
                    let off = usize::try_from(bytes::get32(&dylib_a, at + 8)).expect("trie off");
                    let size = usize::try_from(bytes::get32(&dylib_a, at + 12)).expect("trie size");
                    exports_trie = Some((off, size));
                }
                0x2 => {
                    let symoff = usize::try_from(bytes::get32(&dylib_a, at + 8)).expect("symoff");
                    let nsyms = bytes::get32(&dylib_a, at + 12);
                    let stroff = usize::try_from(bytes::get32(&dylib_a, at + 16)).expect("stroff");
                    let strsize = usize::try_from(bytes::get32(&dylib_a, at + 20)).expect("strsize");
                    symtab = Some((symoff, nsyms, stroff, strsize));
                }
                0xB => {
                    let iextdef = bytes::get32(&dylib_a, at + 16);
                    let nextdef = bytes::get32(&dylib_a, at + 20);
                    dysymtab_extdef = Some((iextdef, nextdef));
                }
                0x1D => {
                    let off = usize::try_from(bytes::get32(&dylib_a, at + 8)).expect("sig off");
                    let size = usize::try_from(bytes::get32(&dylib_a, at + 12)).expect("sig size");
                    signature = Some((off, size));
                }
                _ => {}
            }
            at += cmdsize;
        }
        assert!(!saw_pagezero, "MH_DYLIB must NOT have __PAGEZERO");
        assert!(!saw_main, "MH_DYLIB must NOT have LC_MAIN");
        assert!(!saw_dylinker, "MH_DYLIB must NOT have LC_LOAD_DYLINKER");
        let (text_vmaddr, text_filesize) = text_vm.expect("__TEXT segment present");
        assert_eq!(text_vmaddr, 0, "MH_DYLIB __TEXT must start at vmaddr 0");
        assert_eq!(id_dylib, Some(install_name.as_bytes()), "LC_ID_DYLIB must match install_name");
        assert!(saw_libsystem, "MH_DYLIB must load libSystem.B.dylib");

        let (text_start, text_len) = text_sect.expect("__TEXT,__text present");
        let (const_start, const_len) = const_sect.expect("__DATA_CONST,__const present");
        let (trie_off, trie_len) = exports_trie.expect("LC_DYLD_EXPORTS_TRIE present");
        let trie_bytes = &dylib_a[trie_off..trie_off + trie_len];
        let (fn_flags, fn_addr) = lookup_macho_export_trie(trie_bytes, b"_blaze_proc_macro_expand")
            .expect("export trie must contain _blaze_proc_macro_expand");
        assert_eq!(fn_flags, 0);
        assert!(fn_addr >= text_start && fn_addr < text_start + text_len, "exported fn must point inside __text");
        let (st_flags, st_addr) = lookup_macho_export_trie(trie_bytes, b"___rustc_proc_macro_decls_blaze__")
            .expect("export trie must contain ___rustc_proc_macro_decls_blaze__");
        assert_eq!(st_flags, 0);
        assert!(st_addr >= const_start && st_addr < const_start + const_len, "exported static must point inside __const");

        // Verify LC_SYMTAB / LC_DYSYMTAB external defined symbols match the export trie.
        assert_eq!(dysymtab_extdef, Some((0, 2)), "two external defined symbols in LC_DYSYMTAB");
        let (symoff, nsyms, stroff, strsize) = symtab.expect("LC_SYMTAB present");
        assert_eq!(nsyms, 2);
        for k in 0..2usize {
            let entry_at = symoff + k * 16;
            let strx = usize::try_from(bytes::get32(&dylib_a, entry_at)).expect("n_strx");
            let n_type = dylib_a[entry_at + 4];
            let n_sect = dylib_a[entry_at + 5];
            let n_value = bytes::get64(&dylib_a, entry_at + 8);
            assert_eq!(n_type, 0x0F, "N_SECT | N_EXT");
            assert!(n_sect >= 1, "valid 1-based n_sect");
            let name_tail = &dylib_a[stroff + strx..stroff + strsize];
            let nul = name_tail.iter().position(|&b| b == 0).expect("strtab NUL");
            match &name_tail[..nul] {
                b"_blaze_proc_macro_expand" => assert_eq!(n_value, fn_addr),
                b"___rustc_proc_macro_decls_blaze__" => assert_eq!(n_value, st_addr),
                other => panic!("unexpected external symbol in dylib symtab: {other:?}"),
            }
        }

        // Verify ad-hoc LC_CODE_SIGNATURE (is_main = false, every 4 KiB page SHA-256 valid).
        let (sig_off, sig_len) = signature.expect("LC_CODE_SIGNATURE present");
        assert_eq!(sig_off % 16, 0);
        assert_eq!(sig_off + sig_len, dylib_a.len());
        let sig_blob = &dylib_a[sig_off..];
        assert_eq!(bytes::get_be32(sig_blob, 0), sign::SUPER_BLOB);
        let cd_off = usize::try_from(bytes::get_be32(sig_blob, 16)).expect("cd_off");
        let cd = &sig_blob[cd_off..];
        assert_eq!(bytes::get_be32(cd, 0), sign::CODE_DIRECTORY);
        assert_eq!(bytes::get_be32(cd, 8), sign::VERSION);
        let hash_off = usize::try_from(bytes::get_be32(cd, 16)).expect("hashOffset");
        let n_slots = usize::try_from(bytes::get_be32(cd, 28)).expect("nCodeSlots");
        let code_limit = usize::try_from(bytes::get_be32(cd, 32)).expect("codeLimit");
        assert_eq!(code_limit, sig_off);
        assert_eq!(bytes::get_be64(cd, 72), text_filesize, "execSegLimit equals __TEXT filesize");
        assert_eq!(bytes::get_be64(cd, 80), 0, "MH_DYLIB execSegFlags must be 0 (not CS_EXECSEG_MAIN_BINARY)");
        assert_eq!(n_slots, sig_off / sign::PAGE + usize::from(sig_off % sign::PAGE != 0));
        for page in 0..n_slots {
            let from = page * sign::PAGE;
            let to = (from + sign::PAGE).min(sig_off);
            let want = blaze_sha256::digest(&dylib_a[from..to]);
            let slot_at = hash_off + page * sign::HASH;
            assert_eq!(&cd[slot_at..slot_at + sign::HASH], &want[..], "page {page} SHA-256 mismatch");
        }

        // --- Linux arm64 ELF ET_DYN `.so` ---
        let soname = "libblaze_pm.so";
        let mut so_a = guard_bytes(CapVec::new());
        let mut so_b = guard_bytes(CapVec::new());
        export_records_dylib(&prog, Platform::LinuxArm64, &exported_syms, soname, &mut so_a)
            .expect("Linux export_records_dylib must succeed");
        export_records_dylib(&prog, Platform::LinuxArm64, &exported_syms, soname, &mut so_b)
            .expect("Linux export_records_dylib repeat must succeed");
        assert_eq!(so_a.as_slice(), so_b.as_slice(), "Linux export_dylib must be byte-deterministic");
        assert_eq!(read_producer(&so_a), Some(custom_producer), "ELF .so carries exact .comment stamp");

        assert_eq!(&so_a[..4], b"\x7FELF");
        assert_eq!(bytes::get16(&so_a, 16), 3, "e_type must be ET_DYN (3)");
        assert_eq!(bytes::get16(&so_a, 18), 183, "e_machine must be EM_AARCH64");
        assert_eq!(bytes::get64(&so_a, 24), 0, "ET_DYN shared library e_entry must be 0");
        let phoff = usize::try_from(bytes::get64(&so_a, 32)).expect("e_phoff");
        let phnum = usize::from(bytes::get16(&so_a, 56));
        let mut saw_interp = false;
        let mut dyn_off: Option<(usize, usize)> = None;
        let mut loads = CapVec::new();
        for k in 0..phnum {
            let p = phoff + k * 56;
            let p_type = bytes::get32(&so_a, p);
            let p_offset = bytes::get64(&so_a, p + 8);
            let p_vaddr = bytes::get64(&so_a, p + 16);
            let p_filesz = bytes::get64(&so_a, p + 32);
            match p_type {
                1 => loads.push((p_offset, p_vaddr, p_filesz)),
                2 => dyn_off = Some((usize::try_from(p_offset).expect("dyn off"), usize::try_from(p_filesz).expect("dyn sz"))),
                3 => saw_interp = true,
                _ => {}
            }
        }
        assert!(!saw_interp, "ELF .so must NOT have PT_INTERP");
        let vaddr_to_off = |va: u64| -> usize {
            for &(off, lva, filesz) in loads.iter() {
                if va >= lva && va < lva + filesz {
                    return usize::try_from(off + (va - lva)).expect("vaddr_to_off");
                }
            }
            panic!("vaddr {va:#x} not inside any PT_LOAD");
        };
        let (dyn_at, dyn_sz) = dyn_off.expect("PT_DYNAMIC present");
        let (mut dt_soname, mut dt_hash, mut dt_symtab, mut dt_strtab, mut dt_strsz, mut dt_flags_1) =
            (None, None, None, None, None, None);
        for k in 0..(dyn_sz / 16) {
            let tag = bytes::get64(&so_a, dyn_at + k * 16);
            let val = bytes::get64(&so_a, dyn_at + k * 16 + 8);
            match tag {
                0 => break,
                4 => dt_hash = Some(val),
                5 => dt_strtab = Some(val),
                6 => dt_symtab = Some(val),
                10 => dt_strsz = Some(val),
                14 => dt_soname = Some(val),
                0x6FFF_FFFB => dt_flags_1 = Some(val),
                _ => {}
            }
        }
        let flags_1 = dt_flags_1.expect("DT_FLAGS_1 present");
        assert_eq!(flags_1 & 0x0800_0000, 0, "ELF .so must NOT set DF_1_PIE (glibc dlopen refuses DF_1_PIE)");
        assert_eq!(flags_1 & 0x1, 0x1, "DF_1_NOW set");
        let strtab_off = vaddr_to_off(dt_strtab.expect("DT_STRTAB"));
        let strtab_len = usize::try_from(dt_strsz.expect("DT_STRSZ")).expect("DT_STRSZ");
        let soname_off = usize::try_from(dt_soname.expect("DT_SONAME")).expect("DT_SONAME");
        let soname_tail = &so_a[strtab_off + soname_off..strtab_off + strtab_len];
        let soname_nul = soname_tail.iter().position(|&b| b == 0).expect("soname NUL");
        assert_eq!(&soname_tail[..soname_nul], soname.as_bytes());
        let hash_off = vaddr_to_off(dt_hash.expect("DT_HASH"));
        let dynsym_off = vaddr_to_off(dt_symtab.expect("DT_SYMTAB"));

        let (fn_info, fn_shndx, fn_val) =
            lookup_elf_sysv_hash(&so_a, hash_off, dynsym_off, strtab_off, strtab_len, b"blaze_proc_macro_expand")
                .expect("DT_HASH must resolve blaze_proc_macro_expand");
        assert_eq!(fn_info, (1 << 4) | 2, "STB_GLOBAL | STT_FUNC");
        assert_ne!(fn_shndx, 0, "defined symbol must have non-zero st_shndx");
        assert!(fn_val > 0);
        let (st_info, st_shndx, st_val) =
            lookup_elf_sysv_hash(&so_a, hash_off, dynsym_off, strtab_off, strtab_len, b"__rustc_proc_macro_decls_blaze__")
                .expect("DT_HASH must resolve __rustc_proc_macro_decls_blaze__");
        assert_eq!(st_info, (1 << 4) | 1, "STB_GLOBAL | STT_OBJECT");
        assert_ne!(st_shndx, 0, "defined static symbol must have non-zero st_shndx");
        assert!(st_val > 0);

        // --- Error cases ---
        let mut err_out = guard_bytes(CapVec::new());
        let missing_sym = sym("does_not_exist");
        assert_eq!(
            export_records_dylib(
                &RecordsProgramIn { bootstrap_init: Some(missing_sym), ..prog },
                Platform::LinuxArm64,
                &exported_syms,
                soname,
                &mut err_out,
            ),
            Err(ExportError::BootstrapInitNotPlaced { symbol: missing_sym })
        );
        assert_eq!(
            export_records_dylib(&prog, Platform::MacosArm64, &[("missing", missing_sym)], install_name, &mut err_out),
            Err(ExportError::ExportNotPlaced { symbol: missing_sym })
        );
        assert_eq!(
            export_records_dylib(&prog, Platform::MacosArm64, &[("dup", expand_sym), ("dup", decls_sym)], install_name, &mut err_out),
            Err(ExportError::InvalidExportName { what: "duplicate dylib exported symbol name" })
        );
        assert_eq!(
            export_records_dylib(&prog, Platform::MacosArm64, &exported_syms, "", &mut err_out),
            Err(ExportError::InvalidExportName { what: "dylib install_name" })
        );
        assert_eq!(
            export_records_dylib(
                &RecordsProgramIn { producer: Some("bad\0stamp"), ..prog },
                Platform::MacosArm64,
                &exported_syms,
                install_name,
                &mut err_out,
            ),
            Err(ExportError::InvalidExportName { what: "producer string" })
        );

        // Default producer when `producer: None` is `DEFAULT_PRODUCER`.
        let default_prog = RecordsProgramIn { producer: None, ..prog };
        export_records_dylib(&default_prog, Platform::MacosArm64, &exported_syms, install_name, &mut dylib_a).expect("default producer dylib");
        assert_eq!(read_producer(&dylib_a), Some(DEFAULT_PRODUCER));
        loads.free();
    }
}

/// Compiler provenance stamp round-trips cleanly through `read_producer` on both Mach-O and ELF
/// executables (default and custom) and remains 100% byte-deterministic.
#[test]
fn producer_stamp_roundtrips_for_macho_and_elf_executables() {
    use crate::{DEFAULT_PRODUCER, read_producer};

    let alloc = blaze_own::testing::heap().alloc();
    let main_rec = rec(&[MOV_W0_42, RET], &[], &[]);
    let second_rec = rec(&[RET], &[], &[]);
    let fs = functions(main_rec.as_slice(), second_rec.as_slice());
    let custom = "blaze 0.0.0 (nightly-2026-10-27) tier=optimized";

    for platform in [Platform::MacosArm64, Platform::LinuxArm64] {
        let mut def1 = guard_bytes(CapVec::new());
        let mut def2 = guard_bytes(CapVec::new());
        let prog_def = program(&fs, &[], None);
        with alloc = alloc { export_records(&prog_def, platform, &mut def1) }.expect("default producer export");
        with alloc = alloc { export_records(&prog_def, platform, &mut def2) }.expect("default producer export repeat");
        assert_eq!(def1.as_slice(), def2.as_slice(), "default producer must be deterministic on {platform:?}");
        assert_eq!(read_producer(&def1), Some(DEFAULT_PRODUCER));

        let mut cust1 = guard_bytes(CapVec::new());
        let mut cust2 = guard_bytes(CapVec::new());
        let prog_cust = RecordsProgramIn { producer: Some(custom), ..prog_def };
        with alloc = alloc { export_records(&prog_cust, platform, &mut cust1) }.expect("custom producer export");
        with alloc = alloc { export_records(&prog_cust, platform, &mut cust2) }.expect("custom producer export repeat");
        assert_eq!(cust1.as_slice(), cust2.as_slice(), "custom producer must be deterministic on {platform:?}");
        assert_eq!(read_producer(&cust1), Some(custom));
        match platform {
            Platform::MacosArm64 => {
                check::macho(&def1).expect("Mach-O default producer passes check::macho");
                check::macho(&cust1).expect("Mach-O custom producer passes check::macho");
            }
            Platform::LinuxArm64 | Platform::LinuxX86_64 => {
                check::elf(&def1).expect("ELF default producer passes check::elf");
                check::elf(&cust1).expect("ELF custom producer passes check::elf");
            }
            Platform::WindowsX86_64 | Platform::WindowsArm64 => {
                crate::pe::verify_pe32plus(&def1).expect("PE32+ default producer passes verify_pe32plus");
                crate::pe::verify_pe32plus(&cust1).expect("PE32+ custom producer passes verify_pe32plus");
            }
        }
    }
    assert_eq!(read_producer(b"not a binary"), None);
}

#[test]
fn slot_table_encode_decode_roundtrip_and_corruption_rejection() {
    use crate::{SLOT_TABLE_MAGIC, SlotTable, SlotTableCodecError, export_records_with_slots};

    let alloc = blaze_own::testing::heap().alloc();
    let ro_sym = sym("slot_codec_ro");
    let ro_bytes = [0x11u8; 32];
    let data_items = [Data {
        target: Target { space: Space::Static, symbol: ro_sym },
        bytes: &ro_bytes,
        align: 8,
        words: &[],
        outside: &[],
        place: DataPlace::ReadOnly,
    }];
    let main_rec = rec(
        &[STP, MOV_FP, ADRP_X0, LDR_X0, ADRP_X16, LDR_X16, BLR_X16, ADRP_X16, LDR_X16, BLR_X16, LDP, RET],
        &[
            (8, Target { space: Space::Static, symbol: ro_sym }),
            (16, func("helper")),
        ],
        &[(28, "puts")],
    );
    let helper_rec = rec(&[MOV_W0_42, RET], &[], &[]);
    let fns = [
        RecordFunction { symbol: sym("main"), record: read_v2(main_rec.as_slice()), tier: Tier::Fast },
        RecordFunction { symbol: sym("helper"), record: read_v2(helper_rec.as_slice()), tier: Tier::Optimized },
    ];
    let sym_names = [(sym("main"), "slot_codec::main"), (sym("helper"), "slot_codec::helper")];
    let prog = RecordsProgramIn {
        name: "slot-codec",
        functions: &fns,
        data: &data_items,
        entry: Entry::CMain { main: sym("main") },
        panic: Panic::Unwind,
        personality: None,
        tls: None,
        profile: None,
        natives: None,
        exports: &[],
        inits: &[],
        bootstrap_init: None,
        symbol_names: &sym_names,
        producer: None,
    };

    let mut bin = guard_bytes(CapVec::new());
    let (_, maybe_slots) = with alloc = alloc { export_records_with_slots(&prog, Platform::MacosArm64, &mut bin) }.expect("Mach-O export_records_with_slots");
    let slots = maybe_slots.expect("macOS export must return SlotTable");
    assert!(slots.has_full_meta());

    let encoded = guard_bytes(with alloc = alloc { slots.encode().expect("BLZSLT01 encode") });
    assert_eq!(encoded.get(..8), Some(SLOT_TABLE_MAGIC.as_slice()));

    let decoded = SlotTable::decode(encoded.as_slice(), alloc).expect("BLZSLT01 decode");
    assert_eq!(decoded, slots, "decoded SlotTable must equal original");
    let reencoded = guard_bytes(with alloc = alloc { decoded.encode().expect("BLZSLT01 re-encode") });
    assert_eq!(reencoded.as_slice(), encoded.as_slice(), "BLZSLT01 encoding must be deterministic");

    // 1. Empty / short buffer -> Truncated.
    assert!(matches!(SlotTable::decode(&[], alloc), Err(SlotTableCodecError::Truncated { .. })));
    assert!(matches!(SlotTable::decode(b"BLZ", alloc), Err(SlotTableCodecError::Truncated { .. })));
    assert!(matches!(
        SlotTable::decode(SLOT_TABLE_MAGIC.as_slice(), alloc),
        Err(SlotTableCodecError::Truncated { .. })
    ));

    // 2. Bad magic -> BadMagic.
    let append = |bytes: &[u8], tail: &[u8]| with alloc = alloc {
        let mut buf = LinearGuard::new(CapVec::with_capacity(bytes.len() + tail.len()), move |v| v.drop_with(alloc));
        buf.extend_from_slice(bytes);
        buf.extend_from_slice(tail);
        buf
    };
    let mut bad_magic = append(&encoded, &[]);
    bad_magic[0] = b'X';
    assert_eq!(SlotTable::decode(bad_magic.as_slice(), alloc), Err(SlotTableCodecError::BadMagic));

    // 3. Single flipped payload byte -> ChecksumMismatch.
    let mut flipped = append(&encoded, &[]);
    flipped[20] ^= 0x01;
    assert_eq!(SlotTable::decode(flipped.as_slice(), alloc), Err(SlotTableCodecError::ChecksumMismatch));

    // 4. Truncated payload -> ChecksumMismatch (or Truncated when below header+checksum).
    let truncated_mid = &encoded[..encoded.len() - 1];
    assert!(SlotTable::decode(truncated_mid, alloc).is_err());

    // 5. Trailing byte appended without checksum update -> ChecksumMismatch.
    let trailing_raw = append(&encoded, &[0xAA]);
    assert_eq!(SlotTable::decode(trailing_raw.as_slice(), alloc), Err(SlotTableCodecError::ChecksumMismatch));

    // Helper to resign a mutated BLZSLT01 payload so structural checks (version, flags, trailing) are tested.
    let resign = |payload: &[u8]| {
        let sum = blaze_ids::Hasher::new("blaze-export slot table blzslt01").update(payload).finish().0;
        append(payload, &sum)
    };

    let base_payload = &encoded[..encoded.len() - 32];

    // 6. Trailing bytes with valid checksum -> TrailingBytes.
    let payload_extra = append(base_payload, &[1, 2, 3, 4]);
    let resigned_extra = resign(payload_extra.as_slice());
    assert_eq!(
        SlotTable::decode(resigned_extra.as_slice(), alloc),
        Err(SlotTableCodecError::TrailingBytes { extra: 4 })
    );

    // 7. Unsupported version -> UnsupportedVersion.
    let mut payload_ver = append(base_payload, &[]);
    payload_ver[8..12].copy_from_slice(&99u32.to_le_bytes());
    let resigned_ver = resign(payload_ver.as_slice());
    assert_eq!(
        SlotTable::decode(resigned_ver.as_slice(), alloc),
        Err(SlotTableCodecError::UnsupportedVersion { version: 99 })
    );

    // 8. Unknown header flag bits -> InvalidFlags.
    let mut payload_flags = append(base_payload, &[]);
    payload_flags[12..16].copy_from_slice(&0x80u32.to_le_bytes());
    let resigned_flags = resign(payload_flags.as_slice());
    assert_eq!(
        SlotTable::decode(resigned_flags.as_slice(), alloc),
        Err(SlotTableCodecError::InvalidFlags { what: "header", value: 0x80 })
    );

    // 9. Truncated table bytes with valid checksum -> Truncated.
    let resigned_short = resign(&base_payload[..base_payload.len() - 8]);
    assert!(matches!(
        SlotTable::decode(resigned_short.as_slice(), alloc),
        Err(SlotTableCodecError::Truncated { .. })
    ));
}

#[test]
fn export_par_macho_delta_patches_in_place_resigns_touched_pages_and_refuses_overflow() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let main_sym = sym("delta_live_main");
        let callee_sym = sym("delta_live_callee");
        let folded_a = sym("delta_folded_a");
        let folded_b = sym("delta_folded_b");
        let ro_sym = sym("delta_live_ro");
        let ro_target = Target { space: Space::Static, symbol: ro_sym };

        let num_fns = 160usize;
        let target_idx = 80usize;
        let mut syms = CapVec::with_capacity(num_fns + 2);
        let mut base_recs = CapVec::with_capacity(num_fns + 2);
        let mut name_buf = FixedString::<64>::new();

        for idx in 0..num_fns {
            let s = if idx == 0 {
                main_sym
            } else if idx == 1 {
                callee_sym
            } else {
                name_buf.clear();
                assert_eq!(write!(name_buf, "delta_live_fn_{idx}"), Ok(()));
                sym(name_buf.as_str())
            };
            syms.push(s);
            let call = if idx == 0 || idx == target_idx { Some(callee_sym) } else { None };
            let load = if idx == target_idx { Some(ro_target) } else { None };
            let ext = if idx == 0 || idx == target_idx { Some("puts") } else { None };
            base_recs.push(make_delta_fn(
                u16::try_from(idx + 1).unwrap(),
                36,
                call,
                load,
                ext,
                Frame::PLAIN,
            ));
        }
        // Add two identical functions so layout folds them onto a shared slot (`shared_slot == true`).
        syms.push(folded_a);
        base_recs.push(make_delta_fn(0x7777, 16, None, None, None, Frame::PLAIN));
        syms.push(folded_b);
        base_recs.push(make_delta_fn(0x7777, 16, None, None, None, Frame::PLAIN));

        let ro_bytes = [0x42u8; 64];
        let data_items = [Data {
            target: ro_target,
            bytes: &ro_bytes,
            align: 8,
            words: &[],
            outside: &[],
            place: DataPlace::ReadOnly,
        }];

        let base_fns = build_funcs(syms.as_slice(), base_recs.as_slice());
        let base_prog = RecordsProgramIn {
            name: "delta-live",
            functions: base_fns.as_slice(),
            data: &data_items,
            entry: Entry::CMain { main: main_sym },
            panic: Panic::Unwind,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };

        let mut base_bin = guard_bytes(CapVec::new());
        let (_, maybe_slots) = export_records_with_slots(&base_prog, Platform::MacosArm64, &mut base_bin).expect("full Mach-O export");
        let base_facts = check::macho(&base_bin).expect("baseline Mach-O passes full verification");
        assert!(base_facts.pages >= 10, "expected >= 10 4 KiB pages, got {}", base_facts.pages);

        // Round-trip SlotTable through canonical BLZSLT01 bytes before delta patching.
        let encoded_slots = guard_bytes(maybe_slots.expect("macOS SlotTable").encode().expect("encode BLZSLT01"));
        let decoded_slots = SlotTable::decode(encoded_slots.as_slice(), alloc).expect("decode BLZSLT01");
        let target_sym = syms[target_idx];

        // 1. Mutate 1 function body (same size, different immediate) and run `export_records_par_macho_delta`.
        let edited_rec = make_delta_fn(0xBEEF, 36, Some(callee_sym), Some(ro_target), Some("puts"), Frame::PLAIN);
        let edited_view = read_v2(edited_rec.as_slice());
        let runner = ThreadExportRunner::new_forced(4);
        let delta_res = export_records_par_macho_delta(
            base_bin.as_slice(),
            &decoded_slots,
            &[(target_sym, edited_view)],
            &runner,
        )
        .expect("export_records_par_macho_delta should not error");

        let (patched_bytes, updated_slots) = match delta_res {
            DeltaResult::Patched { bytes, updated_slots, touched_pages } => {
                assert!(
                    touched_pages >= 1 && touched_pages <= 3,
                    "expected only touched text page(s) + UUID page re-signed, got {touched_pages} of {}",
                    base_facts.pages
                );
                (guard_bytes(bytes), updated_slots)
            }
            DeltaResult::RequiresFullLink(refusal) => panic!("unexpected RequiresFullLink on same-size edit: {refusal}"),
        };

        check::macho(patched_bytes.as_slice()).expect("delta-patched Mach-O must pass full check::macho + SHA-256 verification");

        // Verify BIT-FOR-BIT match with a fresh full `export_records` of the edited program.
        let mut edited_recs = CapVec::with_capacity(base_recs.len());
        for (i, b) in base_recs.iter().enumerate() {
            let bytes = if i == target_idx { edited_rec.as_slice() } else { b.as_slice() };
            edited_recs.push(CapVec::from_slice(bytes));
        }
        let edited_fns = build_funcs(syms.as_slice(), edited_recs.as_slice());
        let edited_prog = RecordsProgramIn { functions: edited_fns.as_slice(), ..base_prog };
        let mut full_bin = guard_bytes(CapVec::new());
        let full_exp = export_records(&edited_prog, Platform::MacosArm64, &mut full_bin).expect("full edited export");
        assert_eq!(
            patched_bytes.as_slice(),
            full_bin.as_slice(),
            "delta-patched Mach-O must be bit-for-bit identical to a fresh full export"
        );
        let delta_exp = summarize_records_macho_delta(&edited_prog, &updated_slots, patched_bytes.as_slice()).expect("summarize_records_macho_delta");
        assert_eq!(delta_exp, full_exp, "summarize_records_macho_delta must match full Exported metadata");

        // 2. Chained second delta patch: shrink the same function body and verify NOP padding + re-signing.
        let shrunk_rec = make_delta_fn(0xCAFE, 20, Some(callee_sym), Some(ro_target), Some("puts"), Frame::PLAIN);
        let shrunk_view = read_v2(shrunk_rec.as_slice());
        let updated_enc = guard_bytes(updated_slots.encode().expect("encode updated BLZSLT01"));
        let updated_dec = SlotTable::decode(updated_enc.as_slice(), alloc).expect("decode updated BLZSLT01");
        let shrunk_res = export_records_macho_delta(
            patched_bytes.as_slice(),
            &updated_dec,
            &[(target_sym, shrunk_view)],
        )
        .expect("shrunk delta patch");
        let (shrunk_bytes, shrunk_slots) = match shrunk_res {
            DeltaResult::Patched { bytes, updated_slots, touched_pages } => {
                assert!(touched_pages >= 1 && touched_pages <= 3);
                (guard_bytes(bytes), updated_slots)
            }
            DeltaResult::RequiresFullLink(refusal) => panic!("unexpected RequiresFullLink on shrunk edit: {refusal}"),
        };
        check::macho(shrunk_bytes.as_slice()).expect("shrunk delta-patched Mach-O must pass check::macho");
        let orig_slot = decoded_slots.slot_of(target_sym).unwrap();
        let shrunk_slot = shrunk_slots.slot_of(target_sym).unwrap();
        assert!(shrunk_slot.code_len < orig_slot.code_len);
        let slot_off = usize::try_from(shrunk_slot.at).unwrap();
        let new_len = usize::try_from(shrunk_slot.code_len).unwrap();
        let old_len = usize::try_from(orig_slot.code_len).unwrap();
        // Third instruction at offset 8 must be `mov w0, #0xCAFE`.
        assert_eq!(read32(&shrunk_bytes, shrunk_slot.at + 8), 0x5280_0000u32 | (0xCAFEu32 << 5));
        // Trailing bytes `[new_len..old_len)` must be padded with ARM64 `NOP`.
        for chunk in shrunk_bytes[slot_off + new_len..slot_off + old_len].chunks_exact(4) {
            assert_eq!(chunk, &NOP.to_le_bytes());
        }

        // 3. Explicit `DeltaResult::RequiresFullLink` refusal tests (Rule 3).
        let refusal = |result: DeltaResult<'_>| match result {
            DeltaResult::RequiresFullLink(reason) => reason,
            DeltaResult::Patched { bytes, .. } => {
                bytes.drop_with(alloc);
                panic!("unexpected successful delta patch");
            }
        };
        // 3a. Function outgrows its padded slot -> SlotOverflow.
        let overflow_rec = make_delta_fn(0xDEAD, 90, Some(callee_sym), Some(ro_target), Some("puts"), Frame::PLAIN);
        let overflow_view = read_v2(overflow_rec.as_slice());
        let overflow_res = export_records_macho_delta(
            base_bin.as_slice(),
            &decoded_slots,
            &[(target_sym, overflow_view)],
        )
        .expect("overflow check");
        assert!(matches!(
            refusal(overflow_res),
            DeltaRefusal::SlotOverflow { symbol, need, have }
                if symbol == target_sym && need > have
        ));

        // 3b. Unknown function symbol -> FunctionNotInSlots.
        let brand_new = sym("delta_brand_new_fn");
        let unknown_res = export_records_macho_delta(
            base_bin.as_slice(),
            &decoded_slots,
            &[(brand_new, shrunk_view)],
        )
        .expect("unknown fn check");
        assert!(matches!(
            refusal(unknown_res),
            DeltaRefusal::FunctionNotInSlots { symbol } if symbol == brand_new
        ));

        // 3c. New C import not in baseline GOT -> ImportsChanged.
        let new_imp_rec = make_delta_fn(0x1111, 20, Some(callee_sym), Some(ro_target), Some("malloc"), Frame::PLAIN);
        let new_imp_view = read_v2(new_imp_rec.as_slice());
        let new_imp_res = export_records_macho_delta(
            base_bin.as_slice(),
            &decoded_slots,
            &[(target_sym, new_imp_view)],
        )
        .expect("new import check");
        assert!(matches!(
            refusal(new_imp_res),
            DeltaRefusal::ImportsChanged { .. }
        ));

        // 3d. Unknown static datum target -> DataLayoutChanged.
        let missing_ro = Target { space: Space::Static, symbol: sym("delta_missing_ro") };
        let new_data_rec = make_delta_fn(0x2222, 20, Some(callee_sym), Some(missing_ro), Some("puts"), Frame::PLAIN);
        let new_data_view = read_v2(new_data_rec.as_slice());
        let new_data_res = export_records_macho_delta(
            base_bin.as_slice(),
            &decoded_slots,
            &[(target_sym, new_data_view)],
        )
        .expect("new data check");
        assert!(matches!(
            refusal(new_data_res),
            DeltaRefusal::DataLayoutChanged { target } if target == missing_ro
        ));

        // 3e. Unwind frame changed -> UnwindChanged.
        let diff_unwind_rec = make_delta_fn(
            0x3333,
            20,
            Some(callee_sym),
            Some(ro_target),
            Some("puts"),
            Frame { x_pairs: 0b00001, d_pairs: 0 },
        );
        let diff_unwind_view = read_v2(diff_unwind_rec.as_slice());
        let diff_unwind_res = export_records_macho_delta(
            base_bin.as_slice(),
            &decoded_slots,
            &[(target_sym, diff_unwind_view)],
        )
        .expect("diff unwind check");
        assert!(matches!(
            refusal(diff_unwind_res),
            DeltaRefusal::UnwindChanged { symbol } if symbol == target_sym
        ));

        // 3f. Folded twin function edited -> FoldedSlotShared.
        let folded_edit = make_delta_fn(0x8888, 16, None, None, None, Frame::PLAIN);
        let folded_view = read_v2(folded_edit.as_slice());
        let folded_res = export_records_macho_delta(
            base_bin.as_slice(),
            &decoded_slots,
            &[(folded_a, folded_view)],
        )
        .expect("folded twin check");
        assert!(matches!(
            refusal(folded_res),
            DeltaRefusal::FoldedSlotShared { symbol } if symbol == folded_a
        ));

        // 3g. Mismatched Mach-O binary UUID (stale binary vs updated slots) -> MachoPatchRefused.
        let stale_res = export_records_macho_delta(
            base_bin.as_slice(),
            &updated_dec,
            &[(target_sym, shrunk_view)],
        )
        .expect("stale binary check");
        assert!(matches!(
            refusal(stale_res),
            DeltaRefusal::MachoPatchRefused(_)
        ));
        edited_fns.free();
        edited_recs.drop_with_alloc_elems(alloc);
        base_fns.free();
        base_recs.drop_with_alloc_elems(alloc);
        edited_rec.free();
        shrunk_rec.free();
        overflow_rec.free();
        new_imp_rec.free();
        new_data_rec.free();
        diff_unwind_rec.free();
        folded_edit.free();
        syms.free();
    }
}

#[test]
#[cfg(feature = "native")]
fn merge_elf_preserves_dso_handle_at_vaddr_zero_for_shifted_nonshared_stubs() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let Ok(Source::Linked(libc_so)) = source(NativePlatform::LinuxArm64, Library { kind: LibraryKind::Dylib, name: "c" }) else {
            panic!("c resolves on Linux");
        };
        // Include one real object whose `.text` starts at `0x10000` (`Layout::LINUX_ARM64.header_reserve`)
        // and whose `.data` holds an `Abs64` relocation `text_sym - 0x10000`, which evaluates to
        // untagged image-relative `0` (`FixTo::Rebase { address: 0, high8: 0 }`) — distinct from
        // `Cell::DsoHandle`'s `FixTo::DsoHandle`!
        let mut sections = CapVec::new();
        sections.push(Section { segment: b"", name: b".text", kind: SectionKind::Code, align_log2: 2, size: 4, bytes: &RET_BYTES, relocs: 0..0 });
        sections.push(Section { segment: b"", name: b".data", kind: SectionKind::Data, align_log2: 3, size: 8, bytes: &ZERO_BYTES, relocs: 0..1 });
        let mut symbols = CapVec::new();
        symbols.push(ObjSym { name: b"text_sym", def: Def::In { section: 0, offset: 0 }, bind: Bind::Global, hidden: false });
        let mut relocs = CapVec::new();
        relocs.push(ObjectReloc {
            section: 1,
            offset: 0,
            kind: ObjectRelocKind::Abs64,
            to: RelocTo::Symbol(0),
            addend: -i64::try_from(NativeLayout::LINUX_ARM64.header_reserve).expect("header reserve"),
        });
        let obj = Object {
            sections,
            symbols,
            relocs,
            groups: CapVec::new(),
            unwind: CapVec::new(),
        };
        let mut objects = CapVec::new();
        objects.push(Pulled { input: 0, member: u32::MAX, name: b"zero_rebase.o", object: obj });
        let inputs = [Input { from: Origin { package: "t@0.1.0", file: "zero_rebase.o" }, bytes: &[], kind: InputKind::Object }];

        let mut imports = CapVec::new();
        imports.push(b"__cxa_atexit".as_slice());
        imports.push(b"__register_atfork".as_slice());
        let mut names = CapVec::new();
        names.push((b"__cxa_atexit".as_slice(), Resolution::Import { index: 0, weak: false }));
        names.push((b"__register_atfork".as_slice(), Resolution::Import { index: 1, weak: false }));
        names.push((b"atexit".as_slice(), Resolution::Nonshared { stub: NonsharedStub::Atexit }));
        names.push((b"pthread_atfork".as_slice(), Resolution::Nonshared { stub: NonsharedStub::PthreadAtfork }));
        names.push((b"text_sym".as_slice(), Resolution::Defined { object: 0, symbol: 0 }));
        let mut libraries = CapVec::new();
        libraries.push(libc_so);
        let plan = Plan {
            objects,
            names,
            words: CapVec::new(),
            imports,
            dropped: CapVec::new(),
            libraries,
        };
        let img = LinearGuard::new(lay(&plan, &inputs, NativeLayout::LINUX_ARM64, alloc).expect("lay nonshared stubs"), move |v| v.drop_with(alloc));
        plan.drop_with(alloc);
        // Locate the GOT cell for `Cell::DsoHandle` (`FixTo::DsoHandle`) AND the ordinary zero-valued
        // `FixTo::Rebase { address: 0, high8: 0 }` in `.data`.
        let dso_got_at = img
            .fixups
            .iter()
            .find(|f| matches!(f.to, NativeFixTo::DsoHandle))
            .expect("nonshared stubs must emit FixTo::DsoHandle for __dso_handle")
            .at;
        let zero_rebase_at = img
            .fixups
            .iter()
            .find(|f| matches!(f.to, NativeFixTo::Rebase { address, high8: 0 } if address.get() == 0))
            .expect("text_sym - 0x10000 must emit an ordinary FixTo::Rebase at address 0")
            .at;
        assert_ne!(dso_got_at, zero_rebase_at);

        // Build a real ELF executable via `lay_out` + `merge_elf` + `export_records` so `shift > 0`.
        // Two GOT-loaded outside references at byte offsets 0 and 8 (`atexit`, `__dso_handle`).
        let main_rec = rec(
            &[STP, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, ADRP_X16, LDR_X16, BLR_X16, LDP, RET],
            &[],
            &[(8, "atexit"), (20, "__dso_handle")],
        );
        let main_view = read_v2(main_rec.as_slice());
        let fs = [RecordFunction { symbol: sym("main"), record: main_view, tier: Tier::Fast }];
        let members = [Member { symbol: fs[0].symbol, record: main_view, tier: Some(fs[0].tier) }];
        let prog = RecordsProgramIn {
            name: "elf-nonshared-merge",
            functions: &fs,
            data: &[],
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: Some(&img),
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };
        let laid = lay_out(&members, &[], sym("main"), None, elf::plan(), 0, alloc).expect("layout prog");
        let libs = crate::native_merge::libraries(&img).expect("libs");
        let merged = crate::native_merge::merge_elf(&laid, &img, &[], libs).expect("merge_elf");
        assert!(merged.shift > 0, "native image must be shifted past the Rust program (shift = {})", merged.shift);

        // 1a. `FixTo::DsoHandle` stays at vaddr 0 (the executable's ELF header, matching `elf.rs`'s
        //     `__dso_handle`), NOT `0 + shift`.
        let expected_cell = dso_got_at + merged.shift;
        assert!(
            merged.relative.iter().any(|&(at, target)| at == expected_cell && target == 0),
            "merged __dso_handle GOT cell {expected_cell:#x} must rebase to 0, got {:?}",
            merged.relative.as_slice()
        );
        // 1b. Ordinary `FixTo::Rebase { address: 0, high8: 0 }` moves by `shift` to `0 + shift`!
        let expected_zero_rebase = zero_rebase_at + merged.shift;
        assert!(
            merged.relative.iter().any(|&(at, target)| at == expected_zero_rebase && target == merged.shift),
            "ordinary zero-valued Rebase at {expected_zero_rebase:#x} must shift to {:#x}, got {:?}",
            merged.shift,
            merged.relative.as_slice()
        );

        // 2. Verify the `pthread_atfork` stub's `adrp x3; ldr x3` at its shifted PC resolves to `expected_cell`!
        let atfork_img_at = img.exports.iter().find(|&&(n, _)| n == b"pthread_atfork").expect("pthread_atfork export").1;
        let off = usize::try_from(atfork_img_at - img.file_start).expect("stub offset");
        let adrp = u32::from_le_bytes(merged.bytes[off..off + 4].try_into().expect("adrp"));
        let ldr = u32::from_le_bytes(merged.bytes[off + 4..off + 8].try_into().expect("ldr"));
        let immlo = i64::from((adrp >> 29) & 0x3);
        let immhi = i64::from((adrp >> 5) & 0x7_FFFF);
        let raw_imm = (immhi << 2) | immlo;
        let signed_pages = (raw_imm << 43) >> 43;
        let shifted_pc = atfork_img_at + merged.shift;
        let page = (shifted_pc & !0xFFF).wrapping_add_signed(signed_pages << 12);
        let pageoff = u64::from((ldr >> 10) & 0xFFF) << 3;
        assert_eq!(
            page + pageoff,
            expected_cell,
            "shifted pthread_atfork stub must load __dso_handle from shifted GOT cell {expected_cell:#x}"
        );
        assert_eq!(img.region(Region::Text).expect("Text").len, 4 + 20 + 24);

        // 3. Full ELF export checks cleanly.
        let mut out = guard_bytes(CapVec::new());
        export_records(&prog, Platform::LinuxArm64, &mut out).expect("ELF export with nonshared stubs");
        check::elf(&out).expect("check::elf passes");
        merged.free();
        laid.free();
    }
}

/// Issue #1496: Rust `#[link_section = "..."]` custom sections + linker-synthesized boundary
/// symbols on BOTH ELF (`__start_<sec>` / `__stop_<sec>`) and Mach-O
/// (`\x01section$start$<SEG>$<SEC>` / `\x01section$end$<SEG>$<SEC>`, with/without `\x01` or `_`),
/// including contiguous multi-item placement, empty 0-element distributed slices (`start == end`),
/// byte-exact determinism under shuffled inputs, real section headers, and live execution on macOS.
#[test]
fn linkme_distributed_slice_elf_and_macho_end_to_end() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // Two element functions (`one` returns 10, `two` returns 32) and a third (`three` returns 5).
        let fn_one = rec(&[MOV_W0_10, RET], &[], &[]);
        let fn_two = rec(&[MOV_W0_32, RET], &[], &[]);
        let fn_three = rec(&[MOV_W0_5, RET], &[], &[]);

        // Real arm64 `main() -> i32` that reads `SLICE_BOUNDS` (`[start, end, empty_start, empty_end]`):
        //   stp x29, x30, [sp, #-48]!
        //   mov x29, sp
        //   stp x19, x20, [sp, #16]
        //   str x21, [sp, #32]
        //   adrp x9, SLICE_BOUNDS; ldr x9, [x9, #0]  <-- GotPage21/GotPageOff12 relaxed to `adrp + add`!
        //   ldr x19, [x9, #0]     // cur = start
        //   ldr x20, [x9, #8]     // end = stop
        //   ldr x10, [x9, #16]    // empty_start
        //   ldr x11, [x9, #24]    // empty_end
        //   cmp x10, x11
        //   b.ne fail             // +10 insns (offset +40)
        //   cbz x10, fail         // +9 insns (offset +36)
        //   mov w21, #0           // sum = 0
        // loop:
        //   cmp x19, x20
        //   b.hs done             // +5 insns (offset +20)
        //   ldr x16, [x19], #8    // fn_ptr = *cur++
        //   blr x16               // w0 = fn_ptr()
        //   add w21, w21, w0      // sum += w0
        //   b loop                // -5 insns (offset -20)
        // done:
        //   mov w0, w21
        //   b exit                // +2 insns (offset +8)
        // fail:
        //   mov w0, #99
        // exit:
        //   ldr x21, [sp, #32]
        //   ldp x19, x20, [sp, #16]
        //   ldp x29, x30, [sp], #48
        //   ret
        let main_insns: [u32; 25] = [
            0xA9BD_7BFD, //  0: stp x29, x30, [sp, #-48]!
            0x9100_03FD, //  1: mov x29, sp
            0xA901_53F3, //  2: stp x19, x20, [sp, #16]
            0xF900_13F5, //  3: str x21, [sp, #32]
            0x9000_0009, //  4: adrp x9, #0 (site offset 16)
            0xF940_0129, //  5: ldr x9, [x9, #0] (relaxed to add x9, x9, #lo12)
            0xF940_0133, //  6: ldr x19, [x9, #0]
            0xF940_0534, //  7: ldr x20, [x9, #8]
            0xF940_092A, //  8: ldr x10, [x9, #16]
            0xF940_0D2B, //  9: ldr x11, [x9, #24]
            0xEB0B_015F, // 10: cmp x10, x11
            0x5400_0141, // 11: b.ne +10 (to 21: fail)
            0xB400_012A, // 12: cbz x10, +9 (to 21: fail)
            0x5280_0015, // 13: mov w21, #0
            0xEB14_027F, // 14: cmp x19, x20
            0x5400_00A2, // 15: b.hs +5 (to 20: done? wait: 15+4=19 done!)
            0xF840_8670, // 16: ldr x16, [x19], #8
            0xD63F_0200, // 17: blr x16
            0x0B00_02B5, // 18: add w21, w21, w0
            0x17FF_FFFB, // 19: b -5 (to 14: loop)
            0x2A15_03E0, // 20: mov w0, w21
            0x1400_0002, // 21: b +2 (to 23: exit)
            0x5280_0C60, // 22: mov w0, #99 (fail)
            0xF940_13F5, // 23: ldr x21, [sp, #32]
            0xA941_53F3, // 24: ldp x19, x20, [sp, #16] -- need epilogue!
        ];
        // Include full epilogue (26 insns total; fix branch targets cleanly).
        let mut main_code = [0u32; 26];
        main_code[..24].copy_from_slice(&main_insns[..24]);
        main_code[11] = 0x5400_0161; // 11: b.ne +11 -> index 22 (fail)
        main_code[12] = 0xB400_014A; // 12: cbz x10, +10 -> index 22 (fail)
        main_code[15] = 0x5400_00A2; // 15: b.hs +5 -> index 20 (done)
        main_code[24] = 0xA941_53F3; // 24: ldp x19, x20, [sp, #16]
        main_code[25] = 0xA8C3_7BFD; // 25: ldp x29, x30, [sp], #48 (followed by ret -> 27 insns!)
        let mut main_full = [0u32; 27];
        main_full[..26].copy_from_slice(&main_code);
        main_full[26] = RET;
        let main_rec = rec(
            &main_full,
            &[(16, Target { space: Space::Static, symbol: sym("SLICE_BOUNDS") })],
            &[],
        );

        let fs = [
            RecordFunction { symbol: sym("main"), record: read_v2(main_rec.as_slice()), tier: Tier::Fast },
            RecordFunction { symbol: sym("one"), record: read_v2(fn_one.as_slice()), tier: Tier::Fast },
            RecordFunction { symbol: sym("two"), record: read_v2(fn_two.as_slice()), tier: Tier::Fast },
            RecordFunction { symbol: sym("three"), record: read_v2(fn_three.as_slice()), tier: Tier::Fast },
        ];

        // ---- 1. ELF (LinuxArm64) ----
        let zero8 = [0u8; 8];
        let zero32 = [0u8; 32];
        let noise_bytes = [0xCCu8; 24];
        let w_one = [DataWord { at: 0, target: Some(Target { space: Space::Func, symbol: sym("one") }), addend: 0 }];
        let w_two = [DataWord { at: 0, target: Some(Target { space: Space::Func, symbol: sym("two") }), addend: 0 }];
        let w_three = [DataWord { at: 0, target: Some(Target { space: Space::Func, symbol: sym("three") }), addend: 0 }];
        let elf_bounds_words = [
            DataWord { at: 0, target: Some(Target { space: Space::Outside, symbol: sym("__start_linkme_ITEMS") }), addend: 0 },
            DataWord { at: 8, target: Some(Target { space: Space::Outside, symbol: sym("__stop_linkme_ITEMS") }), addend: 0 },
            DataWord { at: 16, target: Some(Target { space: Space::Outside, symbol: sym("__start_linkme_EMPTY") }), addend: 0 },
            DataWord { at: 24, target: Some(Target { space: Space::Outside, symbol: sym("__stop_linkme_EMPTY") }), addend: 0 },
        ];
        let elf_bounds_outside = [
            (sym("__start_linkme_ITEMS"), "__start_linkme_ITEMS"),
            (sym("__stop_linkme_ITEMS"), "__stop_linkme_ITEMS"),
            (sym("__start_linkme_EMPTY"), "__start_linkme_EMPTY"),
            (sym("__stop_linkme_EMPTY"), "__stop_linkme_EMPTY"),
        ];
        let elf_data_a = [
            Data { target: Target { space: Space::Static, symbol: sym("SLICE_BOUNDS") }, bytes: &zero32, align: 8, words: &elf_bounds_words, outside: &elf_bounds_outside, place: DataPlace::ReadOnly },
            Data { target: Target { space: Space::Static, symbol: sym("ELEM_B") }, bytes: &zero8, align: 8, words: &w_two, outside: &[], place: DataPlace::ReadOnly },
            Data { target: Target { space: Space::Static, symbol: sym("UNRELATED") }, bytes: &noise_bytes, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly },
            Data { target: Target { space: Space::Static, symbol: sym("ELEM_A") }, bytes: &zero8, align: 8, words: &w_one, outside: &[], place: DataPlace::ReadOnly },
            Data { target: Target { space: Space::Static, symbol: sym("ELEM_C") }, bytes: &zero8, align: 8, words: &w_three, outside: &[], place: DataPlace::ReadOnly },
        ];
        let elf_data_b = [elf_data_a[4], elf_data_a[2], elf_data_a[0], elf_data_a[3], elf_data_a[1]];
        let elf_secs_a = [
            SectionStatic { symbol: sym("ELEM_C"), section: "linkme_ITEMS" },
            SectionStatic { symbol: sym("ELEM_A"), section: "linkme_ITEMS" },
            SectionStatic { symbol: sym("ELEM_B"), section: "linkme_ITEMS" },
        ];
        let elf_secs_b = [elf_secs_a[2], elf_secs_a[0], elf_secs_a[1]];
        let elf_prog_a = RecordsProgramIn {
            name: "linkme-elf",
            functions: &fs,
            data: &elf_data_a,
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };
        let elf_prog_b = RecordsProgramIn { data: &elf_data_b, ..elf_prog_a };
        let mut elf_out_a = guard_bytes(CapVec::new());
        let mut elf_out_b = guard_bytes(CapVec::new());
        let exp_elf = export_records_with_sections(&elf_prog_a, &elf_secs_a, Platform::LinuxArm64, &mut elf_out_a).expect("ELF export_records_with_sections");
        export_records_with_sections(&elf_prog_b, &elf_secs_b, Platform::LinuxArm64, &mut elf_out_b).expect("ELF export_records_with_sections shuffled");
        assert_eq!(&elf_out_a[..], &elf_out_b[..], "ELF custom section output must be byte-deterministic across input order");
        assert_eq!(exp_elf.imports, 1, "ELF __start_/__stop_ must add zero external imports beyond __libc_start_main");
        let elf_facts = check::elf(&elf_out_a).expect("check::elf linkme");
        assert_eq!(elf_facts.binds, 1, "ELF linkme must bind only __libc_start_main");

        // Inspect ELF section headers and R_AARCH64_RELATIVE relocations for exact `[start, stop)` bounds.
        let u16_at = |b: &[u8], at: usize| u16::from_le_bytes(b[at..at + 2].try_into().expect("u16"));
        let u32_at = |b: &[u8], at: usize| u32::from_le_bytes(b[at..at + 4].try_into().expect("u32"));
        let u64_at = |b: &[u8], at: usize| u64::from_le_bytes(b[at..at + 8].try_into().expect("u64"));
        let shoff = usize::try_from(u64_at(&elf_out_a, 40)).expect("shoff");
        let shnum = usize::from(u16_at(&elf_out_a, 60));
        let shstrndx = usize::from(u16_at(&elf_out_a, 62));
        assert_eq!(shnum, 4, "null + .comment + .shstrtab + linkme_ITEMS");
        let shstr_off = usize::try_from(u64_at(&elf_out_a, shoff + shstrndx * 64 + 24)).expect("shstr_off");
        let shstr_sz = usize::try_from(u64_at(&elf_out_a, shoff + shstrndx * 64 + 32)).expect("shstr_sz");
        let shstr = &elf_out_a[shstr_off..shstr_off + shstr_sz];
        let sec3_name_off = usize::try_from(u32_at(&elf_out_a, shoff + 3 * 64)).expect("sec3_name_off");
        let sec3_end = shstr[sec3_name_off..].iter().position(|&c| c == 0).expect("nul");
        assert_eq!(&shstr[sec3_name_off..sec3_name_off + sec3_end], b"linkme_ITEMS");
        let sec_addr = u64_at(&elf_out_a, shoff + 3 * 64 + 16);
        let sec_size = u64_at(&elf_out_a, shoff + 3 * 64 + 32);
        assert_eq!(sec_size, 24, "3 contiguous 8-byte function pointer elements in linkme_ITEMS");

        // Collect all R_AARCH64_RELATIVE (type 1027) relocations from `.rela.dyn`.
        let phoff = usize::try_from(u64_at(&elf_out_a, 32)).expect("phoff");
        let phnum = usize::from(u16_at(&elf_out_a, 56));
        let mut loads = CapVec::new();
        let mut dyn_ph = None;
        for k in 0..phnum {
            let p = phoff + 56 * k;
            match u32_at(&elf_out_a, p) {
                1 => loads.push((u64_at(&elf_out_a, p + 8), u64_at(&elf_out_a, p + 16), u64_at(&elf_out_a, p + 32))),
                2 => dyn_ph = Some((u64_at(&elf_out_a, p + 8), u64_at(&elf_out_a, p + 32))),
                _ => {}
            }
        }
        let vaddr_to_off = |va: u64| -> usize {
            let l = loads.iter().find(|l| va >= l.1 && va < l.1 + l.2).expect("vaddr in PT_LOAD");
            usize::try_from(l.0 + (va - l.1)).expect("file offset")
        };
        let (dyn_off, dyn_len) = dyn_ph.expect("PT_DYNAMIC");
        let (mut rela_va, mut relasz) = (0u64, 0u64);
        let mut off = usize::try_from(dyn_off).expect("file offset");
        while off < usize::try_from(dyn_off + dyn_len).expect("file offset") {
            let (tag, val) = (u64_at(&elf_out_a, off), u64_at(&elf_out_a, off + 8));
            if tag == 0 { break; }
            if tag == 7 { rela_va = val; }
            if tag == 8 { relasz = val; }
            off += 16;
        }
        let rela_off = vaddr_to_off(rela_va);
        let mut rels = CapVec::new();
        for r in 0..usize::try_from(relasz / 24).expect("relocation count") {
            let at = rela_off + 24 * r;
            let r_type = u64_at(&elf_out_a, at + 8) & 0xFFFF_FFFF;
            if r_type == 1027 {
                rels.push((u64_at(&elf_out_a, at), u64_at(&elf_out_a, at + 16)));
            }
        }
        // Verify the 3 elements inside `[sec_addr, sec_addr + 24)` all have RELATIVE relocs to distinct fns,
        // and that `__start_linkme_ITEMS` -> `sec_addr`, `__stop_linkme_ITEMS` -> `sec_addr + 24`.
        assert!(rels.iter().any(|&(_, addend)| addend == sec_addr), "__start_linkme_ITEMS must rebase to sec_addr");
        assert!(rels.iter().any(|&(_, addend)| addend == sec_addr + 24), "__stop_linkme_ITEMS must rebase to sec_addr + 24");
        let elem_targets = [0, 1, 2]
            .map(|i| rels.iter().find(|&&(r_off, _)| r_off == sec_addr + i * 8).expect("element reloc").1);
        assert_ne!(elem_targets[0], elem_targets[1]);
        assert_ne!(elem_targets[1], elem_targets[2]);
        assert_ne!(elem_targets[0], elem_targets[2]);

        // ---- 2. Mach-O (MacosArm64) + LIVE EXECUTION ON APPLE SILICON ----
        let mac_bounds_words = [
            DataWord { at: 0, target: Some(Target { space: Space::Outside, symbol: sym("MAC_START") }), addend: 0 },
            DataWord { at: 8, target: Some(Target { space: Space::Outside, symbol: sym("MAC_END") }), addend: 0 },
            DataWord { at: 16, target: Some(Target { space: Space::Outside, symbol: sym("EMPTY_START") }), addend: 0 },
            DataWord { at: 24, target: Some(Target { space: Space::Outside, symbol: sym("EMPTY_END") }), addend: 0 },
        ];
        let mac_bounds_outside = [
            (sym("MAC_START"), "\x01section$start$__DATA$__linkme"),
            (sym("MAC_END"), "\x01section$end$__DATA$__linkme"),
            (sym("EMPTY_START"), "section$start$__DATA$__empty"),
            (sym("EMPTY_END"), "_section$end$__DATA$__empty"),
        ];
        let mac_data_a = [
            Data { target: Target { space: Space::Static, symbol: sym("SLICE_BOUNDS") }, bytes: &zero32, align: 8, words: &mac_bounds_words, outside: &mac_bounds_outside, place: DataPlace::ReadOnly },
            Data { target: Target { space: Space::Static, symbol: sym("UNRELATED_W") }, bytes: &noise_bytes, align: 8, words: &[], outside: &[], place: DataPlace::Writable },
            Data { target: Target { space: Space::Static, symbol: sym("ELEM_TWO") }, bytes: &zero8, align: 8, words: &w_two, outside: &[], place: DataPlace::ReadOnly },
            Data { target: Target { space: Space::Static, symbol: sym("ELEM_ONE") }, bytes: &zero8, align: 8, words: &w_one, outside: &[], place: DataPlace::ReadOnly },
        ];
        let mac_data_b = [mac_data_a[3], mac_data_a[1], mac_data_a[0], mac_data_a[2]];
        let mac_secs_a = [
            SectionStatic { symbol: sym("ELEM_TWO"), section: "__DATA,__linkme,regular,no_dead_strip" },
            SectionStatic { symbol: sym("ELEM_ONE"), section: "__DATA,__linkme,regular,no_dead_strip" },
        ];
        let mac_secs_b = [mac_secs_a[1], mac_secs_a[0]];
        let mac_prog_a = RecordsProgramIn { name: "linkme-macho", data: &mac_data_a, ..elf_prog_a };
        let mac_prog_b = RecordsProgramIn { data: &mac_data_b, ..mac_prog_a };
        let mut mac_out_a = guard_bytes(CapVec::new());
        let mut mac_out_b = guard_bytes(CapVec::new());
        let exp_mac = export_records_with_sections(&mac_prog_a, &mac_secs_a, Platform::MacosArm64, &mut mac_out_a).expect("Mach-O export_records_with_sections");
        export_records_with_sections(&mac_prog_b, &mac_secs_b, Platform::MacosArm64, &mut mac_out_b).expect("Mach-O export_records_with_sections shuffled");
        assert_eq!(&mac_out_a[..], &mac_out_b[..], "Mach-O custom section output must be byte-deterministic across input order");
        assert_eq!(exp_mac.imports, 0, "Mach-O section$start$/section$end$ must leave zero external imports");
        let mac_facts = check::macho(&mac_out_a).expect("check::macho linkme");
        assert_eq!(mac_facts.binds, 0, "Mach-O linkme must have 0 dynamic binds");

        // Verify the Mach-O __DATA segment contains a real `__linkme` section_64 of size 16.
        let ncmds = u32_at(&mac_out_a, 16);
        let mut cmd_at = 32usize;
        let mut found_linkme_sect = None;
        for _ in 0..ncmds {
            let cmd = u32_at(&mac_out_a, cmd_at);
            let cmdsize = usize::try_from(u32_at(&mac_out_a, cmd_at + 4)).expect("cmdsize");
            if cmd == 0x19 {
                let nsects = usize::try_from(u32_at(&mac_out_a, cmd_at + 64)).expect("nsects");
                for k in 0..nsects {
                    let s = cmd_at + 72 + 80 * k;
                    if mac_out_a[s..s + 8] == *b"__linkme" && mac_out_a[s + 16..s + 22] == *b"__DATA" {
                        found_linkme_sect = Some((u64_at(&mac_out_a, s + 32), u64_at(&mac_out_a, s + 40)));
                    }
                }
            }
            cmd_at += cmdsize;
        }
        let (_, linkme_sz) = found_linkme_sect.expect("Mach-O __DATA must emit __linkme section_64");
        assert_eq!(linkme_sz, 16, "__DATA,__linkme must hold 2 contiguous 8-byte function pointers");

        // LIVE EXECUTION PROOF on Apple Silicon macOS: run the exported Mach-O binary!
        // It verifies empty_start == empty_end != 0, iterates start..end calling one() + two(), and exits 42!
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        {
            let code = run_exported_binary("blaze_linkme_e2e", &mac_out_a[..], &[], false);
            assert_eq!(code, 42, "Mach-O distributed slice binary must call one()(10) + two()(32) = 42");
        }

        // ---- 3. Empty distributed slice (0 elements, plain `export`) on BOTH platforms ----
        let empty_only_elf_data = [Data {
            target: Target { space: Space::Static, symbol: sym("SLICE_BOUNDS") },
            bytes: &zero32,
            align: 8,
            words: &elf_bounds_words,
            outside: &elf_bounds_outside,
            place: DataPlace::ReadOnly,
        }];
        let empty_only_mac_data = [Data {
            target: Target { space: Space::Static, symbol: sym("SLICE_BOUNDS") },
            bytes: &zero32,
            align: 8,
            words: &mac_bounds_words,
            outside: &mac_bounds_outside,
            place: DataPlace::ReadOnly,
        }];
        let mut empty_elf = guard_bytes(CapVec::new());
        let exp_empty_elf = export_records(&RecordsProgramIn { data: &empty_only_elf_data, ..elf_prog_a }, Platform::LinuxArm64, &mut empty_elf)
            .expect("empty ELF distributed slice exports cleanly");
        assert_eq!(exp_empty_elf.imports, 1, "only __libc_start_main is imported");
        assert_eq!(check::elf(&empty_elf).expect("check::elf empty slice").binds, 1);

        let mut empty_mac = guard_bytes(CapVec::new());
        let exp_empty_mac = export_records(&RecordsProgramIn { data: &empty_only_mac_data, ..mac_prog_a }, Platform::MacosArm64, &mut empty_mac)
            .expect("empty Mach-O distributed slice exports cleanly");
        assert_eq!(exp_empty_mac.imports, 0);
        assert_eq!(check::macho(&empty_mac).expect("check::macho empty slice").binds, 0);
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        {
            let code = run_exported_binary("blaze_linkme_empty_e2e", &empty_mac[..], &[], false);
            assert_eq!(code, 0, "empty Mach-O distributed slice binary must iterate 0 elements and exit 0");
        }

        // ---- 4. Refusals ----
        let mut err_out = guard_bytes(CapVec::new());
        assert_eq!(
            export_records_with_sections(&elf_prog_a, &[SectionStatic { symbol: sym("MISSING"), section: "linkme_ITEMS" }], Platform::LinuxArm64, &mut err_out),
            Err(ExportError::SectionNotPlaced { symbol: sym("MISSING") })
        );
        assert!(matches!(
            export_records_with_sections(&mac_prog_a, &[SectionStatic { symbol: sym("ELEM_ONE"), section: "no_comma" }], Platform::MacosArm64, &mut err_out),
            Err(ExportError::SectionBadDatum { symbol, .. }) if symbol == sym("ELEM_ONE")
        ));
        assert!(matches!(
            export_records_with_sections(
                &elf_prog_a,
                &[
                    SectionStatic { symbol: sym("ELEM_A"), section: "sec_one" },
                    SectionStatic { symbol: sym("ELEM_A"), section: "sec_two" },
                ],
                Platform::LinuxArm64,
                &mut err_out,
            ),
            Err(ExportError::SectionBadDatum { symbol, .. }) if symbol == sym("ELEM_A")
        ));
        rels.free();
        loads.free();
    }
}

/// Regression for `--aot-experimental` Mach-O linking of `#[link(name = "objc")]` and macOS
/// frameworks (`blaze-silicon`): when `RecordsProgramIn::natives` brings extra `LC_LOAD_DYLIB` install
/// names (`/usr/lib/libobjc.A.dylib`, `Metal.framework`), Rust program imports (`_sel_registerName`,
/// `_objc_msgSend`, `_exit`) MUST bind via `FLAT_LOOKUP` (`0xFFFE` = `BIND_SPECIAL_DYLIB_FLAT_LOOKUP`)
/// in `DYLD_CHAINED_IMPORT_ADDEND64` and `DYNAMIC_LOOKUP_ORDINAL` (`0xFE`) in `nlist_64::n_desc`,
/// NOT ordinal `1` (`/usr/lib/libSystem.B.dylib`). Control: with `natives: None`, `_exit` keeps
/// `DYLD_CHAINED_IMPORT` with ordinal `1` (`libSystem.B.dylib`).
#[test]
#[cfg(feature = "native")]
fn macho_native_objc_dylib_binds_program_imports_via_flat_lookup() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let linked_stub = |kind: LibraryKind, name: &'static str, stub: &'static [u8]| -> Linked<'static> {
            let Ok(Source::Stub(at)) = source(NativePlatform::MacosArm64, Library { kind, name }) else {
                panic!("`{name}` must resolve via macOS SDK stub");
            };
            at.linked(stub).unwrap_or_else(|e| panic!("parse stub for `{name}`: {e}"))
        };

        // Build a pure-library macOS native image (0 bytes of C text, BNL2 descriptor in Data,
        // `libSystem`, `libobjc.A.dylib`, and `Metal.framework` — the exact shape `export_native_for`
        // produces for `blaze-silicon`).
        let mut regions = CapVec::new();
        let rows: [(Region, u64, u64, u8); 12] = [
            (Region::Text, START, 0, 2),
            (Region::Const, START, 0, 0),
            (Region::EhFrame, START, 0, 3),
            (Region::UnwindInfo, START, 0, 2),
            (Region::Got, START, 0, 3),
            (Region::Data, START, DESC_LEN, 3),
            (Region::Words, START + DESC_LEN, 0, 3),
            (Region::Inits, START + DESC_LEN, 0, 3),
            (Region::ThreadVars, START + DESC_LEN, 0, 3),
            (Region::ThreadData, START + DESC_LEN, 0, 0),
            (Region::ThreadZero, START + DESC_LEN, 0, 0),
            (Region::Zero, START + DESC_LEN, 0, 3),
        ];
        for (region, at, len, align_log2) in rows {
            regions.push(Placed { region, at, len, align_log2 });
        }
        let mut img_bytes = CapVec::new();
        img_bytes.resize(usize::try_from(DESC_LEN).unwrap(), 0);
        let mut exports = CapVec::new();
        exports.push((b"___blaze_native_v1".as_slice(), START));
        let mut libraries = CapVec::new();
        libraries.push(linked_stub(LibraryKind::Dylib, "c", LIB_SYSTEM_TBD));
        libraries.push(linked_stub(LibraryKind::Dylib, "objc", LIB_OBJC_TBD));
        libraries.push(linked_stub(LibraryKind::Framework, "Metal", METAL_TBD));
        let img = LinearGuard::new(Image {
            platform: NativePlatform::MacosArm64,
            regions,
            bytes: img_bytes,
            file_start: START,
            end: START + DESC_LEN,
            fixups: CapVec::new(),
            tls: CapVec::new(),
            imports: CapVec::new(),
            exports,
            words: CapVec::new(),
            inits: 0,
            descriptor_at: START,
            libraries,
            unwind: CapVec::new(),
            frames: CapVec::new(),
            eh_pointers: CapVec::new(),
        }, move |v| v.drop_with(alloc));

        // Rust `main` imports `sel_registerName`, `objc_msgSend`, and `exit`.
        let main_rec = rec(
            &[
                STP, MOV_FP,
                ADRP_X16, LDR_X16, BLR_X16, // 8: sel_registerName
                ADRP_X16, LDR_X16, BLR_X16, // 20: objc_msgSend
                ADRP_X16, LDR_X16, BLR_X16, // 32: exit
                LDP, RET,
            ],
            &[],
            &[(8, "sel_registerName"), (20, "objc_msgSend"), (32, "exit")],
        );
        let fs = [RecordFunction { symbol: sym("main"), record: read_v2(main_rec.as_slice()), tier: Tier::Fast }];
        let prog = RecordsProgramIn {
            name: "objc-aot-test",
            functions: &fs,
            data: &[],
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: Some(&img),
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };

        let mut out = guard_bytes(CapVec::new());
        let summary = export_records(&prog, Platform::MacosArm64, &mut out).expect("Mach-O export with libobjc");
        assert_eq!(summary.imports, 3);

        // Walk load commands: verify `LC_LOAD_DYLIB`, `LC_DYLD_CHAINED_FIXUPS`, and `LC_SYMTAB`.
        let ncmds = usize::try_from(r32(&out, 16)).unwrap();
        let mut off = 32usize;
        let mut dylibs = CapVec::new();
        let mut fixups_off = None;
        let mut symtab = None;
        for _ in 0..ncmds {
            let cmd = r32(&out, off);
            let sz = usize::try_from(r32(&out, off + 4)).unwrap();
            if cmd == macho::LC_LOAD_DYLIB {
                let name_off = usize::try_from(r32(&out, off + 8)).unwrap();
                dylibs.push(rcstr(&out, off + name_off));
            } else if cmd == macho::LC_DYLD_CHAINED_FIXUPS {
                fixups_off = Some(usize::try_from(r32(&out, off + 8)).unwrap());
            } else if cmd == macho::LC_SYMTAB {
                symtab = Some((
                    usize::try_from(r32(&out, off + 8)).unwrap(),
                    usize::try_from(r32(&out, off + 12)).unwrap(),
                    usize::try_from(r32(&out, off + 16)).unwrap(),
                ));
            }
            off += sz;
        }
        assert_eq!(
            dylibs.as_slice(),
            &[
                "/usr/lib/libSystem.B.dylib",
                "/usr/lib/libobjc.A.dylib",
                "/System/Library/Frameworks/Metal.framework/Versions/A/Metal",
            ],
            "Mach-O must emit LC_LOAD_DYLIB for libSystem, libobjc.A.dylib, and Metal"
        );

        // Chained fixups: `DYLD_CHAINED_IMPORT_ADDEND64` (3), every program import bound by `FLAT_LOOKUP` (0xFFFE).
        let fx = fixups_off.expect("LC_DYLD_CHAINED_FIXUPS present");
        let imports_off = fx + usize::try_from(r32(&out, fx + 8)).unwrap();
        let symbols_off = fx + usize::try_from(r32(&out, fx + 12)).unwrap();
        let imports_count = usize::try_from(r32(&out, fx + 16)).unwrap();
        let imports_format = r32(&out, fx + 20);
        assert_eq!(imports_format, 3, "expected DYLD_CHAINED_IMPORT_ADDEND64 when extra dylibs are loaded");
        assert_eq!(imports_count, 3);
        let mut seen_sel = false;
        let mut seen_msg = false;
        let mut seen_exit = false;
        for k in 0..imports_count {
            let row = r64(&out, imports_off + 16 * k);
            let ordinal = u16::try_from(row & 0xFFFF).unwrap();
            let name_off = usize::try_from(row >> 32).unwrap();
            let name = rcstr(&out, symbols_off + name_off);
            assert_eq!(
                ordinal, FLAT_LOOKUP,
                "import `{name}` must bind via BIND_SPECIAL_DYLIB_FLAT_LOOKUP (0xFFFE), not ordinal 1 (libSystem)"
            );
            match name {
                "_sel_registerName" => seen_sel = true,
                "_objc_msgSend" => seen_msg = true,
                "_exit" => seen_exit = true,
                other => panic!("unexpected chained import `{other}`"),
            }
        }
        assert!(seen_sel && seen_msg && seen_exit);
        check::macho(&out).expect("exported flat-lookup chained imports validate");

        // `LC_SYMTAB` `nlist_64`: undefined symbols carry `DYNAMIC_LOOKUP_ORDINAL` (`0xFE`), NOT libSystem (`1`).
        let (symoff, nsyms, stroff) = symtab.expect("LC_SYMTAB present");
        assert_eq!(nsyms, 3);
        for k in 0..nsyms {
            let row = symoff + 16 * k;
            let strx = usize::try_from(r32(&out, row)).unwrap();
            let n_desc = r16(&out, row + 6);
            let lib_ord = (n_desc >> 8) & 0xFF;
            let name = rcstr(&out, stroff + strx);
            assert_eq!(lib_ord, 0xFE, "nlist_64 `{name}` must encode DYNAMIC_LOOKUP_ORDINAL (0xFE), got {lib_ord:#x}");
        }

        // Control: without extra native libraries (`natives: None`), `_exit` still uses `DYLD_CHAINED_IMPORT` ordinal 1.
        let exit_only_rec = rec(&[STP, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, LDP, RET], &[], &[(8, "exit")]);
        let exit_fs = [RecordFunction { symbol: sym("main"), record: read_v2(exit_only_rec.as_slice()), tier: Tier::Fast }];
        let plain_prog = RecordsProgramIn { natives: None, functions: &exit_fs, ..prog };
        let plain_bytes = exported(&plain_prog, Platform::MacosArm64);
        check::macho(&plain_bytes).expect("control plain Mach-O validates with ordinal 1");
        dylibs.free();
    }
}

/// Verifies Mach-O `LC_LOAD_DYLIB` dead-stripping:
/// 1. When `natives` declares `/usr/lib/libiconv.2.dylib` (from `libc`'s unused `#[link(name = "iconv")]`)
///    and the binary only imports `_exit` (zero `iconv` symbols), `macho.rs` drops `libiconv.2.dylib`,
///    emits ONLY `/usr/lib/libSystem.B.dylib`, and binds `_exit` directly to ordinal 1 (`libSystem`).
/// 2. Control: when the binary actually imports `iconv_open`, `/usr/lib/libiconv.2.dylib` IS kept
///    alongside `/usr/lib/libSystem.B.dylib` with `FLAT_LOOKUP` binding.
#[test]
#[cfg(feature = "native")]
fn macho_dead_strips_unused_libiconv_dylib_and_keeps_when_referenced() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let linked_stub = |kind: LibraryKind, name: &'static str, stub: &'static [u8]| -> Linked<'static> {
            let Ok(Source::Stub(at)) = source(NativePlatform::MacosArm64, Library { kind, name }) else {
                panic!("`{name}` must resolve via macOS SDK stub");
            };
            at.linked(stub).unwrap_or_else(|e| panic!("parse stub for `{name}`: {e}"))
        };

        let build_img = || {
            let mut regions = CapVec::new();
            let rows: [(Region, u64, u64, u8); 12] = [
                (Region::Text, START, 0, 2),
                (Region::Const, START, 0, 0),
                (Region::EhFrame, START, 0, 3),
                (Region::UnwindInfo, START, 0, 2),
                (Region::Got, START, 0, 3),
                (Region::Data, START, DESC_LEN, 3),
                (Region::Words, START + DESC_LEN, 0, 3),
                (Region::Inits, START + DESC_LEN, 0, 3),
                (Region::ThreadVars, START + DESC_LEN, 0, 3),
                (Region::ThreadData, START + DESC_LEN, 0, 0),
                (Region::ThreadZero, START + DESC_LEN, 0, 0),
                (Region::Zero, START + DESC_LEN, 0, 3),
            ];
            for (region, at, len, align_log2) in rows {
                regions.push(Placed { region, at, len, align_log2 });
            }
            let mut img_bytes = CapVec::new();
            img_bytes.resize(usize::try_from(DESC_LEN).unwrap(), 0);
            let mut exports = CapVec::new();
            exports.push((b"___blaze_native_v1".as_slice(), START));
            let mut libraries = CapVec::new();
            libraries.push(linked_stub(LibraryKind::Dylib, "c", LIB_SYSTEM_TBD));
            libraries.push(linked_stub(LibraryKind::Dylib, "iconv", LIB_ICONV_TBD));
            Image {
                platform: NativePlatform::MacosArm64,
                regions,
                bytes: img_bytes,
                file_start: START,
                end: START + DESC_LEN,
                fixups: CapVec::new(),
                tls: CapVec::new(),
                imports: CapVec::new(),
                exports,
                words: CapVec::new(),
                inits: 0,
                descriptor_at: START,
                libraries,
                unwind: CapVec::new(),
                frames: CapVec::new(),
                eh_pointers: CapVec::new(),
            }
        };

        // 1. Unused `libiconv.2.dylib` is stripped; only `/usr/lib/libSystem.B.dylib` remains and `_exit` binds to ordinal 1.
        let img_unused = LinearGuard::new(build_img(), move |v| v.drop_with(alloc));
        let main_unused = rec(&[STP, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, LDP, RET], &[], &[(8, "exit")]);
        let fs_unused = [RecordFunction { symbol: sym("main"), record: read_v2(main_unused.as_slice()), tier: Tier::Fast }];
        let prog_unused = RecordsProgramIn {
            name: "dead-strip-unused-iconv",
            functions: &fs_unused,
            data: &[],
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: Some(&img_unused),
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };
        let mut out_unused = guard_bytes(CapVec::new());
        export_records(&prog_unused, Platform::MacosArm64, &mut out_unused).expect("export without iconv use");
        let (dylibs_unused, ords_unused) = parse_dylibs_and_ordinals(&out_unused);
        assert_eq!(dylibs_unused.as_slice(), &["/usr/lib/libSystem.B.dylib"]);
        assert_eq!(ords_unused.as_slice(), &[1u16]);

        // 2. Control: referencing `iconv_open` keeps `/usr/lib/libiconv.2.dylib` and uses FLAT_LOOKUP.
        let img_used = LinearGuard::new(build_img(), move |v| v.drop_with(alloc));
        let main_used = rec(
            &[STP, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, ADRP_X16, LDR_X16, BLR_X16, LDP, RET],
            &[],
            &[(8, "iconv_open"), (20, "exit")],
        );
        let fs_used = [RecordFunction { symbol: sym("main"), record: read_v2(main_used.as_slice()), tier: Tier::Fast }];
        let prog_used = RecordsProgramIn {
            name: "dead-strip-used-iconv",
            functions: &fs_used,
            data: &[],
            entry: Entry::CMain { main: sym("main") },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: Some(&img_used),
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: None,
        };
        let mut out_used = guard_bytes(CapVec::new());
        export_records(&prog_used, Platform::MacosArm64, &mut out_used).expect("export with iconv use");
        let (dylibs_used, ords_used) = parse_dylibs_and_ordinals(&out_used);
        assert_eq!(dylibs_used.as_slice(), &["/usr/lib/libSystem.B.dylib", "/usr/lib/libiconv.2.dylib"]);
        assert_eq!(ords_used.as_slice(), &[FLAT_LOOKUP, FLAT_LOOKUP]);
        dylibs_used.free();
        ords_used.free();
        dylibs_unused.free();
        ords_unused.free();
    }
}

/// Rule 23 causal proof for bounded Cache-Directed Sort (`CDSort`) in `layout::pack_tier_ext_tsp`:
/// 1. Multi-caller / bidirectional call-distance graph: CDSort evaluates aggregate multi-level
///    (64 B cache-line + 4 KB / 16 KB page) gain across all cross-edges, packing tightly coupled
///    hot clusters onto a single 16 KB page instead of letting a single slightly heavier edge to
///    a large function consume the page budget as naive single-edge C³ does — strictly reducing
///    BOTH weighted call distance AND 16 KB page crossings (while staying permutation-invariant).
/// 2. Reverse merge orientation (`B ++ A` vs `A ++ B`): on an asymmetric bidirectional chain pair,
///    CDSort picks the reverse concatenation `B ++ A` to avoid placing a 6 KB padding body between
///    hot caller/callee endpoints, strictly beating naive C³'s `A ++ B`.
/// 3. Strict `MAX_CDSORT_CHAIN_LEN` (`128`) bound: on a 160-function chain totaling 9,216 B
///    (`<= 16,384` B page cap), CDSort splits at `<= MAX_CDSORT_CHAIN_LEN` functions per chain so
///    the denser 32 B tail sorts before `f_0` and no consecutive chain run exceeds 128 functions.
#[test]
fn cdsort_beats_single_edge_c3_and_enforces_chain_len_bound() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let plan = macho::plan();

        // Builds a distinct sealed `bzcode10` record of exact size `target_bytes` (16-aligned) with
        // direct calls `(callee, multiplicity)` in order.
        let make_cdsort_fn = |tag: u16, calls: &[(Symbol, u32)], target_bytes: usize| -> CapVec<u8> {
            let mut r = Emitted::new_in(alloc);
            r.code.extend_from_slice(&STP.to_le_bytes());
            r.code.extend_from_slice(&MOV_FP.to_le_bytes());
            let movz = 0x5280_0000u32 | (u32::from(tag) << 5);
            r.code.extend_from_slice(&movz.to_le_bytes());
            for &(callee, mult) in calls {
                for _ in 0..mult {
                    let at = u32::try_from(r.code.len()).unwrap();
                    r.code.extend_from_slice(&ADRP_X16.to_le_bytes());
                    r.code.extend_from_slice(&LDR_X16.to_le_bytes());
                    r.code.extend_from_slice(&BLR_X16.to_le_bytes());
                    let target = u32::try_from(r.targets.len()).unwrap();
                    r.targets.push(Target { space: Space::Func, symbol: callee });
                    r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
                    r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
                }
            }
            while r.code.len() + 8 < target_bytes {
                r.code.extend_from_slice(&NOP.to_le_bytes());
            }
            r.code.extend_from_slice(&LDP.to_le_bytes());
            r.code.extend_from_slice(&RET.to_le_bytes());
            assert_eq!(r.code.len(), target_bytes, "synthetic function byte size must equal target_bytes");
            declare(&mut r, &TestDeclares).unwrap();
            encoded(&seal(r).unwrap(), alloc).into_vec()
        };

        // Pre-upgrade naive single-edge C³ reference baseline: sorts individual directed edges by
        // descending weight and merges greedily via `if off_v == 0 { A ++ B } else { B ++ A }` up to
        // `page_cap`, then orders surviving chains by descending `weight / bytes`.
        let naive_single_edge_c3 = |sizes: &[u64], edges: &[(usize, usize, u32)], text_at: u64, page_cap: u64| -> CapVec<(usize, u64, u64)> {
            let n = sizes.len();
            let mut in_calls = CapVec::from_elem(0u64, n);
            for &(_, v, mult) in edges {
                in_calls[v] += u64::from(mult);
            }
            let node_weight = collect_vec(in_calls.iter().map(|&c| 1 + c * 4));

            // Iterative DFS preorder from entry node 0 in call-site order.
            let mut dfs_pre = CapVec::from_elem(u32::MAX, n);
            let mut stack = CapVec::from_slice(&[0usize]);
            let mut next_pre = 0u32;
            while let Some(u) = stack.pop() {
                if dfs_pre[u] != u32::MAX {
                    continue;
                }
                dfs_pre[u] = next_pre;
                next_pre += 1;
                for &(_, v, _) in edges.iter().rev().filter(|&&(src, _, _)| src == u) {
                    if dfs_pre[v] == u32::MAX {
                        stack.push(v);
                    }
                }
            }

            let mut ranked_edges = collect_vec(edges
                .iter()
                .map(|&(u, v, mult)| {
                    let w = u64::from(mult) * 64 + node_weight[v].min(63);
                    (w, dfs_pre[v], dfs_pre[u], u, v)
                }));
            ranked_edges.sort_unstable_by(|a, b| {
                b.0.cmp(&a.0)
                    .then_with(|| a.1.cmp(&b.1))
                    .then_with(|| a.2.cmp(&b.2))
                    .then_with(|| a.3.cmp(&b.3))
                    .then_with(|| a.4.cmp(&b.4))
            });

            let mut chains = CapVec::with_capacity(n);
            for i in 0..n {
                chains.push(CapVec::from_slice(&[i]));
            }
            let mut chain_bytes = CapVec::from_slice(sizes);
            let mut chain_weight = node_weight;
            let mut chain_rank = dfs_pre;
            let mut alive = CapVec::from_elem(true, n);
            let mut chain_of = collect_vec(0..n);
            let mut off_in_chain = CapVec::from_elem(0u64, n);

            for &(_, _, _, u, v) in ranked_edges.iter() {
                let ca = chain_of[u];
                let cb = chain_of[v];
                if ca == cb || !alive[ca] || !alive[cb] {
                    continue;
                }
                if chain_bytes[ca] + chain_bytes[cb] > page_cap {
                    continue;
                }
                let (dst, src) = if off_in_chain[v] == 0 { (ca, cb) } else { (cb, ca) };
                let base = chain_bytes[dst];
                let moved = replace_linear(&mut chains[src], CapVec::new());
                for &node in moved.iter() {
                    chain_of[node] = dst;
                    off_in_chain[node] += base;
                }
                chains[dst].extend_from_slice(&moved);
                moved.free();
                chain_bytes[dst] += chain_bytes[src];
                chain_weight[dst] += chain_weight[src];
                chain_rank[dst] = chain_rank[dst].min(chain_rank[src]);
                alive[src] = false;
            }

            let mut order_chains = collect_vec((0..n).filter(|&c| alive[c]));
            order_chains.sort_unstable_by(|&a, &b| {
                let lhs = u128::from(chain_weight[b]) * u128::from(chain_bytes[a].max(1));
                let rhs = u128::from(chain_weight[a]) * u128::from(chain_bytes[b].max(1));
                lhs.cmp(&rhs)
                    .then_with(|| chain_weight[b].cmp(&chain_weight[a]))
                    .then_with(|| chain_rank[a].cmp(&chain_rank[b]))
                    .then_with(|| chains[a][0].cmp(&chains[b][0]))
            });

            let mut cur = text_at;
            let mut placed = CapVec::with_capacity(n);
            for &c in order_chains.iter() {
                for &node in chains[c].iter() {
                    cur = (cur + 15) & !15;
                    placed.push((node, cur, sizes[node]));
                    cur += sizes[node];
                }
            }
            order_chains.free();
            off_in_chain.free();
            chain_of.free();
            alive.free();
            chain_rank.free();
            chain_weight.free();
            chain_bytes.free();
            while let Some(chain) = chains.pop() {
                chain.free();
            }
            chains.free();
            ranked_edges.free();
            stack.free();
            in_calls.free();
            placed
        };

        // Evaluates `(weighted_call_distance, page_16k_crossings)` over all directed call edges.
        let eval_call_metrics = |placed: &[(usize, u64, u64)], edges: &[(usize, usize, u32)]| -> (u64, u64) {
            let mut weighted_dist = 0u64;
            let mut page_crossings = 0u64;
            for &(u, v, mult) in edges {
                let (_, at_u, len_u) = placed.iter().copied().find(|&(id, _, _)| id == u).expect("caller placed");
                let (_, at_v, _) = placed.iter().copied().find(|&(id, _, _)| id == v).expect("callee placed");
                let caller_mid = at_u + len_u / 2;
                let callee_entry = at_v;
                weighted_dist += u64::from(mult) * caller_mid.abs_diff(callee_entry);
                if caller_mid / APPLE_PAGE != callee_entry / APPLE_PAGE {
                    page_crossings += u64::from(mult);
                }
            }
            (weighted_dist, page_crossings)
        };

        // ---- 1. Multi-caller / bidirectional call-distance graph: CDSort vs naive single-edge C³ ----
        // Four 1 KB hot functions (`a1, a2, b1, b2`) with strong internal calls (9x/8x) and 8
        // bidirectional cross-edges (4x each = 32 total calls between `{a1,a2}` and `{b1,b2}`), plus
        // a 13.5 KB `big_distractor` whose single edge `big_distractor -> a1` (5x) is slightly heavier
        // than any ONE of the 8 cross-edges (4x). Naive single-edge C³ merges `[big_distractor, a1, a2]`
        // first, exhausting the 16 KB budget and pushing `{a1,a2}` onto Page 1 across `big_distractor`.
        // Bounded CDSort aggregates all 8 cross-edges and size-normalizes gain, packing all four hot
        // functions contiguously onto Page 0 with 0 page crossings and >3x lower weighted call distance.
        let g1_syms = [
            sym("cdsort_a1"),
            sym("cdsort_a2"),
            sym("cdsort_b1"),
            sym("cdsort_b2"),
            sym("cdsort_big_distractor"),
        ];
        let g1_sizes: [u64; 5] = [1_024, 1_024, 1_024, 1_024, 13_824];
        let g1_edges: &[(usize, usize, u32)] = &[
            (0, 1, 9), // a1 -> a2
            (0, 2, 4), // a1 -> b1
            (0, 3, 4), // a1 -> b2
            (0, 4, 1), // a1 -> big_distractor
            (1, 0, 8), // a2 -> a1
            (1, 2, 4), // a2 -> b1
            (1, 3, 4), // a2 -> b2
            (2, 3, 9), // b1 -> b2
            (2, 0, 4), // b1 -> a1
            (2, 1, 4), // b1 -> a2
            (3, 2, 8), // b2 -> b1
            (3, 0, 4), // b2 -> a1
            (3, 1, 4), // b2 -> a2
            (4, 0, 5), // big_distractor -> a1 (single edge > 4x, traps single-edge C³!)
        ];
        let mut g1_recs = CapVec::with_capacity(5);
        for u in 0..5 {
            let calls = collect_vec(g1_edges.iter().filter(|&&(src, _, _)| src == u).map(|&(_, dst, mult)| (g1_syms[dst], mult)));
            g1_recs.push(make_cdsort_fn(u16::try_from(1 + u).unwrap(), &calls, usize::try_from(g1_sizes[u]).unwrap()));
            calls.free();
        }
        let g1_members = collect_vec((0..5)
            .map(|i| Member { symbol: g1_syms[i], record: read_v2(g1_recs[i].as_slice()), tier: Some(Tier::Fast) }));
        let g1_members_rev = collect_vec(g1_members.iter().rev().copied());

        let laid_g1 = lay_out(&g1_members, &[], g1_syms[0], None, plan, 0, alloc).expect("CDSort lay_out g1");
        let laid_g1_rev = lay_out(&g1_members_rev, &[], g1_syms[0], None, plan, 0, alloc).expect("CDSort lay_out g1 reversed");
        assert_eq!(laid_g1.placed.as_slice(), laid_g1_rev.placed.as_slice(), "CDSort must be invariant to input permutation");
        assert_eq!(laid_g1.text.as_slice(), laid_g1_rev.text.as_slice(), "CDSort text bytes must be permutation-invariant");

        let cdsort_g1_placed = collect_vec(laid_g1
            .placed
            .iter()
            .map(|p| {
                let id = g1_syms.iter().position(|&s| s == p.symbol).expect("known symbol");
                (id, p.at, p.len)
            }));
        let c3_g1_placed = naive_single_edge_c3(&g1_sizes, g1_edges, plan.text_at, APPLE_PAGE);

        let (cdsort_dist, cdsort_crossings) = eval_call_metrics(&cdsort_g1_placed, g1_edges);
        let (c3_dist, c3_crossings) = eval_call_metrics(&c3_g1_placed, g1_edges);
        assert!(
            cdsort_dist < c3_dist,
            "CDSort weighted call distance ({cdsort_dist}) must strictly beat single-edge C³ ({c3_dist})"
        );
        assert!(
            cdsort_crossings < c3_crossings,
            "CDSort 16 KB page crossings ({cdsort_crossings}) must strictly beat single-edge C³ ({c3_crossings})"
        );
        assert_eq!(cdsort_crossings, 0, "CDSort must pack all 4 hot functions + distractor midpoint on Page 0 (0 crossings)");
        assert!(c3_crossings >= 32, "control: naive single-edge C³ must suffer >= 32 page crossings (got {c3_crossings})");

        // ---- 2. Reverse merge orientation (`B ++ A` vs `A ++ B`) on an asymmetric bidirectional pair ----
        // `A = [u (512B), pad_a (6144B)]` and `B = [v (512B), pad_b (512B)]` with `u -> v` (5x) and
        // `v -> u` (4x). Single-edge C³ sees `u -> v` with `off[v] == 0` and blindly concatenates
        // `A ++ B = [u, pad_a, v, pad_b]`, separating `u` and `v` by 6.6 KB. CDSort evaluates both
        // `A ++ B` and `B ++ A` and chooses reverse orientation `B ++ A = [v, pad_b, u, pad_a]`!
        let g2_syms = [sym("orient_u"), sym("orient_pad_a"), sym("orient_v"), sym("orient_pad_b")];
        let g2_sizes: [u64; 4] = [512, 6_144, 512, 512];
        let g2_edges: &[(usize, usize, u32)] = &[
            (0, 1, 20), // u -> pad_a
            (1, 0, 16), // pad_a -> u
            (2, 3, 12), // v -> pad_b
            (3, 2, 10), // pad_b -> v
            (0, 2, 5),  // u -> v (heavier single cross-edge; naive C³ picks A ++ B)
            (2, 0, 4),  // v -> u
        ];
        let mut g2_recs = CapVec::with_capacity(4);
        for u in 0..4 {
            let calls = collect_vec(g2_edges.iter().filter(|&&(src, _, _)| src == u).map(|&(_, dst, mult)| (g2_syms[dst], mult)));
            g2_recs.push(make_cdsort_fn(u16::try_from(100 + u).unwrap(), &calls, usize::try_from(g2_sizes[u]).unwrap()));
            calls.free();
        }
        let g2_members = collect_vec((0..4)
            .map(|i| Member { symbol: g2_syms[i], record: read_v2(g2_recs[i].as_slice()), tier: Some(Tier::Fast) }));
        let laid_g2 = lay_out(&g2_members, &[], g2_syms[0], None, plan, 0, alloc).expect("CDSort lay_out g2");
        let cdsort_g2_placed = collect_vec(laid_g2
            .placed
            .iter()
            .map(|p| {
                let id = g2_syms.iter().position(|&s| s == p.symbol).expect("known symbol");
                (id, p.at, p.len)
            }));
        let c3_g2_placed = naive_single_edge_c3(&g2_sizes, g2_edges, plan.text_at, APPLE_PAGE);
        let (cdsort_g2_dist, _) = eval_call_metrics(&cdsort_g2_placed, g2_edges);
        let (c3_g2_dist, _) = eval_call_metrics(&c3_g2_placed, g2_edges);
        assert!(
            cdsort_g2_dist < c3_g2_dist,
            "CDSort reverse orientation ({cdsort_g2_dist}) must strictly beat naive C³ A++B ({c3_g2_dist})"
        );
        let u_at = laid_g2.placed.iter().find(|p| p.symbol == g2_syms[0]).unwrap().at;
        let v_at = laid_g2.placed.iter().find(|p| p.symbol == g2_syms[2]).unwrap().at;
        assert!(v_at < u_at, "CDSort must pick reverse orientation B ++ A placing v ({v_at:#x}) before u ({u_at:#x})");
        assert_eq!(u_at - v_at, 1_024, "v and u must be separated only by v + pad_b (1024 B), not 6 KB pad_a");

        // ---- 3. Strict `MAX_CDSORT_CHAIN_LEN` (128) bound on a 160-function synthetic chain ----
        // 128 head functions (64 B each) + 32 tail functions (32 B each) = 9,216 B total (<= 16 KB
        // page_cap, so ONLY `MAX_CDSORT_CHAIN_LEN = 128` can split the chain). Splitting lets the
        // higher-density 32 B tail chain sort ahead of `f_0`, and every consecutive chain run in
        // `laid.placed` has length `<= MAX_CDSORT_CHAIN_LEN`.
        let mut chain_syms = CapVec::with_capacity(CHAIN_N);
        let mut name_buf = FixedString::<64>::new();
        for i in 0..CHAIN_N {
            name_buf.clear();
            assert_eq!(write!(name_buf, "cdsort_chain_fn_{i}"), Ok(()));
            chain_syms.push(sym(name_buf.as_str()));
        }
        let mut chain_recs = CapVec::with_capacity(CHAIN_N);
        for i in 0..CHAIN_N {
            let bytes = if i < MAX_CDSORT_CHAIN_LEN { 64 } else { 32 };
            let call = [(chain_syms.get(i + 1).copied().unwrap_or(chain_syms[i]), 1u32)];
            let calls = if i + 1 < CHAIN_N { &call[..] } else { &[] };
            chain_recs.push(make_cdsort_fn(u16::try_from(1_000 + i).unwrap(), calls, bytes));
        }
        let chain_members = collect_vec((0..CHAIN_N)
            .map(|i| Member { symbol: chain_syms[i], record: read_v2(chain_recs[i].as_slice()), tier: Some(Tier::Fast) }));
        let chain_members_rev = collect_vec(chain_members.iter().rev().copied());

        let laid_chain = lay_out(&chain_members, &[], chain_syms[0], None, plan, 0, alloc).expect("CDSort lay_out 160-chain");
        let laid_chain_rev = lay_out(&chain_members_rev, &[], chain_syms[0], None, plan, 0, alloc).expect("CDSort lay_out 160-chain reversed");
        assert_eq!(laid_chain.placed.as_slice(), laid_chain_rev.placed.as_slice(), "160-chain CDSort must be permutation-invariant");
        assert_eq!(laid_chain.text.as_slice(), laid_chain_rev.text.as_slice());
        assert_eq!(laid_chain.placed.len(), CHAIN_N);
        assert!(laid_chain.placed.iter().all(|p| !p.folded), "all 160 synthetic chain functions must remain distinct");
        assert_eq!(
            laid_chain.text.len(),
            MAX_CDSORT_CHAIN_LEN * 64 + 32 * 32,
            "total code (9,216 B) fits well inside one 16 KB page so only MAX_CDSORT_CHAIN_LEN splits it"
        );

        let placed_ids = collect_vec(laid_chain
            .placed
            .iter()
            .map(|p| chain_syms.iter().position(|&s| s == p.symbol).expect("chain symbol")));
        let pos_0 = placed_ids.iter().position(|&id| id == 0).expect("f_0 placed");
        let pos_last = placed_ids.iter().position(|&id| id == CHAIN_N - 1).expect("f_159 placed");
        assert!(
            pos_last < pos_0,
            "MAX_CDSORT_CHAIN_LEN ({MAX_CDSORT_CHAIN_LEN}) must split the 160-node chain so the denser 32 B tail (pos {pos_last}) sorts ahead of f_0 (pos {pos_0})"
        );

        let mut max_run = 1usize;
        let mut cur_run = 1usize;
        for win in placed_ids.windows(2) {
            if win[1] == win[0] + 1 {
                cur_run += 1;
                max_run = max_run.max(cur_run);
            } else {
                cur_run = 1;
            }
        }
        assert!(
            max_run >= 2 && max_run <= MAX_CDSORT_CHAIN_LEN,
            "every merged chain run must satisfy 2 <= max_run ({max_run}) <= MAX_CDSORT_CHAIN_LEN ({MAX_CDSORT_CHAIN_LEN})"
        );
        placed_ids.free();
        laid_chain_rev.free();
        laid_chain.free();
        chain_members_rev.free();
        chain_members.free();
        chain_recs.drop_with_alloc_elems(alloc);
        chain_syms.free();
        c3_g2_placed.free();
        cdsort_g2_placed.free();
        laid_g2.free();
        g2_members.free();
        g2_recs.drop_with_alloc_elems(alloc);
        c3_g1_placed.free();
        cdsort_g1_placed.free();
        laid_g1_rev.free();
        laid_g1.free();
        g1_members_rev.free();
        g1_members.free();
        g1_recs.drop_with_alloc_elems(alloc);
    }
}

/// Causal proof of AArch64 `> 128 MiB` `BL`/`B` range-extension veneers (Wild 0.9.0 fix):
/// - `caller` (Hot tier) issues BOTH `bl far_callee` and `b far_callee` across a `132 MiB` spacer.
/// - `far_callee` (Warm tier, `> 128 MiB` away) issues a backward `b caller`.
/// Proves `lay_out` succeeds with zero `OutOfReach` error, deduplicates `caller`'s two calls onto
/// ONE 16-byte aligned veneer (`adrp x16; add x16; br x16; nop`) decoding to `far_callee`, emits a
/// second 16-byte veneer decoding to `caller`, and emits 0 veneers on normal `< 128 MiB` binaries.
#[test]
fn aarch64_branch26_over_128mib_synthesizes_deduplicated_range_extension_veneers() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // Control: normal `< 128 MiB` layout emits zero veneers.
        let (tiny_main, tiny_second) = tiny();
        let tiny_members = [
            Member { symbol: sym("main"), record: read_v2(tiny_main.as_slice()), tier: Some(Tier::Fast) },
            Member { symbol: sym("second"), record: read_v2(tiny_second.as_slice()), tier: Some(Tier::Fast) },
        ];
        let tiny_laid = lay_out(&tiny_members, &[], sym("main"), None, macho::plan(), 0, alloc).unwrap();
        assert_eq!(tiny_laid.veneers, 0, "binaries <= 128 MiB must emit 0 veneers");

        // 1. `caller`: `bl far_callee` at +8 and `b far_callee` at +12 (two sites -> 1 deduplicated veneer).
        let caller_bytes = {
            let mut r = Emitted::new_in(alloc);
            for inst in [STP, MOV_FP, BL_BASE, B_BASE, LDP, RET] {
                r.code.extend_from_slice(&inst.to_le_bytes());
            }
            let target_idx = r.target(func("far_callee"));
            r.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::Branch26, target: target_idx, addend: 0 });
            r.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::Branch26, target: target_idx, addend: 0 });
            declare(&mut r, &TestDeclares).unwrap();
            encoded(&seal(r).unwrap(), alloc)
        };

        // 2. `spacer`: 132 MiB of `NOP`s ending in `RET`, forcing `> 128 MiB` separation.
        let spacer_bytes = {
            let mut r = Emitted::new_in(alloc);
            r.code.reserve(SPACER_BYTES);
            let nop_le = NOP.to_le_bytes();
            let mut page_nops = [0u8; 4096];
            for chunk in page_nops.chunks_exact_mut(4) {
                chunk.copy_from_slice(&nop_le);
            }
            for _ in 0..(SPACER_BYTES / page_nops.len()) {
                r.code.extend_from_slice(&page_nops);
            }
            let ret_at = SPACER_BYTES - 4;
            r.code[ret_at..SPACER_BYTES].copy_from_slice(&RET.to_le_bytes());
            encoded(&seal(r).unwrap(), alloc)
        };

        // 3. `far_callee`: `b caller` at +4 (backward `> 128 MiB` branch).
        let far_bytes = {
            let mut r = Emitted::new_in(alloc);
            for inst in [MOV_W0_42, B_BASE, RET] {
                r.code.extend_from_slice(&inst.to_le_bytes());
            }
            let target_idx = r.target(func("caller"));
            r.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::Branch26, target: target_idx, addend: 0 });
            declare(&mut r, &TestDeclares).unwrap();
            encoded(&seal(r).unwrap(), alloc)
        };

        let members = [
            Member { symbol: sym("caller"), record: read_v2(caller_bytes.as_slice()), tier: Some(Tier::Fast) },
            Member { symbol: sym("spacer"), record: read_v2(spacer_bytes.as_slice()), tier: Some(Tier::Fast) },
            Member { symbol: sym("far_callee"), record: read_v2(far_bytes.as_slice()), tier: Some(Tier::Fast) },
        ];
        let hot = [sym("caller"), sym("spacer")];
        let profile = Profile { digest: [0x55; 32], hot: &hot };
        let laid = lay_out(&members, &[], sym("caller"), Some(profile), macho::plan(), 0, alloc)
            .expect("lay_out must synthesize AArch64 >128 MiB veneers instead of returning OutOfReach");

        let home = |name: &str| laid.placed.iter().find(|p| p.symbol == sym(name)).unwrap().at;
        let caller_at = home("caller");
        let far_at = home("far_callee");
        assert!(
            far_at.abs_diff(caller_at) > (1u64 << 27),
            "test setup must separate caller ({caller_at:#x}) and far_callee ({far_at:#x}) by > 128 MiB"
        );
        assert_eq!(laid.veneers, 2, "expected 1 deduplicated forward veneer + 1 backward veneer");

        let at = |pc: u64| read32(&laid.text, pc - laid.text_at);

        // Both `bl far_callee` (+8) and `b far_callee` (+12) must target the SAME 16-byte veneer.
        let fwd_veneer_bl = bl_target(at(caller_at + 8), caller_at + 8).expect("patched bl to forward veneer");
        let fwd_veneer_b = branch_target(at(caller_at + 12), caller_at + 12).expect("patched b to forward veneer");
        assert_eq!(fwd_veneer_bl, fwd_veneer_b, "identical far targets in one chunk must share one veneer");
        assert_eq!(fwd_veneer_bl % 16, 0, "veneer must be 16-byte aligned");
        assert_eq!(
            adrp_add_target(at(fwd_veneer_bl), at(fwd_veneer_bl + 4), fwd_veneer_bl),
            Some(far_at),
            "forward veneer adrp+add must decode to exact far_callee PC"
        );
        assert_eq!(at(fwd_veneer_bl + 8), BR_X16, "forward veneer word 2 must be br x16");
        assert_eq!(at(fwd_veneer_bl + 12), NOP, "forward veneer word 3 must be nop");

        // Backward `b caller` (+4 in `far_callee`) must target a 16-byte veneer decoding to `caller_at`.
        let bwd_veneer = branch_target(at(far_at + 4), far_at + 4).expect("patched b to backward veneer");
        assert_eq!(bwd_veneer % 16, 0, "backward veneer must be 16-byte aligned");
        assert_eq!(
            adrp_add_target(at(bwd_veneer), at(bwd_veneer + 4), bwd_veneer),
            Some(caller_at),
            "backward veneer adrp+add must decode to exact caller PC"
        );
        assert_eq!(at(bwd_veneer + 8), BR_X16, "backward veneer word 2 must be br x16");
        assert_eq!(at(bwd_veneer + 12), NOP, "backward veneer word 3 must be nop");
        laid.free();
        tiny_laid.free();
    }
}

/// Proves `count_shared_stencils` recognizes identical-stencil generic monomorphizations calling
/// distinct external symbols (`drop_a` vs `drop_b`) while keeping distinct code bodies separate.
#[test]
fn count_shared_stencils_detects_identical_monomorphizations_with_distinct_callees() {
    let alloc = blaze_own::testing::heap().alloc();
    let mono_a = rec(&[STP, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, LDP, RET], &[], &[(8, "drop_a")]);
    let mono_b = rec(&[STP, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, LDP, RET], &[], &[(8, "drop_b")]);
    let distinct = rec(&[MOV_W0_42, RET], &[], &[]);

    let fs = [
        RecordFunction { symbol: sym("vec_drop_a"), record: read_v2(mono_a.as_slice()), tier: Tier::Fast },
        RecordFunction { symbol: sym("vec_drop_b"), record: read_v2(mono_b.as_slice()), tier: Tier::Fast },
        RecordFunction { symbol: sym("distinct"), record: read_v2(distinct.as_slice()), tier: Tier::Fast },
    ];
    assert_eq!(
        crate::export::count_shared_stencils(&fs, alloc),
        1,
        "mono_a and mono_b share one stencil despite distinct external callees"
    );

    let members = [
        Member { symbol: sym("vec_drop_a"), record: read_v2(mono_a.as_slice()), tier: Some(Tier::Fast) },
        Member { symbol: sym("vec_drop_b"), record: read_v2(mono_b.as_slice()), tier: Some(Tier::Fast) },
        Member { symbol: sym("distinct"), record: read_v2(distinct.as_slice()), tier: Some(Tier::Fast) },
    ];
    assert_eq!(crate::layout::count_shared_stencils(&members, alloc), 1);
}

fn assert_elf_headers_zero_interp_zero_needed(bytes: &[u8]) -> (u64, u64) {
    let phoff = usize::try_from(r64(bytes, 32)).unwrap_or(usize::MAX);
    let phnum = usize::from(r16(bytes, 56));
    let mut dynamic_span = None;
    for k in 0..phnum {
        let off = phoff + 56 * k;
        let kind = r32(bytes, off);
        assert_ne!(kind, 3, "StaticPie ELF must have ZERO PT_INTERP program headers");
        if kind == 2 {
            let p_offset = r64(bytes, off + 8);
            let p_filesz = r64(bytes, off + 32);
            dynamic_span = Some((p_offset, p_filesz));
        }
    }
    let Some((dyn_off, dyn_sz)) = dynamic_span else {
        panic!("StaticPie ELF must carry PT_DYNAMIC");
    };
    let dyn_off_usize = usize::try_from(dyn_off).unwrap_or(usize::MAX);
    let mut rela_vaddr = 0u64;
    let mut rela_len = 0u64;
    let mut idx = 0u64;
    while 16 * (idx + 1) <= dyn_sz {
        let row = dyn_off_usize + usize::try_from(16 * idx).unwrap_or(usize::MAX);
        let tag = r64(bytes, row);
        let val = r64(bytes, row + 8);
        assert_ne!(tag, 1, "StaticPie ELF must have ZERO DT_NEEDED entries");
        assert_ne!(tag, 4, "StaticPie ELF must have ZERO DT_HASH entries");
        assert_ne!(tag, 5, "StaticPie ELF must have ZERO DT_STRTAB entries");
        assert_ne!(tag, 6, "StaticPie ELF must have ZERO DT_SYMTAB entries");
        assert_ne!(tag, 0x6FFF_FEF5, "StaticPie ELF must have ZERO DT_GNU_HASH entries");
        if tag == 7 {
            rela_vaddr = val;
        } else if tag == 8 {
            rela_len = val;
        } else if tag == 0 {
            break;
        }
        idx += 1;
    }
    assert!(!bytes.windows(b"libc.so.6".len()).any(|w| w == b"libc.so.6"), "StaticPie ELF must not embed libc.so.6");
    assert!(!bytes.windows(b"ld-linux".len()).any(|w| w == b"ld-linux"), "StaticPie ELF must not embed ld-linux path");
    (rela_vaddr, rela_len)
}

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", target_arch = "aarch64")
))]
fn run_exported_binary(tag: &str, bin_bytes: &[u8], args: &[&str], verify_static_pie_readelf: bool) -> i32 {
    let mut name = FixedString::<96>::new();
    if let Err(err) = write!(&mut name, "{tag}-{}", std::process::id()) {
        panic!("format temp filename: {err}");
    }
    let path = std::env::temp_dir().join(name.as_str());
    if let Err(err) = std::fs::write(&path, bin_bytes) {
        panic!("write exported binary: {err}");
    }
    if let Err(err) = std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)) {
        panic!("chmod exported binary: {err}");
    }
    if verify_static_pie_readelf {
        // Cross-check with system `readelf -l -d` when installed on PATH.
        let output = std::process::Command::new("readelf").args(["-l", "-d"]).arg(&path).output();
        if let Some(readelf) = output.ok().filter(|result| result.status.success()) {
            let text = core::str::from_utf8(&readelf.stdout).unwrap_or("");
            assert!(!text.contains("INTERP"), "readelf -l must report ZERO PT_INTERP:\n{text}");
            assert!(!text.contains("(NEEDED)"), "readelf -d must report ZERO DT_NEEDED:\n{text}");
            assert!(
                text.contains("R_AARCH64") || text.contains("(RELA)") || text.contains("PIE"),
                "readelf -l -d must recognize PIE:\n{text}"
            );
        }
    }
    let status = std::process::Command::new(&path).args(args).status();
    let rm_res = std::fs::remove_file(&path);
    let status = match status {
        Ok(s) => s,
        Err(err) => panic!("exec exported binary failed: {err} (cleanup={rm_res:?})"),
    };
    if let Err(err) = rm_res {
        panic!("cleanup temp exported binary: {err}");
    }
    match status.code() {
        Some(code) => code,
        None => panic!("exported binary terminated by signal: {status:?}"),
    }
}

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
fn run_static_pie_linux_a64(tag: &str, elf_bytes: &[u8], args: &[&str]) -> i32 {
    run_exported_binary(tag, elf_bytes, args, true)
}

/// End-to-end AArch64 static-PIE ELF proof:
/// - Zero `PT_INTERP`, zero `DT_NEEDED`, zero external undefined symbols.
/// - Contains BOTH a relocated data pointer (`PTR_TO_DATA -> DATA_VAL(10)`) and a relocated
///   function pointer (`FN_PTR -> add_32`), forcing two `R_AARCH64_RELATIVE` entries in `.rela.dyn`.
/// - On Linux AArch64, actually executes the binary under kernel ASLR and asserts exit code `42`
///   (and verifies zero `PT_INTERP` / zero `DT_NEEDED` via ELF header parsing and `readelf -l -d`).
#[test]
fn elf_static_pie_aarch64_self_relocates_and_executes_42() {
    let alloc = blaze_own::testing::heap().alloc();
    let data_val_target = Target { space: Space::Static, symbol: sym("DATA_VAL") };
    let ptr_to_data_target = Target { space: Space::Static, symbol: sym("PTR_TO_DATA") };
    let fn_ptr_target = Target { space: Space::Static, symbol: sym("FN_PTR") };

    // `add_32(x0) -> x0 + 32`: `add x0, x0, #32; ret`
    const ADD_X0_X0_32: u32 = 0x9100_8000;
    const LDR_X0_X0: u32 = 0xF940_0000;
    const LDR_X16_X16: u32 = 0xF940_0210;

    let add_32_rec = rec(&[ADD_X0_X0_32, RET], &[], &[]);
    let main_rec = rec(
        &[
            STP,         // 0
            MOV_FP,      // 4
            ADRP_X0,     // 8: &PTR_TO_DATA (relaxed to adrp+add)
            LDR_X0,      // 12
            LDR_X0_X0,   // 16: x0 = *PTR_TO_DATA (&DATA_VAL, relocated by _start!)
            LDR_X0_X0,   // 20: x0 = *(&DATA_VAL) == 10
            ADRP_X16,    // 24: &FN_PTR (relaxed to adrp+add; next inst is ldr, not blr)
            LDR_X16,     // 28
            LDR_X16_X16, // 32: x16 = *FN_PTR (&add_32, relocated by _start!)
            BLR_X16,     // 36: call add_32(10) -> 42
            LDP,         // 40
            RET,         // 44
        ],
        &[(8, ptr_to_data_target), (24, fn_ptr_target)],
        &[],
    );

    let data_val_bytes = 10u64.to_le_bytes();
    let ptr_to_data_words = [DataWord { at: 0, target: Some(data_val_target), addend: 0 }];
    let fn_ptr_words = [DataWord { at: 0, target: Some(func("add_32")), addend: 0 }];
    let data = [
        Data { target: data_val_target, bytes: &data_val_bytes, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly },
        Data { target: ptr_to_data_target, bytes: &ZERO_BYTES, align: 8, words: &ptr_to_data_words, outside: &[], place: DataPlace::ReadOnly },
        Data { target: fn_ptr_target, bytes: &ZERO_BYTES, align: 8, words: &fn_ptr_words, outside: &[], place: DataPlace::ReadOnly },
    ];
    let data_rev = [data[2], data[1], data[0]];
    let fs = [
        RecordFunction { symbol: sym("main"), record: read_v2(main_rec.as_slice()), tier: Tier::Fast },
        RecordFunction { symbol: sym("add_32"), record: read_v2(add_32_rec.as_slice()), tier: Tier::Fast },
    ];
    let fs_rev = [fs[1], fs[0]];
    let prog = program(&fs, &data, None);
    let prog_rev = program(&fs_rev, &data_rev, None);

    let mut elf_a = guard_bytes(CapVec::new());
    let mut elf_b = guard_bytes(CapVec::new());
    let result = with alloc = alloc { export_records_with_link_mode(&prog, Platform::LinuxArm64, ElfLinkMode::StaticPie, &mut elf_a) };
    let summary = match result {
        Ok(s) => s,
        Err(err) => panic!("export StaticPie AArch64 failed: {err}"),
    };
    let result = with alloc = alloc { export_records_with_link_mode(&prog_rev, Platform::LinuxArm64, ElfLinkMode::StaticPie, &mut elf_b) };
    if let Err(err) = result {
        panic!("repeat export StaticPie AArch64 failed: {err}");
    }
    assert_eq!(elf_a.as_slice(), elf_b.as_slice(), "StaticPie AArch64 ELF must be deterministic across input orders");
    assert_eq!(summary.imports, 0, "StaticPie ELF must have zero bound dynamic imports");

    let facts = match check::elf_static_pie(&elf_a) {
        Ok(f) => f,
        Err(err) => panic!("check::elf_static_pie failed: {err}"),
    };
    assert_eq!(facts.machine, elf::EM_AARCH64);
    assert!(!facts.has_interp);
    assert_eq!(facts.needed, 0);
    assert_eq!(facts.binds, 0);
    assert_eq!(facts.tls_relocs, 0);
    assert_eq!(facts.relative, 2, "PTR_TO_DATA and FN_PTR must emit 2 R_AARCH64_RELATIVE entries");
    assert_eq!(check::elf(&elf_a), Err(CheckError::Missing { what: "PT_INTERP" }));

    let (rela_vaddr, rela_len) = assert_elf_headers_zero_interp_zero_needed(&elf_a);
    assert_eq!(rela_len, 48, "2 * 24-byte Elf64_Rela entries");
    let desc_off = usize::try_from(facts.entry).unwrap_or(usize::MAX) + crate::start::STATIC_PIE_DESC_OFF_A64;
    assert_eq!(r64(&elf_a, desc_off), facts.entry);
    assert_eq!(r64(&elf_a, desc_off + 8), rela_vaddr);
    assert_eq!(r64(&elf_a, desc_off + 16), rela_len);
    assert_eq!(r64(&elf_a, desc_off + 24), 0);
    assert_eq!(r64(&elf_a, desc_off + 32), 0);

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        let code = run_static_pie_linux_a64("self-reloc-42", &elf_a, &[]);
        assert_eq!(code, 42, "StaticPie AArch64 binary must self-relocate PTR_TO_DATA + FN_PTR under ASLR and exit 42");
    }
}

/// End-to-end AArch64 static-PIE proof of `.init_array` execution AND `argc`/`argv` forwarding:
/// - `.init_array` constructor (`ctor`) writes `30` into writable static `ACCUM` (via relocated
///   `R_AARCH64_RELATIVE` initializer pointer).
/// - `main(argc, argv, envp)` returns `ACCUM + argc * 4`; invoked with 2 extra args (`argc = 3`),
///   exits with `30 + 12 = 42`!
#[test]
fn elf_static_pie_aarch64_init_array_and_argc_live() {
    let alloc = blaze_own::testing::heap().alloc();
    let accum_target = Target { space: Space::Static, symbol: sym("ACCUM") };
    let init_slot_sym = sym("INIT_SLOT");
    let init_slot_target = Target { space: Space::Static, symbol: init_slot_sym };

    const MOV_W1_30: u32 = 0x5280_03C1; // mov w1, #30
    const STR_X1_X0: u32 = 0xF900_0001; // str x1, [x0]
    const ADRP_X1: u32 = 0x9000_0001;
    const LDR_X1: u32 = 0xF940_0021;
    const LDR_X1_X1: u32 = 0xF940_0021; // ldr x1, [x1]
    const ADD_X0_X1_X0_LSL2: u32 = 0x8B00_0820; // add x0, x1, x0, lsl #2

    let ctor_rec = rec(&[ADRP_X0, LDR_X0, MOV_W1_30, STR_X1_X0, RET], &[(0, accum_target)], &[]);
    let main_rec = rec(&[ADRP_X1, LDR_X1, LDR_X1_X1, ADD_X0_X1_X0_LSL2, RET], &[(0, accum_target)], &[]);

    let init_words = [DataWord { at: 0, target: Some(func("ctor")), addend: 0 }];
    let data = [
        Data { target: accum_target, bytes: &ZERO_BYTES, align: 8, words: &[], outside: &[], place: DataPlace::Writable },
        Data { target: init_slot_target, bytes: &ZERO_BYTES, align: 8, words: &init_words, outside: &[], place: DataPlace::ReadOnly },
    ];
    let fs = [
        RecordFunction { symbol: sym("main"), record: read_v2(main_rec.as_slice()), tier: Tier::Fast },
        RecordFunction { symbol: sym("ctor"), record: read_v2(ctor_rec.as_slice()), tier: Tier::Fast },
    ];
    let inits = [InitStatic { symbol: init_slot_sym, priority: None }];
    let prog = RecordsProgramIn { inits: &inits, ..program(&fs, &data, None) };

    let mut elf_bytes = guard_bytes(CapVec::new());
    let result = with alloc = alloc { export_records_with_link_mode(&prog, Platform::LinuxArm64, ElfLinkMode::StaticPie, &mut elf_bytes) };
    if let Err(err) = result {
        panic!("export StaticPie with .init_array failed: {err}");
    }
    let facts = match check::elf_static_pie(&elf_bytes) {
        Ok(f) => f,
        Err(err) => panic!("check::elf_static_pie with .init_array failed: {err}"),
    };
    assert_eq!(facts.relative, 1, ".init_array entry emits 1 R_AARCH64_RELATIVE");
    assert!(matches!(facts.init_array, Some((_, 8))), "DT_INIT_ARRAY must hold 8-byte initializer pointer");
    assert_elf_headers_zero_interp_zero_needed(&elf_bytes);

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        let code = run_static_pie_linux_a64("init-argc-42", &elf_bytes, &["one", "two"]);
        assert_eq!(code, 42, "StaticPie must run .init_array (30) and forward argc=3 (30 + 3*4 = 42)");
    }
}

/// Static-PIE ELF with ZERO relocations and `Entry::RustMain` (omits `meta` `PT_LOAD` and `DT_RELA`,
/// skips the relocation loop cleanly, and exits `0` via raw `exit_group`).
#[test]
fn elf_static_pie_aarch64_zero_relocs_rust_main_live() {
    let alloc = blaze_own::testing::heap().alloc();
    let main_rec = rec(&[RET], &[], &[]);
    let fs = [RecordFunction { symbol: sym("main"), record: read_v2(main_rec.as_slice()), tier: Tier::Fast }];
    let prog = RecordsProgramIn { entry: Entry::RustMain { main: sym("main") }, ..program(&fs, &[], None) };

    let mut elf_bytes = guard_bytes(CapVec::new());
    let result = with alloc = alloc { export_records_with_link_mode(&prog, Platform::LinuxArm64, ElfLinkMode::StaticPie, &mut elf_bytes) };
    if let Err(err) = result {
        panic!("export zero-reloc StaticPie failed: {err}");
    }
    let facts = match check::elf_static_pie(&elf_bytes) {
        Ok(f) => f,
        Err(err) => panic!("check::elf_static_pie zero-reloc failed: {err}"),
    };
    assert_eq!((facts.relative, facts.binds, facts.needed, facts.has_interp), (0, 0, 0, false));
    let (rela_vaddr, rela_len) = assert_elf_headers_zero_interp_zero_needed(&elf_bytes);
    assert_eq!((rela_vaddr, rela_len), (0, 0));

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        let code = run_static_pie_linux_a64("zero-reloc-rust-main", &elf_bytes, &[]);
        assert_eq!(code, 0, "zero-reloc RustMain StaticPie must exit 0");
    }
}

/// Structural and machine-code verification of an x86-64 (`EM_X86_64`) static-PIE ELF:
/// zero `PT_INTERP`, zero `DT_NEEDED`, valid `R_X86_64_RELATIVE`-only `.rela.dyn`, deterministic
/// bytes across reversed input orders, and verified x86-64 `_start` self-relocation + `exit_group`
/// (syscall 231) instruction encoding and patched descriptor.
#[test]
fn elf_static_pie_x86_64_structural_and_encoding_verified() {
    let alloc = blaze_own::testing::heap().alloc();
    let make_x64_rec = |code: &[u8], relocs: &[(u32, RelocKind, Target, i64)]| -> RecordBytes<'static> {
        let mut r = Emitted::new_in(alloc);
        with alloc = alloc {
            r.code.extend_from_slice(code);
            for &(at, kind, target, addend) in relocs {
                let idx = r.target(target);
                r.relocs.push(Reloc { at, in_relro: false, kind, target: idx, addend });
            }
        }
        if let Err(err) = declare(&mut r, &TestDeclares) {
            panic!("declare x64 test record: {err}");
        }
        let sealed = match blaze_tier::record::seal_x86_64(r) {
            Ok(s) => s,
            Err(err) => panic!("seal x64 test record: {err}"),
        };
        encoded(&sealed, alloc)
    };

    let data_val_target = Target { space: Space::Static, symbol: sym("X64_DATA_VAL") };
    let ptr_to_data_target = Target { space: Space::Static, symbol: sym("X64_PTR_TO_DATA") };
    let fn_ptr_target = Target { space: Space::Static, symbol: sym("X64_FN_PTR") };

    // `helper(rdi) -> rax = rdi + 32`: `lea eax, [rdi + 32]; ret`
    let helper_rec = make_x64_rec(&[0x8D, 0x47, 0x20, 0xC3], &[]);
    // `main`: `mov eax, 42; ret` (plus RIP-rel ref to `X64_FN_PTR` so statics are reachable)
    let main_rec = make_x64_rec(
        &[
            0x48, 0x8D, 0x05, 0, 0, 0, 0, // lea rax, [rip + X64_FN_PTR] (disp at 3)
            0xB8, 0x2A, 0x00, 0x00, 0x00, // mov eax, 42
            0xC3,                         // ret
        ],
        &[(3, RelocKind::Pc32, fn_ptr_target, -4)],
    );

    let data_val_bytes = 10u64.to_le_bytes();
    let ptr_to_data_words = [DataWord { at: 0, target: Some(data_val_target), addend: 0 }];
    let fn_ptr_words = [DataWord { at: 0, target: Some(func("helper")), addend: 0 }];
    let data = [
        Data { target: data_val_target, bytes: &data_val_bytes, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly },
        Data { target: ptr_to_data_target, bytes: &ZERO_BYTES, align: 8, words: &ptr_to_data_words, outside: &[], place: DataPlace::ReadOnly },
        Data { target: fn_ptr_target, bytes: &ZERO_BYTES, align: 8, words: &fn_ptr_words, outside: &[], place: DataPlace::ReadOnly },
    ];
    let data_rev = [data[2], data[1], data[0]];
    let fs = [
        RecordFunction { symbol: sym("main"), record: read_v2(main_rec.as_slice()), tier: Tier::Fast },
        RecordFunction { symbol: sym("helper"), record: read_v2(helper_rec.as_slice()), tier: Tier::Fast },
    ];
    let fs_rev = [fs[1], fs[0]];
    let prog = program(&fs, &data, None);
    let prog_rev = program(&fs_rev, &data_rev, None);

    let mut elf_a = guard_bytes(CapVec::new());
    let mut elf_b = guard_bytes(CapVec::new());
    let result = with alloc = alloc { export_records_with_link_mode(&prog, Platform::LinuxX86_64, ElfLinkMode::StaticPie, &mut elf_a) };
    let summary = match result {
        Ok(s) => s,
        Err(err) => panic!("export StaticPie x86-64 failed: {err}"),
    };
    let result = with alloc = alloc { export_records_with_link_mode(&prog_rev, Platform::LinuxX86_64, ElfLinkMode::StaticPie, &mut elf_b) };
    if let Err(err) = result {
        panic!("repeat export StaticPie x86-64 failed: {err}");
    }
    assert_eq!(elf_a.as_slice(), elf_b.as_slice(), "StaticPie x86-64 ELF must be deterministic");
    assert_eq!(summary.imports, 0);

    let facts = match check::elf_x86_64_static_pie(&elf_a) {
        Ok(f) => f,
        Err(err) => panic!("check::elf_x86_64_static_pie failed: {err}"),
    };
    assert_eq!(facts.machine, elf::EM_X86_64);
    assert!(!facts.has_interp);
    assert_eq!(facts.needed, 0);
    assert_eq!(facts.binds, 0);
    assert_eq!(facts.relative, 2, "must emit 2 R_X86_64_RELATIVE entries");
    assert_eq!(check::elf_x86_64(&elf_a), Err(CheckError::Missing { what: "PT_INTERP" }));

    let (rela_vaddr, rela_len) = assert_elf_headers_zero_interp_zero_needed(&elf_a);
    assert_eq!(rela_len, 48);

    // Verify x86-64 `_start` self-relocation loop and raw `exit_group` (231) encoding at `facts.entry`.
    let entry_at = usize::try_from(facts.entry).unwrap_or(usize::MAX);
    assert_eq!(
        elf_a.get(entry_at..entry_at + 7),
        Some([0x4C, 0x8D, 0x05, 0xF9, 0xFF, 0xFF, 0xFF].as_slice()),
        "x86-64 _start must begin with `lea r8, [rip - 7]`"
    );
    assert_eq!(
        elf_a.get(entry_at + 0x30..entry_at + 0x34),
        Some([0x83, 0x78, 0x08, 0x08].as_slice()),
        "x86-64 _start must check `cmp dword ptr [rax + 8], R_X86_64_RELATIVE (8)`"
    );
    assert_eq!(
        elf_a.get(entry_at + 0x9B..entry_at + 0xA2),
        Some([0xB8, 0xE7, 0x00, 0x00, 0x00, 0x0F, 0x05].as_slice()),
        "x86-64 _start must invoke Linux exit_group syscall (`mov eax, 231; syscall`)"
    );
    let desc_off = entry_at + crate::start::STATIC_PIE_DESC_OFF_X64;
    assert_eq!(r64(&elf_a, desc_off), facts.entry);
    assert_eq!(r64(&elf_a, desc_off + 8), rela_vaddr);
    assert_eq!(r64(&elf_a, desc_off + 16), rela_len);
    assert_eq!(r64(&elf_a, desc_off + 24), 0);
    assert_eq!(r64(&elf_a, desc_off + 32), 0);
}

/// Negative soundness controls for `ElfLinkMode::StaticPie` (Rule 3 `no-fallback`):
/// - Unresolved external symbols (`exit`) are refused loudly by name on both AArch64 and x86-64.
/// - Non-Linux platform (`Platform::MacosArm64`) is refused loudly.
/// - `check::elf_static_pie` rejects `DynamicGlibc` ELFs and corrupted non-RELATIVE relocations.
#[test]
fn elf_static_pie_refusals_and_checker_controls() {
    let alloc = blaze_own::testing::heap().alloc();
    let (main, second) = tiny();
    let fs = functions(main.as_slice(), second.as_slice());
    let prog = program(&fs, &[], None);
    let mut out = guard_bytes(CapVec::new());

    // 1. AArch64 StaticPie refuses external `exit` loudly by name.
    let result = with alloc = alloc { export_records_with_link_mode(&prog, Platform::LinuxArm64, ElfLinkMode::StaticPie, &mut out) };
    let err_a64 = match result {
        Err(e) => e,
        Ok(_) => panic!("StaticPie AArch64 must refuse unresolved external symbol `exit`"),
    };
    assert!(matches!(err_a64, ExportError::StaticPieUnresolvedImport { symbol, .. } if symbol == sym("exit")));
    let mut msg_a64 = FixedString::<256>::new();
    if let Err(err) = write!(&mut msg_a64, "{err_a64}") {
        panic!("format error: {err}");
    }
    assert!(msg_a64.as_str().contains("`exit`"), "refusal message must name `exit`: {}", msg_a64.as_str());

    // 2. x86-64 StaticPie refuses external `exit` loudly by name.
    let x64_main = with alloc = alloc {
        let mut r = Emitted::new_in(alloc);
        r.code.extend_from_slice(&[0xFF, 0x15, 0, 0, 0, 0, 0xC3]); // call [rip + exit@GOTPCREL]; ret
        let idx = r.outside("exit");
        r.relocs.push(Reloc { at: 2, in_relro: false, kind: RelocKind::GotPc32, target: idx, addend: -4 });
        if let Err(err) = declare(&mut r, &TestDeclares) {
            panic!("declare x64 exit caller: {err}");
        }
        let sealed = match seal(r) {
            Ok(s) => s,
            Err(err) => panic!("seal x64 exit caller: {err}"),
        };
        encoded(&sealed, alloc)
    };
    let x64_fs = [RecordFunction { symbol: sym("main"), record: read_v2(x64_main.as_slice()), tier: Tier::Fast }];
    let x64_prog = program(&x64_fs, &[], None);
    let result = with alloc = alloc { export_records_with_link_mode(&x64_prog, Platform::LinuxX86_64, ElfLinkMode::StaticPie, &mut out) };
    let err_x64 = match result {
        Err(e) => e,
        Ok(_) => panic!("StaticPie x86-64 must refuse unresolved external symbol `exit`"),
    };
    assert!(matches!(err_x64, ExportError::StaticPieUnresolvedImport { symbol, .. } if symbol == sym("exit")));

    // 3. macOS refuses `ElfLinkMode::StaticPie` loudly.
    assert_eq!(
        with alloc = alloc { export_records_with_link_mode(&prog, Platform::MacosArm64, ElfLinkMode::StaticPie, &mut out) },
        Err(ExportError::StaticPieUnsupportedPlatform { platform: Platform::MacosArm64 }),
    );

    // 4. `check::elf_static_pie` rejects a `DynamicGlibc` ELF (contains `PT_INTERP`).
    let dyn_elf = exported(&prog, Platform::LinuxArm64);
    assert!(check::elf(&dyn_elf).is_ok());
    assert_eq!(
        check::elf_static_pie(&dyn_elf),
        Err(CheckError::Field { what: "PT_INTERP forbidden in StaticPie", value: 3 }),
    );

    // 5. Corrupting a `StaticPie` `.rela.dyn` entry from `R_AARCH64_RELATIVE` to `R_AARCH64_GLOB_DAT`
    //    must be rejected by `check::elf_static_pie`.
    let data_target = Target { space: Space::Static, symbol: sym("D") };
    let ptr_target = Target { space: Space::Static, symbol: sym("P") };
    let clean_main = rec(&[MOV_W0_42, RET], &[], &[]);
    let clean_fs = [RecordFunction { symbol: sym("main"), record: read_v2(clean_main.as_slice()), tier: Tier::Fast }];
    let ptr_words = [DataWord { at: 0, target: Some(data_target), addend: 0 }];
    let clean_data = [
        Data { target: data_target, bytes: &ZERO_BYTES, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly },
        Data { target: ptr_target, bytes: &ZERO_BYTES, align: 8, words: &ptr_words, outside: &[], place: DataPlace::ReadOnly },
    ];
    let clean_prog = program(&clean_fs, &clean_data, None);
    let mut corrupted = guard_bytes(CapVec::new());
    let result = with alloc = alloc { export_records_with_link_mode(&clean_prog, Platform::LinuxArm64, ElfLinkMode::StaticPie, &mut corrupted) };
    if let Err(err) = result {
        panic!("export clean StaticPie: {err}");
    }
    assert!(check::elf_static_pie(&corrupted).is_ok());
    // Locate the single `R_AARCH64_RELATIVE` entry via `PT_LOAD` mapping of `DT_RELA` and flip its r_type.
    let (rela_vaddr, _) = assert_elf_headers_zero_interp_zero_needed(&corrupted);
    let phoff = usize::try_from(r64(&corrupted, 32)).unwrap_or(usize::MAX);
    let phnum = usize::from(r16(&corrupted, 56));
    let mut rela_file_off = None;
    for k in 0..phnum {
        let off = phoff + 56 * k;
        if r32(&corrupted, off) == 1 {
            let p_offset = r64(&corrupted, off + 8);
            let p_vaddr = r64(&corrupted, off + 16);
            let p_filesz = r64(&corrupted, off + 32);
            if rela_vaddr >= p_vaddr && rela_vaddr + 24 <= p_vaddr + p_filesz {
                rela_file_off = Some(usize::try_from(p_offset + (rela_vaddr - p_vaddr)).unwrap_or(usize::MAX));
            }
        }
    }
    let Some(rela_at) = rela_file_off else {
        panic!("could not map DT_RELA in StaticPie ELF");
    };
    let bad_info = ((1u64 << 32) | elf::R_AARCH64_GLOB_DAT).to_le_bytes();
    if let Some(slot) = corrupted.get_mut(rela_at + 8..rela_at + 16) {
        slot.copy_from_slice(&bad_info);
    }
    assert_eq!(
        check::elf_static_pie(&corrupted),
        Err(CheckError::Field { what: "StaticPie non-RELATIVE relocation type", value: elf::R_AARCH64_GLOB_DAT }),
    );
}
