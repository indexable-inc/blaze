//! The tests of export at the optimized tier (optimized.rs): today's export programs, their
//! records brought into `bzcode02` by `v1_to_v2` (blaze-tier's `from_v1`), written byte for byte
//! as `export` writes them (whose file the smoke example runs: exit status 42); a `bzcode02`
//! record whose calls are `Branch26` placed with direct `bl`s and one stub for a C name; a poll
//! removed with its page left unbound. Each test prints the line its doc comment names.

use blaze_code::a64::{adrp_ldr_target, bl_target, read32};
use blaze_code::record::{CodeRecord, CodeView, Site, SiteKind, Space, Symbol, Target};
use blaze_own::{AVec, Alloc, Vec};
use blaze_tier::record::{Declare, DeclaredKind, Declares, Emitted, LoopHeader, Poll, Reloc, RelocKind, declare, encode, read, seal};

use crate::check;
use crate::export::{
    DeltaResult, export, export_records, export_records_par, export_records_par_macho_delta,
    export_records_par_with_slots, v1_to_v2,
};
use crate::input::{
    Data, DataPlace, DataWord, Entry, Function, Panic, Platform, Profile, ProgramIn,
    RecordFunction, RecordsProgramIn, Tier, TlsRuntime,
};
use crate::layout::{Member, lay_out};
use crate::macho;
use crate::tests::ThreadExportRunner;

const STP: u32 = 0xA9BF_7BFD;
const MOV_FP: u32 = 0x9100_03FD;
const LDP: u32 = 0xA8C1_7BFD;
const RET: u32 = 0xD65F_03C0;
const ADRP_X16: u32 = 0x9000_0010;
const LDR_X16: u32 = 0xF940_0210;
const BLR_X16: u32 = 0xD63F_0200;
const ADRP_X0: u32 = 0x9000_0000;
const LDR_X0: u32 = 0xF940_0000;
const LDR_W0_X0: u32 = 0xB940_0000;
const MOV_W0_42: u32 = 0x5280_0540;
const NOP: u32 = 0xD503_201F;
const BL_0: u32 = 0x9400_0000;
const LDR_XZR_X16: u32 = 0xF940_021F;
const BR_X16: u32 = 0xD61F_0200;

fn sym(name: &str) -> Symbol {
    Symbol::of_name(name)
}

fn func(name: &str) -> Target {
    Target { space: Space::Func, symbol: sym(name) }
}

/// A sealed, encoded `bzcode01` record (as tests.rs builds them).
fn rec(code: &[u32], sites: &[(u32, SiteKind, Target)], outside: &[(u32, &str)]) -> AVec<'static, u8> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut r = CodeRecord::new_in(alloc);
    for &inst in code {
        r.code.extend_from_slice(&inst.to_le_bytes());
    }
    for &(at, kind, target) in sites {
        let index = r.target(target);
        r.sites.push(Site { at, kind, target: index, addend: 0 });
    }
    for &(at, name) in outside {
        let index = r.outside(name);
        r.sites.push(Site { at, kind: SiteKind::Call, target: index, addend: 0 });
    }
    let mut out = Vec::new_in(alloc);
    r.seal().unwrap().encode(&mut out);
    out
}

/// These tests' declarer: each in-program target declared by its space (the export reads no
/// declared row; the section is blaze-tier declared_tests.rs's subject).
struct BySpace;

impl Declares for BySpace {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        let d = |kind, name: &'static [u8]| Some(Declare { kind, item: 1, name });
        match t.space {
            Space::Func => d(DeclaredKind::Instance, b"an instance"),
            Space::Static => d(DeclaredKind::Static, b""),
            Space::Vtable => d(DeclaredKind::Vtable, b"a vtable"),
            Space::Tls => d(DeclaredKind::ThreadLocal, b""),
            Space::Outside | Space::WeakOutside => None,
        }
    }
}

/// `v1`'s record in `bzcode03`, encoded.
fn v2(v1: &[u8]) -> AVec<'static, u8> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Vec::new_in(alloc);
    v1_to_v2(CodeView::read(v1).unwrap(), &BySpace, &mut out, alloc).unwrap();
    out
}

/// A sealed, encoded `bzcode03` record of `e`.
fn sealed(e: Emitted<'static>) -> AVec<'static, u8> {
    let mut e = e;
    declare(&mut e, &BySpace).unwrap();
    let mut out = Vec::new_in(blaze_own::testing::heap().alloc());
    encode(&seal(e).unwrap(), &mut out);
    out
}

fn code_of(e: &mut Emitted<'_>, code: &[u32]) {
    for &inst in code {
        e.code.extend_from_slice(&inst.to_le_bytes());
    }
}

fn records_prog<'r>(
    name: &'r str,
    functions: &'r [RecordFunction<'r>],
    data: &'r [Data<'r>],
    entry: Entry,
    panic: Panic,
    tls: Option<TlsRuntime>,
    profile: Option<Profile<'r>>,
) -> RecordsProgramIn<'r> {
    RecordsProgramIn {
        name,
        functions,
        data,
        entry,
        panic,
        personality: None,
        tls,
        profile,
        natives: None,
        exports: &[],
        inits: &[],
        bootstrap_init: None,
        symbol_names: &[],
        producer: None,
    }
}

/// Exports `v1` records both ways: the legacy `ProgramIn` adapter `export`, and direct
/// `export_records` over the same records converted to `bzcode10`.
fn both(named: &[(&str, &[u8])], data: &[Data<'_>], platform: Platform) -> (AVec<'static, u8>, AVec<'static, u8>) {
    let alloc = blaze_own::testing::heap().alloc();
    let mut v1s: AVec<'_, Function<'_>> = Vec::new_in(alloc);
    for &(name, bytes) in named {
        v1s.push(Function { symbol: sym(name), record: CodeView::read(bytes).unwrap(), tier: Tier::Fast });
    }
    let program = ProgramIn { name: "tiny", functions: &v1s, data, entry: Entry::CMain { main: sym("main") }, panic: Panic::Unwind, personality: None, tls: None, profile: None, natives: None, exports: &[], inits: &[], bootstrap_init: None, symbol_names: &[], producer: None };
    let mut today = Vec::new_in(alloc);
    export(&program, platform, &mut today, alloc).unwrap();
    let mut converted: AVec<'_, AVec<'static, u8>> = Vec::new_in(alloc);
    for &(_, bytes) in named {
        converted.push(v2(bytes));
    }
    let mut v2s: AVec<'_, RecordFunction<'_>> = Vec::new_in(alloc);
    for (k, &(name, _)) in named.iter().enumerate() {
        v2s.push(RecordFunction { symbol: sym(name), record: read(&converted[k]).unwrap(), tier: Tier::Fast });
    }
    let program = records_prog("tiny", &v2s, data, Entry::CMain { main: sym("main") }, Panic::Unwind, None, None);
    let mut optimized = Vec::new_in(alloc);
    export_records(&program, platform, &mut optimized, alloc).unwrap();
    (today, optimized)
}

/// Today's export programs (tests.rs's tiny program on both platforms, its static-and-vtable
/// program on macOS), their records converted to `bzcode02`: the optimized path writes the same
/// file byte for byte, so it runs as today's does (export_smoke: "exported file exited with
/// status 42"). A wrong relaxation (an `adrp` left where `export` writes a `nop`, a load made a
/// call), a lost stub or GOT word, or a different order fails the equality. Prints
/// `optimized: today's programs from bzcode02 records: macho <N> bytes, elf <M> bytes, data <D> bytes, each equal to export's`.
#[test]
fn optimized_equals_export_for_converted_records() {
    let main = rec(
        &[STP, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, ADRP_X16, LDR_X16, BLR_X16, LDP, RET],
        &[(8, SiteKind::Call, func("second"))],
        &[(20, "exit")],
    );
    let second = rec(&[MOV_W0_42, RET], &[], &[]);
    let tiny: [(&str, &[u8]); 2] = [("main", &main), ("second", &second)];
    let (a, b) = both(&tiny, &[], Platform::MacosArm64);
    assert_eq!(&a[..], &b[..], "the Mach-O files differ");
    check::macho(&b).unwrap();
    let (c, d) = both(&tiny, &[], Platform::LinuxArm64);
    assert_eq!(&c[..], &d[..], "the ELF files differ");
    check::elf(&d).unwrap();

    let st = Target { space: Space::Static, symbol: sym("ANSWER") };
    let vt = Target { space: Space::Vtable, symbol: sym("VTABLE") };
    let reader = rec(&[ADRP_X0, LDR_X0, LDR_W0_X0, RET], &[(0, SiteKind::Load, st)], &[]);
    let answer = 42u64.to_le_bytes();
    let table = [0u8; 8];
    let words = [DataWord { at: 0, target: Some(func("main")), addend: 0 }];
    let data = [
        Data { target: st, bytes: &answer, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly },
        Data { target: vt, bytes: &table, align: 8, words: &words, outside: &[], place: DataPlace::ReadOnly },
    ];
    let (e, f) = both(&[("main", &reader)], &data, Platform::MacosArm64);
    assert_eq!(&e[..], &f[..], "the Mach-O files with data differ");
    println!(
        "optimized: today's programs from bzcode02 records: macho {} bytes, elf {} bytes, data {} bytes, each equal to export's",
        b.len(),
        d.len(),
        f.len()
    );
}

/// A `bzcode02` record as the optimized tier makes it: `main` calls `second` and the C library's
/// `exit` by `bl` (`Branch26`). `second` is reached by a direct `bl`; `exit` by a `bl` to its one
/// stub, whose GOT pair reads `exit`'s word; the file passes the Mach-O checker with one bind.
/// Without the stub the `bl` would have no address to reach. Prints
/// `optimized: main calls second by bl, exit by bl to its stub at <S>, which reads the GOT word at <G>; 1 bind`.
#[test]
fn branch_calls_are_direct_and_c_names_get_one_stub() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut m = Emitted::new_in(alloc);
    code_of(&mut m, &[STP, MOV_FP, BL_0, BL_0, LDP, RET]);
    m.targets.push(func("second"));
    m.targets.push(Target { space: Space::Outside, symbol: sym("exit") });
    m.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::Branch26, target: 0, addend: 0 });
    m.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::Branch26, target: 1, addend: 0 });
    m.text.extend_from_slice(b"exit");
    m.names.push((sym("exit"), 0, 4));
    let main = sealed(m);
    let mut s = Emitted::new_in(alloc);
    code_of(&mut s, &[MOV_W0_42, RET]);
    let second = sealed(s);
    let members = [
        Member { symbol: sym("main"), record: read(&main).unwrap(), tier: Some(Tier::Optimized) },
        Member { symbol: sym("second"), record: read(&second).unwrap(), tier: Some(Tier::Optimized) },
    ];
    let laid = lay_out(&members, &[], sym("main"), None, macho::plan(), 0, alloc).unwrap();
    let home = |name: &str| laid.placed.iter().find(|p| p.symbol == sym(name)).unwrap().at;
    let (mh, sh) = (home("main"), home("second"));
    let at = |pc: u64| read32(&laid.text, pc - laid.text_at);
    assert_eq!(bl_target(at(mh + 8), mh + 8), Some(sh));
    let stub = bl_target(at(mh + 12), mh + 12).unwrap();
    assert_eq!(stub % 16, 0);
    assert_eq!(adrp_ldr_target(at(stub), at(stub + 4), stub), Some(laid.got_at));
    assert_eq!(at(stub + 8), BR_X16);
    assert_eq!(laid.imports.len(), 1);
    assert_eq!(laid.imports[0].name, "exit");

    let fs = [
        RecordFunction { symbol: sym("main"), record: read(&main).unwrap(), tier: Tier::Optimized },
        RecordFunction { symbol: sym("second"), record: read(&second).unwrap(), tier: Tier::Optimized },
    ];
    let program = records_prog("tiny", &fs, &[], Entry::CMain { main: sym("main") }, Panic::Unwind, None, None);
    let mut file = Vec::new_in(alloc);
    let summary = export_records(&program, Platform::MacosArm64, &mut file, alloc).unwrap();
    assert_eq!((summary.optimized, summary.fast), (2, 0));
    let facts = check::macho(&file).unwrap();
    assert_eq!(facts.binds, 1);

    // Parallel export matches sequential export byte-for-byte.
    let mut file_par = Vec::new_in(alloc);
    let runner = ThreadExportRunner::new_forced(4);
    export_records_par(&program, Platform::MacosArm64, &mut file_par, alloc, &runner).unwrap();
    assert_eq!(file.as_slice(), file_par.as_slice());

    println!(
        "optimized: main calls second by bl, exit by bl to its stub at {stub:#x}, which reads the GOT word at {:#x}; {} bind",
        laid.got_at, facts.binds
    );
}

/// A loop's poll (`adrp x16, poll@PAGE; ldr xzr, [x16, poll@PAGEOFF]`, its relocations naming
/// the runtime's poll page as a C name) becomes two `nop`s and the page is not bound: an exported
/// file never tiers up. Kept, the poll would name a page no loader can bind. Prints
/// `optimized: the poll is two nops and its page is not bound (0 imports)`.
#[test]
fn polls_are_removed_and_their_page_is_not_bound() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut m = Emitted::new_in(alloc);
    code_of(&mut m, &[MOV_W0_42, ADRP_X16, LDR_XZR_X16, RET]);
    m.targets.push(Target { space: Space::Outside, symbol: sym("blaze_poll_page") });
    m.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::Page21, target: 0, addend: 0 });
    m.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::PageOff12 { scale: 3 }, target: 0, addend: 0 });
    m.loops.push(LoopHeader { at: 0, first: 0, count: 0 });
    m.polls.push(Poll { at: 4, header: 0 });
    m.text.extend_from_slice(b"blaze_poll_page");
    m.names.push((sym("blaze_poll_page"), 0, 15));
    let main = sealed(m);
    let members = [Member { symbol: sym("main"), record: read(&main).unwrap(), tier: Some(Tier::Optimized) }];
    let laid = lay_out(&members, &[], sym("main"), None, macho::plan(), 0, alloc).unwrap();
    let at = |pc: u64| read32(&laid.text, pc - laid.text_at);
    assert_eq!((at(laid.entry + 4), at(laid.entry + 8)), (NOP, NOP));
    assert_eq!(laid.imports.len(), 0);
    println!("optimized: the poll is two nops and its page is not bound ({} imports)", laid.imports.len());
}

/// Rust `Space::Tls` exported from `bzcode02` records via `export_optimized` matches `export`
/// byte-for-byte on both Mach-O arm64 and ELF arm64 (initialized + zeroed TLS + relro word).
#[test]
fn optimized_equals_export_with_rust_tls() {
    let alloc = blaze_own::testing::heap().alloc();
    let desc_sym = sym("TLS_DESC");
    let ender_sym = sym("tls_ender");
    let desc_target = Target { space: Space::Static, symbol: desc_sym };
    let tls_init = Target { space: Space::Tls, symbol: sym("TLS_INIT") };
    let tls_zero = Target { space: Space::Tls, symbol: sym("TLS_ZERO") };
    let main_v1 = {
        let mut r = CodeRecord::new_in(alloc);
        for inst in [ADRP_X0, LDR_X0, ADRP_X0, LDR_X0, ADRP_X0, LDR_X0, MOV_W0_42, RET] {
            r.code.extend_from_slice(&inst.to_le_bytes());
        }
        r.relro.resize(8, 0);
        let i_desc = r.target(desc_target);
        let i_init = r.target(tls_init);
        let i_zero = r.target(tls_zero);
        r.sites.push(Site { at: 0, kind: SiteKind::Load, target: i_desc, addend: 0 });
        r.sites.push(Site { at: 8, kind: SiteKind::Load, target: i_init, addend: 0 });
        r.sites.push(Site { at: 16, kind: SiteKind::Load, target: i_zero, addend: 0 });
        r.words.push(blaze_code::record::Word { at: 0, target: i_init, addend: 3 });
        let mut out = Vec::new_in(alloc);
        r.seal().unwrap().encode(&mut out);
        out
    };
    let ender_v1 = rec(&[RET], &[], &[]);
    let main_v2 = v2(&main_v1);
    let ender_v2 = v2(&ender_v1);
    let init_bytes = 40u64.to_le_bytes();
    let data = [
        Data { target: tls_init, bytes: &init_bytes, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly },
        Data { target: tls_zero, bytes: &[], align: 16, words: &[], outside: &[], place: DataPlace::Zeroed { len: 16 } },
    ];
    let tls = Some(TlsRuntime { descriptor: desc_sym, ender: ender_sym });
    let v1_funcs = [
        Function { symbol: sym("main"), record: CodeView::read(&main_v1).unwrap(), tier: Tier::Fast },
        Function { symbol: ender_sym, record: CodeView::read(&ender_v1).unwrap(), tier: Tier::Fast },
    ];
    let v2_funcs = [
        RecordFunction { symbol: sym("main"), record: read(&main_v2).unwrap(), tier: Tier::Fast },
        RecordFunction { symbol: ender_sym, record: read(&ender_v2).unwrap(), tier: Tier::Fast },
    ];
    let prog_v1 = ProgramIn {
        name: "tls-opt",
        functions: &v1_funcs,
        data: &data,
        entry: Entry::CMain { main: sym("main") },
        panic: Panic::Unwind,
        personality: None,
        tls,
        profile: None,
        natives: None,
        exports: &[],
        inits: &[],
        bootstrap_init: None,
        symbol_names: &[],
        producer: None,
    };
    let prog_v2 = records_prog("tls-opt", &v2_funcs, &data, Entry::CMain { main: sym("main") }, Panic::Unwind, tls, None);
    for platform in [Platform::MacosArm64, Platform::LinuxArm64] {
        let mut a = Vec::new_in(alloc);
        let mut b = Vec::new_in(alloc);
        export(&prog_v1, platform, &mut a, alloc).unwrap();
        export_records(&prog_v2, platform, &mut b, alloc).unwrap();
        assert_eq!(&a[..], &b[..], "export and export_records must match byte-for-byte with Rust TLS on {platform:?}");
        match platform {
            Platform::MacosArm64 => {
                let facts = check::macho(&b).unwrap();
                assert!(matches!(facts.mod_init, Some((_, 8))));
            }
            Platform::LinuxArm64 | Platform::LinuxX86_64 => {
                let facts = check::elf(&b).unwrap();
                assert_eq!(facts.tls, Some((0, 16, 16)));
            }
        }
    }
}

/// PGO C3 call-chain clustering + hot/cold partitioning + tail-call `b` (`Branch26`) patching:
/// given hot profile `[hot_a, hot_b, hot_c]` where `hot_a` tail-calls `hot_c` directly via `b`
/// (`0x1400_0000`, `Branch26`), `lay_out_records` clusters `hot_c` immediately after `hot_a`
/// (before unrelated `hot_b`), partitions all hot functions before cold `main`/`cold_err`, and
/// patches the `b` tail-call displacement to `hot_c`'s exact address in valid Mach-O & ELF outputs.
#[test]
fn pgo_c3_hot_chain_clustering_and_tail_call_branch26() {
    const B_0: u32 = 0x1400_0000;
    const MOV_W0_1: u32 = 0x5280_0020;
    const MOV_W0_2: u32 = 0x5280_0040;
    const MOV_W0_3: u32 = 0x5280_0060;
    let alloc = blaze_own::testing::heap().alloc();

    // `main` (cold entry) calls `hot_a` and `cold_err`.
    let mut main_e = Emitted::new_in(alloc);
    code_of(&mut main_e, &[STP, MOV_FP, BL_0, BL_0, LDP, RET]);
    main_e.targets.push(func("hot_a"));
    main_e.targets.push(func("cold_err"));
    main_e.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::Branch26, target: 0, addend: 0 });
    main_e.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::Branch26, target: 1, addend: 0 });
    let main = sealed(main_e);

    // `hot_a` tail-calls `hot_c` via direct `b` (`Branch26`).
    let mut hot_a_e = Emitted::new_in(alloc);
    code_of(&mut hot_a_e, &[B_0]);
    hot_a_e.targets.push(func("hot_c"));
    hot_a_e.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::Branch26, target: 0, addend: 0 });
    let hot_a = sealed(hot_a_e);

    let mut hot_b_e = Emitted::new_in(alloc);
    code_of(&mut hot_b_e, &[MOV_W0_1, RET]);
    let hot_b = sealed(hot_b_e);

    let mut hot_c_e = Emitted::new_in(alloc);
    code_of(&mut hot_c_e, &[MOV_W0_2, RET]);
    let hot_c = sealed(hot_c_e);

    let mut cold_e = Emitted::new_in(alloc);
    code_of(&mut cold_e, &[MOV_W0_3, RET]);
    let cold_err = sealed(cold_e);

    let members = [
        Member { symbol: sym("main"), record: read(&main).unwrap(), tier: Some(Tier::Optimized) },
        Member { symbol: sym("hot_a"), record: read(&hot_a).unwrap(), tier: Some(Tier::Optimized) },
        Member { symbol: sym("hot_b"), record: read(&hot_b).unwrap(), tier: Some(Tier::Optimized) },
        Member { symbol: sym("hot_c"), record: read(&hot_c).unwrap(), tier: Some(Tier::Optimized) },
        Member { symbol: sym("cold_err"), record: read(&cold_err).unwrap(), tier: Some(Tier::Optimized) },
    ];
    let hot = [sym("hot_a"), sym("hot_b"), sym("hot_c")];
    let profile = Profile { digest: [0x5A; 32], hot: &hot };
    let laid = lay_out(&members, &[], sym("main"), Some(profile), macho::plan(), 0, alloc).unwrap();
    let syms: Vec<Symbol, _> = {
        let mut v = Vec::new_in(alloc);
        for p in laid.placed.iter() {
            v.push(p.symbol);
        }
        v
    };
    // C3 clusters `hot_a -> hot_c` tightly before unrelated `hot_b`, and all hot before cold!
    assert_eq!(syms[0], sym("hot_a"));
    assert_eq!(syms[1], sym("hot_c"));
    assert_eq!(syms[2], sym("hot_b"));
    assert!(syms[3] == sym("main") || syms[3] == sym("cold_err"));
    assert!(syms[4] == sym("main") || syms[4] == sym("cold_err"));

    // Verify the `b` tail-call instruction in `hot_a` reaches `hot_c` directly!
    let ha_at = laid.placed[0].at;
    let hc_at = laid.placed[1].at;
    let b_word = read32(&laid.text, ha_at - laid.text_at);
    assert_eq!(b_word >> 26, 0b000101, "tail call must remain an unconditional `b` (not `bl`)");
    let imm26 = (((b_word & 0x03FF_FFFF) as i32) << 6) >> 6;
    assert_eq!((ha_at as i64 + i64::from(imm26) * 4) as u64, hc_at);

    // Export both Mach-O and ELF images with this PGO profile and check both!
    let fs = [
        RecordFunction { symbol: sym("main"), record: read(&main).unwrap(), tier: Tier::Optimized },
        RecordFunction { symbol: sym("hot_a"), record: read(&hot_a).unwrap(), tier: Tier::Optimized },
        RecordFunction { symbol: sym("hot_b"), record: read(&hot_b).unwrap(), tier: Tier::Optimized },
        RecordFunction { symbol: sym("hot_c"), record: read(&hot_c).unwrap(), tier: Tier::Optimized },
        RecordFunction { symbol: sym("cold_err"), record: read(&cold_err).unwrap(), tier: Tier::Optimized },
    ];
    let program = records_prog("pgo_c3", &fs, &[], Entry::CMain { main: sym("main") }, Panic::Abort, None, Some(profile));
    let mut macho_out = Vec::new_in(alloc);
    export_records(&program, Platform::MacosArm64, &mut macho_out, alloc).unwrap();
    check::macho(&macho_out).unwrap();
    let mut elf_out = Vec::new_in(alloc);
    export_records(&program, Platform::LinuxArm64, &mut elf_out, alloc).unwrap();
    check::elf(&elf_out).unwrap();

    // Verify `export_records_par_with_slots` + `export_records_par_macho_delta` works natively on `Branch26` records!
    let mut base_out = Vec::new_in(alloc);
    let runner = ThreadExportRunner::new_forced(2);
    let (_, _, slots) = export_records_par_with_slots(&program, Platform::MacosArm64, &mut base_out, alloc, &runner).unwrap();
    let slots = slots.expect("macOS slot table");
    assert_eq!(base_out.as_slice(), macho_out.as_slice());
    let mut hot_c_new = Emitted::new_in(alloc);
    code_of(&mut hot_c_new, &[MOV_W0_42, RET]);
    let hot_c_new_bytes = sealed(hot_c_new);
    let delta = export_records_par_macho_delta(
        base_out.as_slice(),
        &slots,
        &[(sym("hot_c"), read(&hot_c_new_bytes).unwrap())],
        alloc,
        &runner,
    )
    .unwrap();
    match delta {
        DeltaResult::Patched { bytes, .. } => {
            check::macho(&bytes).expect("delta-patched bzcode10 Mach-O must validate");
        }
        DeltaResult::RequiresFullLink(why) => panic!("expected bzcode10 delta patch to succeed, got {why}"),
    }
}

/// System V AMD64 (`Platform::LinuxX86_64`) ELF64 export via `export_optimized`:
/// - `e_machine == EM_X86_64 (62)`, `PT_INTERP == "/lib64/ld-linux-x86-64.so.2\0"`
/// - direct `call rel32` (`RelocKind::Pc32`) to internal `helper`
/// - `GOTPCRELX` relaxations: `call [rip+disp32]` -> `nop; call rel32` (`90 E8`),
///   `jmp [rip+disp32]` -> `nop; jmp rel32` (`90 E9`), `mov rax, [rip+disp32]` -> `lea rax, [rip+disp32]` (`48 8D`)
/// - external `call rel32` (`exit`) routed through a 16-byte x86-64 PLT stub (`FF 25 <disp32>`) -> GOT (`R_X86_64_GLOB_DAT = 6`)
/// - `DataWord` internal rebase (`R_X86_64_RELATIVE = 8`) and external data symbol (`R_X86_64_64 = 1`)
/// - bit-for-bit determinism across repeated exports and reversed function input order
/// - `Entry::RustMain`, `Entry::LangStart`, and Variant II `PT_TLS` + `tls_init`!
#[test]
fn x86_64_elf_export_is_deterministic_and_structurally_valid() {
    use crate::elf;

    let alloc = blaze_own::testing::heap().alloc();
    let st = Target { space: Space::Static, symbol: sym("ANSWER") };
    let vt = Target { space: Space::Vtable, symbol: sym("VTABLE") };
    let ext_exit = Target { space: Space::Outside, symbol: sym("exit") };
    let ext_stdout = Target { space: Space::Outside, symbol: sym("stdout") };

    let mut m = Emitted::new_in(alloc);
    m.code.extend_from_slice(&[
        0x55, // 0: push rbp
        0x48, 0x89, 0xE5, // 1: mov rbp, rsp
        0xE8, 0, 0, 0, 0, // 4: call helper (Pc32 disp at 5)
        0xFF, 0x15, 0, 0, 0, 0, // 9: call [rip + tail_fn@GOTPCREL] (GotPc32 disp at 11 -> relax 90 E8)
        0x48, 0x8B, 0x05, 0, 0, 0, 0, // 15: mov rax, [rip + ANSWER@GOTPCREL] (GotPc32 disp at 18 -> relax 48 8D)
        0xE8, 0, 0, 0, 0, // 22: call exit (Pc32 disp at 23 -> PLT stub)
        0x5D, // 27: pop rbp
        0xC3, // 28: ret
    ]);
    m.targets.push(func("helper"));
    m.targets.push(func("tail_fn"));
    m.targets.push(st);
    m.targets.push(ext_exit);
    m.relocs.push(Reloc { at: 5, in_relro: false, kind: RelocKind::Pc32, target: 0, addend: -4 });
    m.relocs.push(Reloc { at: 11, in_relro: false, kind: RelocKind::GotPc32, target: 1, addend: -4 });
    m.relocs.push(Reloc { at: 18, in_relro: false, kind: RelocKind::GotPc32, target: 2, addend: -4 });
    m.relocs.push(Reloc { at: 23, in_relro: false, kind: RelocKind::Pc32, target: 3, addend: -4 });
    m.text.extend_from_slice(b"exit");
    m.names.push((sym("exit"), 0, 4));
    let main_rec = sealed(m);

    let mut h = Emitted::new_in(alloc);
    h.code.extend_from_slice(&[0xB8, 42, 0, 0, 0, 0xC3]); // mov eax, 42; ret
    let helper_rec = sealed(h);

    let mut tf = Emitted::new_in(alloc);
    tf.code.extend_from_slice(&[0xFF, 0x25, 0, 0, 0, 0]); // jmp [rip + helper@GOTPCREL] -> relax 90 E9
    tf.targets.push(func("helper"));
    tf.relocs.push(Reloc { at: 2, in_relro: false, kind: RelocKind::GotPc32, target: 0, addend: -4 });
    let tail_rec = sealed(tf);

    let answer_bytes = 42u64.to_le_bytes();
    let vtable_bytes = [0u8; 16];
    let vt_words = [
        DataWord { at: 0, target: Some(func("helper")), addend: 0 },
        DataWord { at: 8, target: Some(ext_stdout), addend: 0 },
    ];
    let vt_outside = [(sym("stdout"), "stdout")];
    let data = [
        Data { target: st, bytes: &answer_bytes, align: 8, words: &[], outside: &[], place: DataPlace::ReadOnly },
        Data { target: vt, bytes: &vtable_bytes, align: 8, words: &vt_words, outside: &vt_outside, place: DataPlace::ReadOnly },
    ];

    let members = [
        Member { symbol: sym("main"), record: read(&main_rec).unwrap(), tier: Some(Tier::Optimized) },
        Member { symbol: sym("helper"), record: read(&helper_rec).unwrap(), tier: Some(Tier::Optimized) },
        Member { symbol: sym("tail_fn"), record: read(&tail_rec).unwrap(), tier: Some(Tier::Optimized) },
    ];
    let laid = lay_out(&members, &data, sym("main"), None, elf::plan_x86_64(), 0, alloc).unwrap();
    let home = |name: &str| laid.placed.iter().find(|p| p.symbol == sym(name)).unwrap().at;
    let (mh, hh, th) = (home("main"), home("helper"), home("tail_fn"));
    let ans_at = laid.data_home(st).unwrap();
    let read_i32 = |pc: u64| -> i32 {
        let off = usize::try_from(pc - laid.text_at).unwrap();
        i32::from_le_bytes([laid.text[off], laid.text[off + 1], laid.text[off + 2], laid.text[off + 3]])
    };
    let rip_target = |disp_pc: u64| -> u64 { (disp_pc + 4).wrapping_add_signed(i64::from(read_i32(disp_pc))) };

    // Verify direct call, relaxed call, relaxed mov->lea, relaxed tail jmp, and PLT stub.
    assert_eq!(rip_target(mh + 5), hh, "direct Pc32 call must reach helper");
    let call_relax_off = usize::try_from(mh + 9 - laid.text_at).unwrap();
    assert_eq!(&laid.text[call_relax_off..call_relax_off + 2], &[0x90, 0xE8], "GotPc32 call relaxed to nop+call rel32");
    assert_eq!(rip_target(mh + 11), th, "relaxed GotPc32 call must reach tail_fn");
    let mov_relax_off = usize::try_from(mh + 15 - laid.text_at).unwrap();
    assert_eq!(&laid.text[mov_relax_off..mov_relax_off + 3], &[0x48, 0x8D, 0x05], "GotPc32 mov relaxed to lea");
    assert_eq!(rip_target(mh + 18), ans_at, "relaxed GotPc32 lea must reach ANSWER");
    let tail_relax_off = usize::try_from(th - laid.text_at).unwrap();
    assert_eq!(&laid.text[tail_relax_off..tail_relax_off + 2], &[0x90, 0xE9], "GotPc32 jmp relaxed to nop+jmp rel32");
    assert_eq!(rip_target(th + 2), hh, "relaxed GotPc32 jmp must reach helper");

    let exit_stub = rip_target(mh + 23);
    assert_eq!(exit_stub % 16, 0, "x86-64 PLT stub must be 16-byte aligned");
    let stub_off = usize::try_from(exit_stub - laid.text_at).unwrap();
    assert_eq!(&laid.text[stub_off..stub_off + 2], &[0xFF, 0x25], "x86-64 PLT stub must be jmp [rip+disp32]");
    let exit_got = rip_target(exit_stub + 2);
    let exit_idx = laid.imports.iter().position(|it| it.name == "exit").unwrap();
    assert_eq!(exit_got, laid.got_at + 8 * u64::try_from(exit_idx).unwrap());

    // Full ELF64 export: determinism across repeat + reversed input order + parallel runner.
    let fs = [
        RecordFunction { symbol: sym("main"), record: read(&main_rec).unwrap(), tier: Tier::Optimized },
        RecordFunction { symbol: sym("helper"), record: read(&helper_rec).unwrap(), tier: Tier::Optimized },
        RecordFunction { symbol: sym("tail_fn"), record: read(&tail_rec).unwrap(), tier: Tier::Optimized },
    ];
    let fs_rev = [fs[2], fs[1], fs[0]];
    let prog = records_prog("tiny_x64", &fs, &data, Entry::CMain { main: sym("main") }, Panic::Unwind, None, None);
    let prog_rev = RecordsProgramIn { functions: &fs_rev, ..prog };
    let mut out1 = Vec::new_in(alloc);
    let mut out2 = Vec::new_in(alloc);
    let mut out3 = Vec::new_in(alloc);
    let summary = export_records(&prog, Platform::LinuxX86_64, &mut out1, alloc).unwrap();
    let runner = ThreadExportRunner::new_forced(4);
    export_records_par(&prog, Platform::LinuxX86_64, &mut out2, alloc, &runner).unwrap();
    export_records(&prog_rev, Platform::LinuxX86_64, &mut out3, alloc).unwrap();
    assert_eq!(out1.as_slice(), out2.as_slice(), "x86-64 ELF export must be deterministic across parallel workers");
    assert_eq!(out1.as_slice(), out3.as_slice(), "x86-64 ELF export must be order-independent");
    assert_eq!(summary.platform, Platform::LinuxX86_64);

    let facts = check::elf_x86_64(&out1).expect("valid EM_X86_64 ELF64");
    assert_eq!(facts.machine, elf::EM_X86_64);
    assert_eq!(facts.relative, 1, "1 R_X86_64_RELATIVE for vtable->helper");
    assert_eq!(facts.binds, 4, "4 binds: 3 R_X86_64_GLOB_DAT (__libc_start_main, exit, stdout) + 1 R_X86_64_64 (vtable->stdout)");

    // Exercise RustMain, LangStart, and Variant II PT_TLS + tls_init on x86-64.
    let mut ls = Emitted::new_in(alloc);
    ls.code.extend_from_slice(&[0x31, 0xC0, 0xC3]);
    let ls_rec = sealed(ls);
    let mut ender = Emitted::new_in(alloc);
    ender.code.extend_from_slice(&[0xC3]);
    let ender_rec = sealed(ender);
    let tls_fs = [
        RecordFunction { symbol: sym("main"), record: read(&helper_rec).unwrap(), tier: Tier::Optimized },
        RecordFunction { symbol: sym("lang_start"), record: read(&ls_rec).unwrap(), tier: Tier::Optimized },
        RecordFunction { symbol: sym("tls_ender"), record: read(&ender_rec).unwrap(), tier: Tier::Optimized },
    ];
    let tls_data = [Data {
        target: Target { space: Space::Tls, symbol: sym("MY_TLS") },
        bytes: &7u64.to_le_bytes(),
        align: 8,
        words: &[],
        outside: &[],
        place: DataPlace::Writable,
    }];
    let tls_rt = Some(TlsRuntime { descriptor: sym("TLS_DESC"), ender: sym("tls_ender") });
    for entry in [
        Entry::RustMain { main: sym("main") },
        Entry::LangStart { lang_start: sym("lang_start"), main: sym("main") },
    ] {
        let mut out = Vec::new_in(alloc);
        let p = records_prog("tls_x64", &tls_fs, &tls_data, entry, Panic::Abort, tls_rt, None);
        export_records(&p, Platform::LinuxX86_64, &mut out, alloc).unwrap();
        let f = check::elf_x86_64(&out).expect("valid x86-64 ELF with TLS");
        assert_eq!(f.tls, Some((0, 16, 16)), "x86-64 PT_TLS must reserve 16-byte own+hosted ROOT slots aligned to 16");
    }
}

/// Planted-bug controls (Rule 53) proving `check::elf_x86_64` and `export_records` catch:
/// 1. `Plant::WrongElfMachine` (`EM_AARCH64` stamped into an x86-64 ELF)
/// 2. `Plant::WrongElfRelocArch` (AArch64 relocations inside an `EM_X86_64` `.rela.dyn`)
/// 3. Corrupted `PT_INTERP` dynamic linker path
/// 4. An AArch64 relocation (`Branch26`) fed into a `Platform::LinuxX86_64` export.
#[test]
fn x86_64_planted_bugs_are_caught_by_elf_checker() {
    use crate::check::CheckError;
    use crate::error::ExportError;
    use crate::plant::{self, Plant};

    let alloc = blaze_own::testing::heap().alloc();
    let mut m = Emitted::new_in(alloc);
    m.code.extend_from_slice(&[0x31, 0xC0, 0xC3]); // xor eax, eax; ret
    let main_rec = sealed(m);
    let fs = [RecordFunction { symbol: sym("main"), record: read(&main_rec).unwrap(), tier: Tier::Optimized }];
    let prog = records_prog("plant_x64", &fs, &[], Entry::CMain { main: sym("main") }, Panic::Abort, None, None);

    // Baseline clean x86-64 ELF passes.
    let mut clean = Vec::new_in(alloc);
    export_records(&prog, Platform::LinuxX86_64, &mut clean, alloc).unwrap();
    check::elf_x86_64(&clean).unwrap();

    // Control 1: Wrong `e_machine`.
    let mut wrong_machine = Vec::new_in(alloc);
    plant::with(Plant::WrongElfMachine, || {
        export_records(&prog, Platform::LinuxX86_64, &mut wrong_machine, alloc).unwrap();
    });
    assert!(check::elf_x86_64(&wrong_machine).is_err(), "WrongElfMachine must be caught by elf_x86_64");
    assert!(check::elf(&wrong_machine).is_err(), "WrongElfMachine with x86-64 PT_INTERP/relocs must fail check::elf");

    // Control 2: Wrong relocation architecture codes inside EM_X86_64.
    let mut wrong_reloc = Vec::new_in(alloc);
    plant::with(Plant::WrongElfRelocArch, || {
        export_records(&prog, Platform::LinuxX86_64, &mut wrong_reloc, alloc).unwrap();
    });
    assert!(
        matches!(check::elf_x86_64(&wrong_reloc), Err(CheckError::Field { what: "a relocation's type", .. })),
        "WrongElfRelocArch must be caught by elf_x86_64"
    );

    // Control 3: Corrupted PT_INTERP path (swap `/lib64/ld-linux-x86-64.so.2` -> `/lib/ld-linux-aarch64.so.1`).
    let mut bad_interp = Vec::new_in(alloc);
    bad_interp.extend_from_slice(&clean);
    let needle = b"/lib64/ld-linux-x86-64.so.2";
    let at = bad_interp.windows(needle.len()).position(|w| w == needle).expect("interp in clean x86-64 ELF");
    bad_interp[at..at + 6].copy_from_slice(b"/lib32");
    assert!(
        matches!(check::elf_x86_64(&bad_interp), Err(CheckError::Field { what: "PT_INTERP's dynamic linker path", .. })),
        "corrupted PT_INTERP must be caught"
    );

    // Control 4: AArch64 `Branch26` relocation rejected on `Platform::LinuxX86_64`.
    let mut arm_fn = Emitted::new_in(alloc);
    code_of(&mut arm_fn, &[BL_0, RET]);
    arm_fn.targets.push(func("main"));
    arm_fn.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::Branch26, target: 0, addend: 0 });
    let arm_rec = sealed(arm_fn);
    let bad_fs = [RecordFunction { symbol: sym("main"), record: read(&arm_rec).unwrap(), tier: Tier::Optimized }];
    let bad_prog = RecordsProgramIn { functions: &bad_fs, ..prog };
    let mut out = Vec::new_in(alloc);
    assert!(matches!(export_records(&bad_prog, Platform::LinuxX86_64, &mut out, alloc), Err(ExportError::Place(_))));
}

/// Writes a Linux x86-64 native shared object (`.so`) via `native_so::write`, verifies `EM_X86_64`
/// (62), `R_X86_64_RELATIVE` (8), `R_X86_64_GLOB_DAT` (6), `R_X86_64_64` (1), `R_X86_64_TPOFF64` (18),
/// and round-trips its BNL2 descriptor via `blaze_native::descriptor::read(..., Platform::LinuxX86_64)`.
#[test]
fn x86_64_native_so_writes_em_x86_64_and_roundtrips_descriptor() {
    use blaze_native::Platform as NativePlatform;
    use blaze_native::descriptor::{self, Descriptor, MAGIC};
    use blaze_native::image::{Addr56, FixTo as NativeFixTo, Fixup as NativeFixup, Image, Import as NativeImport, Placed, Region, TlsReloc};
    use blaze_native::layout::Layout;
    use crate::{elf, native_so};

    let alloc = blaze_own::testing::heap().alloc();
    let page = Layout::LINUX_X86_64.page; // 0x1000
    let text_at = page; // 0x1000
    let got_at = 2 * page; // 0x2000
    let data_at = 3 * page; // 0x3000
    let tdata_at = data_at + 0x40;
    let init_end = tdata_at + 8;

    let mut bytes = Vec::new_in(alloc);
    bytes.resize(usize::try_from(init_end - page).unwrap(), 0u8);
    // Write BNL2 descriptor at `data_at`.
    let desc = Descriptor {
        magic: MAGIC,
        words: 0,
        inits: 0,
        pointers: 0,
        word_at: data_at + 0x30,
        init_at: data_at + 0x30,
        pointer_at: data_at + 0x30,
        name_at: data_at + 48,
    };
    let d_off = usize::try_from(data_at - page).unwrap();
    bytes[d_off..d_off + 48].copy_from_slice(&desc.to_bytes());

    let mut regions = Vec::new_in(alloc);
    for r in [
        Placed { region: Region::Text, at: text_at, len: 16, align_log2: 4 },
        Placed { region: Region::Const, at: text_at + 16, len: 0, align_log2: 0 },
        Placed { region: Region::EhFrame, at: text_at + 16, len: 0, align_log2: 0 },
        Placed { region: Region::UnwindInfo, at: text_at + 16, len: 0, align_log2: 0 },
        Placed { region: Region::Got, at: got_at, len: 24, align_log2: 3 },
        Placed { region: Region::Data, at: data_at, len: 0x40, align_log2: 3 },
        Placed { region: Region::Words, at: data_at + 0x40, len: 0, align_log2: 3 },
        Placed { region: Region::Inits, at: data_at + 0x40, len: 0, align_log2: 3 },
        Placed { region: Region::ThreadVars, at: data_at + 0x40, len: 0, align_log2: 0 },
        Placed { region: Region::ThreadData, at: tdata_at, len: 8, align_log2: 3 },
        Placed { region: Region::ThreadZero, at: tdata_at + 8, len: 0, align_log2: 3 },
        Placed { region: Region::Zero, at: init_end, len: 0, align_log2: 0 },
    ] {
        regions.push(r);
    }
    let mut imports = Vec::new_in(alloc);
    imports.push(NativeImport { name: b"puts", weak: false });
    let mut exports = Vec::new_in(alloc);
    exports.push((b"__blaze_native_v1".as_slice(), data_at));
    let mut fixups = Vec::new_in(alloc);
    fixups.push(NativeFixup { at: got_at, to: NativeFixTo::Rebase { address: Addr56::new(text_at).unwrap(), high8: 0 } });
    fixups.push(NativeFixup { at: got_at + 8, to: NativeFixTo::Import { index: 0, addend: 0 } });
    fixups.push(NativeFixup { at: data_at + 0x30, to: NativeFixTo::Import { index: 0, addend: 4 } });
    let mut tls = Vec::new_in(alloc);
    tls.push(TlsReloc::TpRel { got_at: got_at + 16, offset: 0 });

    let img = Image {
        platform: NativePlatform::LinuxX86_64,
        regions,
        bytes,
        file_start: page,
        end: init_end,
        fixups,
        tls,
        imports,
        exports,
        words: Vec::new_in(alloc),
        inits: 0,
        descriptor_at: data_at,
        libraries: Vec::new_in(alloc),
        unwind: Vec::new_in(alloc),
        frames: Vec::new_in(alloc),
        eh_pointers: Vec::new_in(alloc),
    };

    let mut so = Vec::new_in(alloc);
    native_so::write(&img, "libx64test.so", &mut so, alloc).expect("x86-64 native_so::write");
    assert_eq!(u16::from_le_bytes([so[18], so[19]]), elf::EM_X86_64, "native .so must stamp EM_X86_64");

    // Round-trip BNL2 descriptor through `blaze_native::descriptor::read`.
    let (got_desc, names) = descriptor::read(&so, NativePlatform::LinuxX86_64).expect("x86-64 descriptor::read");
    assert_eq!(got_desc, desc);
    assert!(names.is_empty());

    // Verify `.rela.dyn` contains x86-64 relocation codes (RELATIVE=8, GLOB_DAT=6, 64=1, TPOFF64=18).
    let shoff = usize::try_from(u64::from_le_bytes(so[40..48].try_into().unwrap())).unwrap();
    let shnum = usize::from(u16::from_le_bytes([so[60], so[61]]));
    let mut rel_types = Vec::new_in(alloc);
    for s in 0..shnum {
        let h = shoff + s * 64;
        let kind = u32::from_le_bytes(so[h + 4..h + 8].try_into().unwrap());
        if kind == 4 {
            // SHT_RELA
            let off = usize::try_from(u64::from_le_bytes(so[h + 24..h + 32].try_into().unwrap())).unwrap();
            let sz = usize::try_from(u64::from_le_bytes(so[h + 32..h + 40].try_into().unwrap())).unwrap();
            let mut cur = off;
            while cur < off + sz {
                let info = u64::from_le_bytes(so[cur + 8..cur + 16].try_into().unwrap());
                rel_types.push(info & 0xFFFF_FFFF);
                cur += 24;
            }
        }
    }
    assert_eq!(
        rel_types.as_slice(),
        &[elf::R_X86_64_RELATIVE, elf::R_X86_64_GLOB_DAT, elf::R_X86_64_TPOFF64, elf::R_X86_64_64]
    );
}
