//! End-to-end x86-64 Linux codegen + ELF64 export integration test:
//! `blaze-lir` (`main` calling internal `add_one` + external C `exit`)
//! -> `blaze_emit::opt::Optimizer::for_export()` (`Machine { arch: Arch::X86_64, os: Os::Linux }`)
//! -> `blaze_emit::opt::Optimizer::standalone()` (proving `GotPc32` `GOTPCRELX` relaxation)
//! -> `blaze_tier::record::{declare, seal, encode, read}` (`RelocKind::Pc32` / `GotPc32`, `addend = -4`)
//! -> `blaze_export::export_records_par(..., Platform::LinuxX86_64, ...)`
//! -> `blaze_export::check::elf_x86_64` structural verification + determinism.

mod common;

use common::guard_bytes;
use blaze_code::record::{Space, Symbol, Target};
use blaze_emit::opt::Optimizer;
use blaze_export::{
    Entry, Panic, Platform, RecordFunction, RecordsProgramIn, SequentialExportRunner,
    Tier as ExportTier, check, elf, export_records_par,
};
use blaze_lir::builder::{Builder, Full, Param, Variadic};
use blaze_lir::flags::Flags;
use blaze_lir::func::{BlockKind, Conv, RefKind};
use blaze_lir::op::Op;
use blaze_lir::ty::Ty;
use blaze_lir::verify::verify;
use blaze_own::{Alloc, cap::Vec};
use blaze_tier::record::{Declare, DeclaredKind, Declares, RelocKind, declare, encoded, read, seal};
use blaze_tier::{Arch, Machine, Named, Names, Os, Outside, RoutinePlaces, Tier as TierTrait};

struct TestNames {
    add_sym: Symbol,
}

impl Names for TestNames {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        match of {
            Outside::Func(0) => Some(Named::Symbol(self.add_sym)),
            Outside::Func(1) => Some(Named::C("exit")),
            Outside::Func(_)
            | Outside::Static(_)
            | Outside::Vtable(_)
            | Outside::Tls(_)
            | Outside::TlsDesc
            | Outside::TlsGetter => None,
        }
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

struct TestDeclares;

impl Declares for TestDeclares {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        match t.space {
            Space::Func => Some(Declare { kind: DeclaredKind::Instance, item: 1, name: b"fn" }),
            Space::Static => Some(Declare { kind: DeclaredKind::Static, item: 1, name: b"" }),
            Space::Vtable => Some(Declare { kind: DeclaredKind::Vtable, item: 1, name: b"vtable" }),
            Space::Tls => Some(Declare { kind: DeclaredKind::ThreadLocal, item: 1, name: b"" }),
            Space::Outside | Space::WeakOutside => None,
        }
    }
}

#[test]
fn x86_64_lir_optimizer_to_elf64_export_end_to_end() {
    let alloc: Alloc<'static> = blaze_own::testing::heap().alloc();
    let main_sym = Symbol::of_name("main");
    let add_sym = Symbol::of_name("add_one");

    // 1. Build `extern "C" fn add_one(x: i32) -> i32 { x + 1 }` in LIR.
    let add_fn = {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let one = b.iconst(Ty::I32, 1);
        let sum = b.binary(Op::Add, Flags::NONE, x, one);
        b.ret(&[sum]);
        b.finish_checked().expect("add_one LIR")
    };

    // 2. Build `extern "C" fn main() -> i32 { let v = add_one(41); exit(v); v }` in LIR.
    let main_fn = {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I32)]);
        let add_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        let exit_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[]);
        b.set_signature(sig);
        let ref_add = b.reference(RefKind::Func, 0);
        let ref_exit = b.reference(RefKind::Func, 1);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let c41 = b.iconst(Ty::I32, 41);
        let res = b.call(Flags::NONE, ref_add, add_sig, &[c41]);
        let _ = b.call(Flags::NONE, ref_exit, exit_sig, &[res]);
        b.ret(&[res]);
        b.finish_checked().expect("main LIR")
    };

    let names = TestNames { add_sym };
    let linux_x64 = Machine { arch: Arch::X86_64, os: Os::Linux, features: 0 };

    // 3. Emit both DirectBl (`Pc32`) and GotSlot (`GotPc32`, relaxed in place by `export_optimized`)
    //    using the real x86-64 `Optimizer` backend, then seal -> encode -> read -> export -> check.
    for (mode, tier) in [("for_export", Optimizer::for_export()), ("standalone", Optimizer::standalone())] {
        let mut emitted_add = tier
            .emit(verify(add_fn.view()).expect("verify add_one"), &names, linux_x64, alloc)
            .expect("x86-64 Optimizer emit add_one");
        assert!(!emitted_add.code.is_empty(), "{mode}: add_one code must be non-empty");
        declare(&mut emitted_add, &TestDeclares).expect("declare add_one");
        let add_bytes = encoded(&seal(emitted_add).expect("seal add_one"), alloc);

        let mut emitted_main = tier
            .emit(verify(main_fn.view()).expect("verify main"), &names, linux_x64, alloc)
            .expect("x86-64 Optimizer emit main");
        assert!(!emitted_main.code.is_empty(), "{mode}: main code must be non-empty");
        assert!(emitted_main.relocs.len() >= 2, "{mode}: main must emit relocs for add_one and exit");
        if mode == "for_export" {
            assert!(
                emitted_main.relocs.iter().all(|r| r.kind == RelocKind::Pc32),
                "Optimizer::for_export must emit Pc32 calls"
            );
        } else {
            assert!(
                emitted_main.relocs.iter().all(|r| r.kind == RelocKind::GotPc32),
                "Optimizer::standalone must emit GotPc32 calls"
            );
        }
        declare(&mut emitted_main, &TestDeclares).expect("declare main");
        let main_bytes = encoded(&seal(emitted_main).expect("seal main"), alloc);

        let funcs = [
            RecordFunction { symbol: main_sym, record: read(main_bytes.as_slice()).expect("read main"), tier: ExportTier::Optimized },
            RecordFunction { symbol: add_sym, record: read(add_bytes.as_slice()).expect("read add_one"), tier: ExportTier::Optimized },
        ];
        let funcs_rev = [funcs[1], funcs[0]];
        let prog = RecordsProgramIn {
            name: "hello_x64",
            functions: &funcs,
            data: &[],
            entry: Entry::CMain { main: main_sym },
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
        let prog_rev = RecordsProgramIn { functions: &funcs_rev, ..prog };

        let mut elf_a = guard_bytes(Vec::new());
        let mut elf_b = guard_bytes(Vec::new());
        let mut elf_c = guard_bytes(Vec::new());
        let (summary, _) = with alloc = alloc { export_records_par(&prog, Platform::LinuxX86_64, &mut elf_a, &SequentialExportRunner) }.expect("export x86-64 ELF64");
        with alloc = alloc { export_records_par(&prog, Platform::LinuxX86_64, &mut elf_b, &SequentialExportRunner) }.expect("repeat export x86-64 ELF64");
        with alloc = alloc { export_records_par(&prog_rev, Platform::LinuxX86_64, &mut elf_c, &SequentialExportRunner) }.expect("reversed export x86-64 ELF64");

        assert_eq!(elf_a.as_slice(), elf_b.as_slice(), "{mode}: x86-64 ELF64 export must be deterministic");
        assert_eq!(elf_a.as_slice(), elf_c.as_slice(), "{mode}: x86-64 ELF64 export must be order-independent");
        assert_eq!(summary.platform, Platform::LinuxX86_64);
        assert_eq!(summary.optimized, 2);

        let facts = check::elf_x86_64(&elf_a).expect("valid EM_X86_64 ELF64");
        assert_eq!(facts.machine, elf::EM_X86_64);
        assert_eq!(facts.binds, 2, "{mode}: must bind __libc_start_main and exit via R_X86_64_GLOB_DAT");
    }
}
