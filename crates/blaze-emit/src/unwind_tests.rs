//! The record form's unwind rows (pass/unwind.rs): an `invoke` gets a cleanup row covering its
//! `blr` and landing at its landing block, whose first instruction stores `x0` (the exception
//! pointer) to the block's parameter; a plain call gets a row that lands nowhere; a call inside
//! the cleanup gets none; `resume` calls `_Unwind_Resume`, whose call gets a row that lands
//! nowhere. The literal-word form refuses it.

use crate::test_support::{must_ok, must_ok_msg, must_some};
use std::alloc::Global;

use blaze_code::unwind::{Action, Frame};
use blaze_lir::{
    Builder, Flags, Full, Ty,
    builder::{Param, Variadic},
    func::{BlockKind, Conv, Func, RefKind},
};
use blaze_own::{Alloc, Vec, alloc_ref::Erased, testing::TestHeap};
use blaze_tier::record::{BasicDeclares, declare, encode, read, seal};

use crate::{Named, Names, Outside, record::emit_record, tests::{ISA, emitted}};

const BLR_X16: u32 = 0xd63f_0200;

struct ByPlace;

impl Names for ByPlace {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        Some(Named::Symbol(blaze_code::record::Symbol::of_name(&format!("{of:?}"))))
    }

    fn routines(&self) -> crate::RoutinePlaces {
        crate::RoutinePlaces::NONE
    }
}

/// `plain(); invoke may_panic() to normal unwind pad; normal: ret; pad(e): dropper(e); resume e`.
fn with_cleanup() -> Func<Global> {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let none = b.sig(Conv::C, Variadic::No, &[], &[]);
    let one_ptr = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
    let may_panic = b.reference(RefKind::Func, 0);
    let dropper = b.reference(RefKind::Func, 1);
    let plain = b.reference(RefKind::Func, 2);
    let entry = b.create_block(BlockKind::Normal);
    let normal = b.create_block(BlockKind::Normal);
    let pad = b.create_block(BlockKind::Cleanup);
    b.begin(entry);
    b.call(Flags::NONE, plain, none, &[]);
    b.invoke(Flags::NONE, may_panic, none, &[], normal, pad);
    b.begin(normal);
    b.ret(&[]);
    b.begin(pad);
    let exception = b.param(Ty::PTR);
    b.call(Flags::NONE, dropper, one_ptr, &[exception]);
    b.resume(exception);
    must_ok_msg(b.finish_checked(), "builds")
}

fn inst(code: &[u8], at: u32) -> u32 {
    let a = must_ok(usize::try_from(at));
    u32::from_le_bytes([code[a], code[a + 1], code[a + 2], code[a + 3]])
}

/// Prints `unwind rows: 3 rows (continue, cleanup, continue) for 4 calls; the landing stores x0 first`.
#[test]
fn an_invoke_gets_a_cleanup_row_and_a_call_in_the_cleanup_none() {
    static TEST_HEAP: Erased<TestHeap> = Erased::new(TestHeap);
    let alloc = Alloc::of(&TEST_HEAP);
    let func = with_cleanup();
    let (mut record, _) = must_ok_msg(emit_record(must_ok_msg(blaze_lir::verify(func.view()), "the test's function is LIR"), &ByPlace, &crate::RoutinePlaces::NONE, ISA, alloc), "emits");
    must_ok_msg(declare(&mut record, &BasicDeclares), "declares");
    let sealed = must_ok_msg(seal(record), "seals");
    let mut bytes = Vec::new_in(alloc);
    encode(&sealed, &mut bytes);
    let view = must_ok(read(&bytes));
    let resume = blaze_code::record::Symbol::of_name("_Unwind_Resume");
    assert_eq!(view.name(resume), Some("_Unwind_Resume"), "resume calls `_Unwind_Resume`");
    let rows = must_ok_msg(view.unwind(), "the rows are well formed");
    assert_eq!(rows.frame(), Some(Frame::PLAIN));
    let code = view.code();
    let blrs = (0..must_ok(u32::try_from(code.len() / 4))).filter(|&i| inst(code, 4 * i) == BLR_X16).count();
    assert_eq!(blrs, 4, "plain, may_panic, dropper, _Unwind_Resume");
    assert_eq!(rows.rows(), 3, "plain's, may_panic's and _Unwind_Resume's");
    let (first, second, third) = (rows.row(0), rows.row(1), rows.row(2));
    assert_eq!((first.action, first.landing, first.len), (Action::Continue, 0, 4));
    assert_eq!((second.action, second.len), (Action::Cleanup, 4));
    assert_eq!(inst(code, first.start), BLR_X16);
    assert_eq!(inst(code, second.start), BLR_X16);
    // `_Unwind_Resume`'s `blr`, the last, continues though it is in the cleanup: phase 2 asks
    // this frame of it, and with no row the process aborts ("_Unwind_Resume() can't return").
    let last = must_some((0..must_ok(u32::try_from(code.len() / 4))).rev().find(|&i| inst(code, 4 * i) == BLR_X16));
    assert_eq!((third.action, third.landing, third.len, third.start), (Action::Continue, 0, 4, 4 * last), "resume's row");
    // `sp` put back from `x29` first (pass/stack.rs: an `invoke` with stacked arguments lands
    // with `sp` lowered): `sub x16, x29, #hi, lsl #12; sub x16, x16, #lo; mov sp, x16`.
    assert_eq!(inst(code, second.landing) & 0xffc0_03ff, 0xd140_03b0, "the landing's first instruction");
    assert_eq!(inst(code, second.landing + 4) & 0xffc0_03ff, 0xd100_0210, "its second");
    assert_eq!(inst(code, second.landing + 8), 0x9100_021f, "`mov sp, x16`");
    // Then `str x0, [sp, #imm]`: the exception pointer to the landing block's parameter cell.
    assert_eq!(inst(code, second.landing + 12) & 0xffc0_03ff, 0xf900_03e0, "the landing's fourth instruction");
    // The dropper's `blr`, inside the cleanup, has no row: an unwind out of it ends the program.
    let in_cleanup = must_some((second.landing / 4..must_ok(u32::try_from(code.len() / 4))).find(|&i| inst(code, 4 * i) == BLR_X16));
    assert_ne!(in_cleanup, last, "the dropper's call is before resume's");
    assert!((0..rows.rows()).all(|i| rows.row(i).start != 4 * in_cleanup));
    println!("unwind rows: {} rows (continue, cleanup, continue) for {blrs} calls; the landing stores x0 first", rows.rows());
}

#[test]
fn windows_arm64_resume_raises_the_same_payload_and_continues() {
    use blaze_code::record::Symbol;
    use blaze_tier::{Emitted, RelocKind};
    use crate::{enc, opt::{CallMode, misel::{MIseOpts, emit_mfunc_ssa_a64}, portable_machine}};

    let alloc = blaze_own::testing::heap().alloc();
    let func = with_cleanup();
    let verified = blaze_lir::verify(func.view()).expect("verified cleanup");
    let isa = crate::Isa { os: crate::Os::Windows, ..ISA };
    let check = |record: &Emitted<'_>, mode: CallMode| {
        let raise = Symbol::of_name("kernel32.dll!RaiseException");
        assert!(!record.targets.iter().any(|t| t.symbol == Symbol::of_name("_Unwind_Resume")));
        let (kind, skip, branch) = match mode {
            CallMode::DirectBl => (RelocKind::Branch26, 0, 0x9400_0000),
            CallMode::GotSlot => (RelocKind::GotPage21, 8, BLR_X16),
        };
        let reloc = record.relocs.iter().find(|r| {
            r.kind == kind && record.targets.get(r.target as usize).is_some_and(|t| t.symbol == raise)
        }).expect("RaiseException call");
        let at = reloc.at + skip;
        assert_eq!(inst(&record.code, at), branch);
        assert_eq!(inst(&record.code, at + 4), enc::brk(crate::pass::BRK_UNREACHABLE));
        assert_eq!(record.unwind.len(), 3, "plain, invoke and resume have rows, dropper has none");
        let resume = record.unwind.iter().find(|r| r.start == at).expect("resume row");
        assert_eq!((resume.action, resume.landing, resume.len), (Action::Continue, 0, 4));
        assert_eq!(record.unwind.iter().filter(|r| r.action == Action::Continue).count(), 2);
        assert!(record.unwind.iter().any(|r| r.action == Action::Cleanup));
        at
    };

    let (reference, _) = emit_record(verified, &ByPlace, &crate::RoutinePlaces::NONE, isa, alloc).unwrap();
    let at = check(&reference, CallMode::GotSlot);
    // Reference reloads the landing parameter into x3 and sets the three DWORD arguments
    // immediately before the adrp/ldr/blr sequence.
    let code = &reference.code;
    assert_eq!(inst(code, at - 28) & 0xffc0_03ff, 0xf940_03e3, "ldr x3, [sp, #imm]");
    assert_eq!(inst(code, at - 24), enc::movz(0, 0x4c5a, 0));
    assert_eq!(inst(code, at - 20), enc::movk(0, 0xe042, 1));
    assert_eq!(inst(code, at - 16), enc::movz(1, 1, 0));
    assert_eq!(inst(code, at - 12), enc::movz(2, 2, 0));

    for call_mode in [CallMode::DirectBl, CallMode::GotSlot] {
        let opts = MIseOpts {
            machine: portable_machine(isa),
            call_mode,
            scratch_gpr_order: None,
            preserve_all_cold: false,
            call_clobbers: &[],
            internal_fast: false,
            internal_fast_calls: &[],
            fast_mode: false,
            sfi: None,
        };
        let (record, _, _) = emit_mfunc_ssa_a64(verified, &ByPlace, opts, alloc).unwrap();
        check(&record, call_mode);
    }
}

/// Prints `unwind rows: the literal-word form refuses: ..`.
#[test]
fn the_literal_word_form_refuses_unwinding() {
    let func = with_cleanup();
    let Err(error) = emitted(func.view(), &[crate::Via::Address, crate::Via::Address, crate::Via::Address]) else {
        panic!("the literal-word form emitted a landing block");
    };
    let text = format!("{error}");
    assert!(text.contains("unwinding in the literal-word form"), "{text}");
    println!("unwind rows: the literal-word form refuses: {text}");
}
