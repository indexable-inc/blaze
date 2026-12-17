//! `asm!` through the walk (walk/asm.rs; INTRINSICS.md 3.4, P10): quanta's counter read on
//! AArch64, `asm!("mrs {}, cntvct_el0", out(reg) t, options(nostack, nomem))` (quanta
//! src/clocks/counter.rs), built as one LIR `asm_block` and one `asm` instruction.
//!
//! The Reference (inline-assembly.html): "Operand type": `out(<reg>) <expr>`: "<expr> must be
//! a (possibly uninitialized) place expression, to which the contents of the register are
//! written when exiting the asm block"; "Register operands": AArch64 `reg` holds an `i64`
//! (`u64` is passed as LIR `i64`); "Options": `nomem` and `nostack` are the block's option
//! bits, and with no `clobber_abi` the block clobbers no ABI's registers. blaze-llvm then
//! prints the one output's constraint as `=&r` (P11, an `out` is early-clobber).
//!
//! A wrong fix fails here: a walk that keeps the placeholder as text, drops the output
//! (the return does not use it), types the result other than `i64`, or loses the options.
//!
//! `quanta_cntvct` prints
//! `asm "mrs {0}, cntvct_el0": one out(reg) output of i64, options [nomem nostack], returned via t`.

use blaze_code::record::Symbol;
use blaze_emit::{Isa, Named, Names, Os, Outside, emit_record};
use blaze_lir::func::{AsmOperandKind, AsmPieceRec, AsmRec};
use blaze_lir::{Op, Value};
use blaze_tier::RelocKind;
use blaze_typeck::{AsmArch, AsmKind, AsmOperand as TcOperand, AsmPiece as TcPiece, AsmReg, DiagCode};

use super::{
    Alloc, BodyBuf, Built, Expr, Global, InferCtx, IntSuffix, List, MAIN, Needs, Outcome, PNode, PortableTys, Stmt,
    TestWorld, Ty, UintTy, build_instance, build_instance_refusing, fixture_ok, format,
};

const U64: PNode = PNode::Uint(UintTy::U64);

struct OneTarget;

impl Names for OneTarget {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        matches!(of, Outside::Func(0)).then_some(Named::Symbol(Symbol([0x22; 32])))
    }

    fn routines(&self) -> blaze_emit::RoutinePlaces {
        blaze_emit::RoutinePlaces::NONE
    }
}

/// `fn main() -> u64 { let mut t = 0u64; asm!("mrs {}, cntvct_el0", out(reg) t,
/// options(nostack, nomem)); t }`, built.
fn cntvct() -> Built<Global> {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U64);
    let mut b = BodyBuf::new();
    // "mrs " is 0..4, ", cntvct_el0" 4..16, the class name "reg" 16..19.
    b.asm_text = "mrs , cntvct_el0reg";
    with alloc = blaze_own::testing::heap().alloc() {
        b.asm_pieces.0.extend_from_iter([
                TcPiece::Text { first: 0, len: 4 },
                TcPiece::Operand { index: 0, modifier: None },
                TcPiece::Text { first: 4, len: 12 },
            ]);
    }
    let t = b.bind("t");
    let zero = b.int(0, Some(IntSuffix::Uint(UintTy::U64)));
    let place = b.local(t);
    with alloc = blaze_own::testing::heap().alloc() {
        b.asm_operands.0.push(TcOperand { kind: AsmKind::Out, reg: Some(AsmReg::Class { first: 16, len: 3 }), expr: place, out_expr: None });
    }
    let options = fixture_ok(u16::try_from(blaze_lir::func::AsmRec::NOMEM | blaze_lir::func::AsmRec::NOSTACK), "asm options");
    let asm = b.e(Expr::Asm {
        pieces: List { start: 0, len: 3 },
        operands: List { start: 0, len: 1 },
        options,
        clobber_abis: List::EMPTY,
        arch: AsmArch::Aarch64,
    });
    let tail = b.local(t);
    let root = b.block(
        &[Stmt::Let { pat: t, ty: None, init: Some(zero), else_: None }, Stmt::Expr { expr: asm, semi: true }],
        Some(tail),
    );
    // The baseline tier refuses `asm` (INTRINSICS.md 3.3: such an instance goes to the
    // Optimized tier), so it is the one op `emits` may refuse here.
    let mut ground = PortableTys::new_in(Alloc::global());
    build_instance_refusing(&w, &b, MAIN, root, &[], &mut ground, &[Op::Asm]).unwrap_or_else(|e| panic!("{e}"))
}

#[test]
fn quanta_cntvct() {
    let built = cntvct();
    let view = built.func.view();
    let text = blaze_lir::print(view);
    let asms: Vec<usize, Global> = (0..view.ops.len()).filter(|&i| view.op(i) == Op::Asm).collect();
    assert_eq!(asms.len(), 1, "one `asm` instruction:\n{text}");
    assert_eq!(view.asms.len(), 1, "one `asm!` block:\n{text}");
    // The one output is the instruction's result, an `i64`, with no inputs.
    let output = Value(fixture_ok(u32::try_from(asms[0]), "fixture fits u32"));
    assert_eq!(view.ty(output), Ty::I64, "{text}");
    // Operands are read field by field, as each op's layout (blaze-lir op.rs) lays them out:
    // `asm` is its block's row, then the list of its inputs.
    let mut asm_operands = view.operands(asms[0]);
    asm_operands.asm();
    assert!(asm_operands.values().is_empty(), "no inputs:\n{text}");
    let block = "asm a0 = options [nomem nostack] clobbers \"\" pieces [\"mrs \", {0}, \", cntvct_el0\"] operands [out class \"reg\" 0]";
    assert!(text.contains(block), "the block is not `{block}`:\n{text}");
    // The jump carries the new SSA value of `t`, and the return reads that parameter.
    let jump = asms[0] + 1;
    assert_eq!(view.op(jump), Op::Jump, "{text}");
    let target = view.operands(jump).target();
    let argument = target.args.iter().position(|arg| arg == output)
        .unwrap_or_else(|| panic!("the jump does not carry the asm result:\n{text}"));
    let Some(param) = view.params(target.block).nth(argument) else { panic!("one parameter per jump argument") };
    let ret = view.terminator(target.block);
    assert_eq!(view.op(ret), Op::Return, "{text}");
    let param = Value(fixture_ok(u32::try_from(param), "fixture fits u32"));
    assert!(view.operands(ret).values().iter().eq([param]), "{text}");
}

/// x86-64's `asm!` builds as AArch64's does (the walk keeps register and class names as
/// written; the x86-64 emitter places them): `fn main() -> u64 { let mut t = 0u64;
/// asm!("mov {0:r}, rbx", out(reg) t, out("edx") _, options(nostack)); t }`. The discarded
/// `edx` is a whole 64-bit general register (`asm_discard`), so the result is the pair
/// `{i64, i64}`, member 0 stored to `t`. A wrong fix fails here: a walk that still refuses
/// x86-64, refuses the discarded `edx`, or drops the `:r` modifier or the explicit register.
#[test]
fn x86_64_asm_builds_with_a_discarded_general_register() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U64);
    let mut b = BodyBuf::new();
    // "mov " 0..4, ", rbx" 4..9, "reg" 9..12, "edx" 12..15.
    b.asm_text = "mov , rbxregedx";
    with alloc = blaze_own::testing::heap().alloc() {
        b.asm_pieces.0.extend_from_iter([
                TcPiece::Text { first: 0, len: 4 },
                TcPiece::Operand { index: 0, modifier: Some('r') },
                TcPiece::Text { first: 4, len: 5 },
            ]);
    }
    let t = b.bind("t");
    let zero = b.int(0, Some(IntSuffix::Uint(UintTy::U64)));
    let place = b.local(t);
    let discard = b.e(Expr::Underscore);
    with alloc = blaze_own::testing::heap().alloc() {
        b.asm_operands.0.push(TcOperand { kind: AsmKind::Out, reg: Some(AsmReg::Class { first: 9, len: 3 }), expr: place, out_expr: None });
        b.asm_operands.0.push(TcOperand { kind: AsmKind::Out, reg: Some(AsmReg::Explicit { first: 12, len: 3 }), expr: discard, out_expr: None });
    }
    let asm = b.e(Expr::Asm {
        pieces: List { start: 0, len: 3 },
        operands: List { start: 0, len: 2 },
        options: fixture_ok(u16::try_from(blaze_lir::func::AsmRec::NOSTACK), "NOSTACK fits u16"),
        clobber_abis: List::EMPTY,
        arch: AsmArch::X86_64,
    });
    let tail = b.local(t);
    let root = b.block(&[Stmt::Let { pat: t, ty: None, init: Some(zero), else_: None }, Stmt::Expr { expr: asm, semi: true }], Some(tail));
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let built = build_instance_refusing(&w, &b, MAIN, root, &[], &mut ground, &[Op::Asm]).unwrap_or_else(|e| panic!("{e}"));
    let view = built.func.view();
    let text = blaze_lir::print(view);
    let asm_at = (0..view.ops.len()).find(|&i| view.op(i) == Op::Asm).unwrap_or_else(|| panic!("no `asm`:\n{text}"));
    let asm_val = Value(fixture_ok(u32::try_from(asm_at), "inst index fits u32"));
    let members = view.members(view.ty(asm_val));
    assert_eq!(members, &[Ty::I64.0, Ty::I64.0], "the result is not `{{i64, i64}}`:\n{text}");
    let id = view.operands(asm_at).asm();
    let ops = view.asm_operands_of(id);
    assert_eq!(ops.len(), 2, "{text}");
    assert_eq!((AsmOperandKind::from_byte(ops[0].kind), ops[0].class, view.asm_str(ops[0].reg_first, ops[0].reg_len)), (Some(AsmOperandKind::Out), 1, &b"reg"[..]), "{text}");
    assert_eq!((AsmOperandKind::from_byte(ops[1].kind), ops[1].class, view.asm_str(ops[1].reg_first, ops[1].reg_len)), (Some(AsmOperandKind::Out), 0, &b"edx"[..]), "{text}");
    let pieces = view.asm_pieces_of(id);
    assert!(pieces.iter().any(|p| p.kind == AsmPieceRec::OPERAND && p.a == 0 && p.b == u32::from('r')), "no `{{0:r}}` placeholder:\n{text}");
    let projected = (asm_at + 1..view.ops.len()).any(|i| view.op(i) == Op::Project && view.operands(i).value() == asm_val);
    assert!(projected, "member 0 is not taken from the result:\n{text}");
}

/// A `#[unsafe(naked)]` function with parameters and `naked_asm!("... bl {0} ...", sym target)`:
/// - type-checks with ZERO `E0133 RequiresUnsafe` diagnostics without an `unsafe {}` block;
/// - builds with ZERO parameter `slot_addr`/`store` instructions and ZERO `TrapSource`s;
/// - emits bare AArch64 instructions via `blaze_emit::emit_record` with `frame == 0` and one
///   `SiteKind::Call` site;
/// - CONTROL: the same `Expr::Asm` without `ASM_NAKED` fails with `DiagCode::RequiresUnsafe`.
#[test]
fn naked_asm_with_params_and_sym_checks_builds_and_emits_bare_code() {
    let mut w = TestWorld::new();
    w.func(1, "resolver", &[U64, U64], U64);
    w.func(2, "target", &[U64, U64], U64);
    with alloc = blaze_own::testing::heap().alloc() {
        w.naked.0.push(MAIN);
    }

    let mut b = BodyBuf::new();
    let p0 = b.bind("a");
    let p1 = b.bind("b");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.extend_from_iter([p0, p1]);
    }
    let pre = "stp x29, x30, [sp, #-16]!\nmov x29, sp\nbl ";
    let post = "\ncbz x0, 2f\nstr x0, [sp, #8]\n2:\nldp x29, x30, [sp], #16\nret";
    let joined: &'static str = Box::leak(format!("{pre}{post}").into_boxed_str());
    b.asm_text = joined;
    let pre_len = fixture_ok(u32::try_from(pre.len()), "fixture fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.asm_pieces.0.extend_from_iter([
                TcPiece::Text { first: 0, len: pre_len },
                TcPiece::Operand { index: 0, modifier: None },
                TcPiece::Text { first: pre_len, len: fixture_ok(u32::try_from(post.len()), "fixture fits u32") },
            ]);
    }
    let path = b.path("target");
    let target_expr = b.e(Expr::Path(path));
    with alloc = blaze_own::testing::heap().alloc() {
        b.asm_operands.0.push(TcOperand { kind: AsmKind::Sym, reg: None, expr: target_expr, out_expr: None });
    }
    let naked_opts = fixture_ok(u16::try_from(AsmRec::NAKED | AsmRec::NORETURN), "asm options");
    let asm = b.e(Expr::Asm {
        pieces: List { start: 0, len: 3 },
        operands: List { start: 0, len: 1 },
        options: naked_opts,
        clobber_abis: List::EMPTY,
        arch: AsmArch::Aarch64,
    });
    let root = b.block(&[], Some(asm));
    // Clear `BodyBuf`'s default unsafe-block markers so `blaze_typeck::unsafety` runs in a safe
    // context and proves `ASM_NAKED` bypasses `E0133 RequiresUnsafe`.
    b.unsafe_blocks.0.clear();

    let mut ground = PortableTys::new_in(Alloc::global());
    let built = build_instance(&w, &b, MAIN, root, &[], &mut ground)
        .unwrap_or_else(|e| panic!("naked_asm! with params & sym failed: {e}"));
    let view = built.func.view();
    let text = blaze_lir::print(view);
    assert_ne!(view.head.attrs & blaze_lir::func::FnAttrs::NAKED, 0, "{text}");
    assert!(
        !(0..view.ops.len()).any(|i| matches!(view.op(i), Op::SlotAddr | Op::Store)),
        "naked fn must not emit parameter slot_addr/store:\n{text}"
    );
    assert!(built.traps.is_empty(), "naked fn must not emit TrapSource rows: {:?}", built.traps);

    let heap = blaze_own::testing::heap();
    let isa = Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: if cfg!(target_os = "macos") { Os::MacOs } else { Os::Linux } };
    let (record, _called) = emit_record(
        built.func.verified(),
        &OneTarget,
        &blaze_emit::RoutinePlaces::NONE,
        isa,
        heap.alloc(),
    )
    .unwrap_or_else(|e| panic!("emit_record refused naked fn: {e}"));
    assert_eq!(record.code.len(), 36, "2 + 3 (bl sym) + 4 words = 36 bytes");
    assert_eq!(record.relocs.len(), 2);
    assert_eq!(record.relocs[0].at, 8);
    assert_eq!(record.relocs[0].kind, RelocKind::GotPage21);
    assert_eq!(record.relocs[1].at, 12);
    assert_eq!(record.relocs[1].kind, RelocKind::GotPageOff12);
    assert_eq!(record.unwind_frame, None);

    // Control: regular `asm!` without `ASM_NAKED` outside an `unsafe {}` block still fails E0133.
    let mut b_ctrl = BodyBuf::new();
    let ca = b_ctrl.bind("a");
    let cb = b_ctrl.bind("b");
    with alloc = blaze_own::testing::heap().alloc() {
        b_ctrl.params.0.extend_from_iter([ca, cb]);
    }
    b_ctrl.asm_text = "nop";
    with alloc = blaze_own::testing::heap().alloc() {
        b_ctrl.asm_pieces.0.push(TcPiece::Text { first: 0, len: 3 });
    }
    let safe_asm = b_ctrl.e(Expr::Asm {
        pieces: List { start: 0, len: 1 },
        operands: List::EMPTY,
        options: fixture_ok(u16::try_from(AsmRec::NORETURN), "asm options"),
        clobber_abis: List::EMPTY,
        arch: AsmArch::Aarch64,
    });
    let ctrl_root = b_ctrl.block(&[], Some(safe_asm));
    b_ctrl.unsafe_blocks.0.clear();
    let view_ctrl = b_ctrl.view(MAIN, ctrl_root);
    let mut ty_ctrl = InferCtx::new_in(Alloc::global());
    let checked_ctrl = match blaze_typeck::check(&view_ctrl, &w, &mut ty_ctrl, &Needs::new_in(Alloc::global()), Alloc::global()) {
        Ok(Outcome::Done(c)) => c,
        Ok(Outcome::Need(n)) => panic!("control check needed {:?}", n.questions),
        Err(error) => panic!("control check failed: {error:?}"),
    };
    assert!(
        checked_ctrl.diags.iter().any(|d| d.code == DiagCode::RequiresUnsafe),
        "control: regular asm! outside unsafe block must fail E0133, got {:?}",
        checked_ctrl.diags
    );
}
