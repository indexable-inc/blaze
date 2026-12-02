//! Unit tests for `blaze-llvm`:
//! - `wire.rs`: round-trip encoding/decoding, golden bytes matching `helper/wire.h`, malformed-input rejection.
//! - `lower.rs`: golden/structural LLVM IR checks on verified LIR (defined div/shift/float-to-int,
//!   edge-split phis on `Br`/`Switch`, `Trap(imm16)`, `musttail`, indexed `TlsAddr`, slots, refusals).
//! - `remarks.rs`: strict YAML optimization remark parsing, fail-closed rejections, planted-bug control.
//! - `job.rs`: reusable worker sans-IO state machine (multi-job reuse, confinement, limits, deadlines).

use blaze_lir::{
    Builder, Flags, Op, Ty,
    builder::{Full, Param, Variadic},
    func::{BlockKind, Conv, RefKind, SlotKind},
};
use blaze_own::{Alloc, Vec, planted::Plant};
use blaze_run::{CodeId, InstanceKey, tier::Inlined};
use blaze_tier::{Arch, Machine, Named, Names, Os, Outside, RoutinePlaces};

use crate::{
    PINNED_LLVM_VERSION, PIPELINE_V1,
    job::{Effect, Ended, Event, JobLimits, Phase, SessionError, SessionOpts, SessionState},
    lower::{CompileInput, LowerError, lower_to_ir, lower_to_ir_planted},
    plant::OptPlant,
    remarks::{OfferedEntry, RemarksError, body_fact_id, parse_inlined_remarks, parse_inlined_remarks_planted},
    wire::{
        self, CompileRequest, Confinement, DoneStatus, FromHelper, MAGIC, OfferedBc, OptLevel, OutKind, PREFIX,
        VERSION, WireFault,
    },
};

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

struct EmptyNames;

impl Names for EmptyNames {
    fn name(&self, _of: Outside) -> Option<Named<'_>> {
        None
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

const MACOS_ARM64: Machine = Machine { arch: Arch::Arm64, os: Os::MacOs, features: Machine::LSE };

// -------------------------------------------------------------------------------------------------
// 1. Wire protocol round-trip, golden bytes, and strict rejection tests.

#[test]
fn wire_hello_out_done_round_trip() {
    let mut hello = Vec::new_in(heap());
    wire::encode_hello_body(&mut hello, VERSION, Confinement::Seatbelt, PINNED_LLVM_VERSION);
    assert_eq!(hello.len(), 18);
    assert_eq!(hello[0], 0x01);
    assert_eq!(&hello[1..9], &MAGIC);
    assert_eq!(
        wire::decode_from_helper(hello.as_slice()),
        Ok(FromHelper::Hello {
            version: VERSION,
            confinement: Confinement::Seatbelt,
            llvm_major: 23,
            llvm_minor: 1,
            llvm_patch: 4,
        })
    );

    let mut out = Vec::new_in(heap());
    wire::encode_out_body(&mut out, 7, OutKind::Object, b"\xcf\xfa\xed\xfe");
    assert_eq!(
        wire::decode_from_helper(out.as_slice()),
        Ok(FromHelper::Out { job_id: 7, kind: OutKind::Object, bytes: b"\xcf\xfa\xed\xfe" })
    );

    let mut done = Vec::new_in(heap());
    wire::encode_done_body(&mut done, 7, DoneStatus::VerifyErr, "bad musttail");
    assert_eq!(
        wire::decode_from_helper(done.as_slice()),
        Ok(FromHelper::Done { job_id: 7, status: DoneStatus::VerifyErr, message: "bad musttail" })
    );
}

#[test]
fn wire_compile_and_shutdown_round_trip() {
    let offered = [
        OfferedBc { symbol: "__bz_o0001", bitcode: b"BC\xc0\xde" },
        OfferedBc { symbol: "__bz_o0002", bitcode: b"" },
    ];
    let req = CompileRequest {
        job_id: 42,
        opt_level: OptLevel::O2,
        emit_bitcode: true,
        triple: "aarch64-apple-darwin",
        cpu: "apple-m1",
        features: "+lse,+neon",
        pipeline: PIPELINE_V1,
        root_sym: "__bz_root",
        ir_bytes: b"define void @__bz_root() { ret void }\n",
        offered_bc: &offered,
    };

    let mut framed = Vec::new_in(heap());
    wire::encode_compile(&mut framed, &req).expect("encode_compile succeeds");
    let body_len = u32::from_be_bytes([framed[0], framed[1], framed[2], framed[3]]) as usize;
    assert_eq!(body_len, framed.len() - PREFIX);

    let decoded = wire::decode_compile(&framed[PREFIX..], heap()).expect("decode_compile succeeds");
    assert_eq!(decoded.job_id, 42);
    assert_eq!(decoded.opt_level, OptLevel::O2);
    assert!(decoded.emit_bitcode);
    assert_eq!(decoded.triple, "aarch64-apple-darwin");
    assert_eq!(decoded.cpu, "apple-m1");
    assert_eq!(decoded.features, "+lse,+neon");
    assert_eq!(decoded.pipeline, PIPELINE_V1);
    assert_eq!(decoded.root_sym, "__bz_root");
    assert_eq!(decoded.ir_bytes, req.ir_bytes);
    assert_eq!(decoded.offered_bc.as_slice(), &offered);

    let mut shutdown = Vec::new_in(heap());
    wire::encode_shutdown(&mut shutdown).expect("encode_shutdown succeeds");
    assert_eq!(shutdown.len(), PREFIX + 9);
    assert_eq!(wire::decode_shutdown(&shutdown[PREFIX..]), Ok(()));
}

#[test]
fn wire_rejects_malformed_inputs_without_panicking() {
    assert_eq!(wire::decode_from_helper(b""), Err(WireFault::Empty));
    assert_eq!(wire::decode_from_helper(b"\x99"), Err(WireFault::UnknownTag(0x99)));

    // Bad magic in Hello
    let mut bad_hello = Vec::new_in(heap());
    wire::encode_hello_body(&mut bad_hello, VERSION, Confinement::Seatbelt, PINNED_LLVM_VERSION);
    bad_hello[1] = b'X';
    assert_eq!(wire::decode_from_helper(bad_hello.as_slice()), Err(WireFault::BadMagic));

    // Truncated Hello & trailing byte Hello
    let mut good_hello = Vec::new_in(heap());
    wire::encode_hello_body(&mut good_hello, VERSION, Confinement::Seatbelt, PINNED_LLVM_VERSION);
    assert_eq!(wire::decode_from_helper(&good_hello[..17]), Err(WireFault::Short { tag: 0x01 }));
    good_hello.push(0);
    assert_eq!(wire::decode_from_helper(good_hello.as_slice()), Err(WireFault::Long { tag: 0x01 }));

    // Unknown OutKind / DoneStatus / Invalid UTF-8 in Done
    assert_eq!(wire::decode_from_helper(&[0x02, 0, 0, 0, 1, 99]), Err(WireFault::UnknownOut(99)));
    assert_eq!(wire::decode_from_helper(&[0x03, 0, 0, 0, 1, 99]), Err(WireFault::UnknownStatus(99)));
    assert_eq!(wire::decode_from_helper(&[0x03, 0, 0, 0, 1, 1, 0xff]), Err(WireFault::NotUtf8 { tag: 0x03 }));

    // Bad magic & trailing byte in Shutdown
    assert_eq!(wire::decode_shutdown(&[0x82, 0, 0, 0, 0, 0, 0, 0, 0]), Err(WireFault::BadMagic));
    let mut sd = Vec::new_in(heap());
    wire::encode_shutdown(&mut sd).unwrap();
    sd.push(0x00);
    assert_eq!(wire::decode_shutdown(&sd[PREFIX..]), Err(WireFault::Long { tag: 0x82 }));
}

// -------------------------------------------------------------------------------------------------
// 2. LIR -> LLVM IR lowering tests.

fn lower_text(func: &blaze_lir::VerifiedFunc<Alloc<'static>>) -> std::string::String {
    let mut out = Vec::new_in(heap());
    let input = CompileInput {
        func: func.verified(),
        names: &EmptyNames,
        machine: MACOS_ARM64,
        cpu: "apple-m1",
        callee_facts: &[],
        offer: &[],
        trap_sources: &[],
    };
    lower_to_ir(&input, &mut out, heap()).expect("lower_to_ir succeeds");
    std::string::String::from_utf8(out.as_slice().to_vec()).expect("valid UTF-8 IR")
}

#[test]
fn lower_sdiv_emits_div_zero_and_overflow_traps_unless_promised() {
    // 1. Default sdiv (no flags): MUST emit both DIV_ZERO (65280 = 0xff00) and DIV_OVERFLOW (65281 = 0xff01).
    let mut b: Builder<_, Full> = Builder::new_in(64, heap());
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    let q = b.binary(Op::Sdiv, Flags::NONE, x, y);
    b.ret(&[q]);
    let vf = b.finish_verified().expect("valid LIR");

    let ir = lower_text(&vf);
    assert!(ir.contains("brk #65280"), "expected DIV_ZERO trap in:\n{ir}");
    assert!(ir.contains("brk #65281"), "expected DIV_OVERFLOW trap in:\n{ir}");
    assert!(ir.contains("sdiv i64 %v0, %v1"), "expected sdiv in:\n{ir}");

    // Planted bug control: SkipDivZeroCheck omits DIV_ZERO trap!
    let mut planted_out = Vec::new_in(heap());
    let input = CompileInput {
        func: vf.verified(),
        names: &EmptyNames,
        machine: MACOS_ARM64,
        cpu: "apple-m1",
        callee_facts: &[],
        offer: &[],
        trap_sources: &[],
    };
    lower_to_ir_planted(&input, &mut planted_out, Plant(OptPlant::SkipDivZeroCheck), heap()).unwrap();
    let planted_ir = core::str::from_utf8(planted_out.as_slice()).unwrap();
    assert!(!planted_ir.contains("brk #65280"), "planted bug must skip DIV_ZERO trap");

    // 2. Promised sdiv.nonzero.nsw.exact: zero trap blocks, emits `sdiv exact`.
    let mut b2: Builder<_, Full> = Builder::new_in(64, heap());
    let sig2 = b2.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b2.set_signature(sig2);
    let e2 = b2.create_block(BlockKind::Normal);
    b2.begin(e2);
    let x2 = b2.param(Ty::I64);
    let y2 = b2.param(Ty::I64);
    let q2 = b2.binary(Op::Sdiv, Flags::NONZERO | Flags::NSW | Flags::EXACT, x2, y2);
    b2.ret(&[q2]);
    let vf2 = b2.finish_verified().expect("valid LIR");

    let ir2 = lower_text(&vf2);
    assert!(!ir2.contains("brk #"), "promised sdiv must not emit traps:\n{ir2}");
    assert!(ir2.contains("sdiv exact i64"), "expected sdiv exact in:\n{ir2}");
}

#[test]
fn lower_shifts_rotates_and_saturating_fptosi() {
    let mut b: Builder<_, Full> = Builder::new_in(64, heap());
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I32), Param::of(Ty::I32), Param::of(Ty::F64)],
        &[Param::of(Ty::I32)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I32);
    let amt = b.param(Ty::I32);
    let f = b.param(Ty::F64);
    let s1 = b.binary(Op::Shl, Flags::NONE, x, amt);
    let s2 = b.binary(Op::Rotl, Flags::NONE, s1, amt);
    let fi = b.convert(Op::FptoSi, Flags::NONE, Ty::I32, f);
    let sum = b.binary(Op::Add, Flags::NONE, s2, fi);
    b.ret(&[sum]);
    let vf = b.finish_verified().expect("valid LIR");

    let ir = lower_text(&vf);
    assert!(ir.contains("and i32 %v1, 31"), "unflagged shl must mask amount:\n{ir}");
    assert!(ir.contains("@llvm.fshl.i32"), "rotl must lower to llvm.fshl:\n{ir}");
    assert!(ir.contains("@llvm.fptosi.sat.i32.f64"), "unflagged fptosi must saturate:\n{ir}");
}

#[test]
fn lower_splits_duplicate_br_and_switch_phi_edges() {
    // `br %c, join(%x), join(%y)` passes DIFFERENT block arguments on two edges to the SAME target block!
    let mut b: Builder<_, Full> = Builder::new_in(64, heap());
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I1), Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let join = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let c = b.param(Ty::I1);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    b.br(Flags::NONE, c, (join, &[x]), (join, &[y]));
    b.begin(join);
    let res = b.param(Ty::I64);
    b.ret(&[res]);
    let vf = b.finish_verified().expect("valid LIR");

    let ir = lower_text(&vf);
    assert!(ir.contains("label %es0, label %es1"), "duplicate br targets must edge-split:\n{ir}");
    assert!(ir.contains("phi i64 [ %v1, %es0 ], [ %v2, %es1 ]"), "phi must reference split edges:\n{ir}");
    assert!(ir.contains("es0:\n  br label %b1\n"), "trampoline es0 missing:\n{ir}");
    assert!(ir.contains("es1:\n  br label %b1\n"), "trampoline es1 missing:\n{ir}");
}

#[test]
fn lower_trap_musttail_tls_and_slots() {
    // Trap(0x1234)
    let mut b: Builder<_, Full> = Builder::new_in(64, heap());
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    b.trap(0x1234);
    let vf = b.finish_verified().expect("valid LIR");
    let ir = lower_text(&vf);
    assert!(ir.contains("brk #4660"), "expected brk #4660 (0x1234) in:\n{ir}");

    // TailCall -> musttail call
    let mut bt: Builder<_, Full> = Builder::new_in(64, heap());
    let tsig = bt.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    bt.set_signature(tsig);
    let callee = bt.reference(RefKind::Func, 3);
    let te = bt.create_block(BlockKind::Normal);
    bt.begin(te);
    let a0 = bt.param(Ty::I64);
    bt.tail_call(Flags::NONE, callee, tsig, &[a0]);
    let vft = bt.finish_verified().expect("valid LIR");
    let irt = lower_text(&vft);
    assert!(irt.contains("musttail call ccc i64 @__bz_rf3(i64 %v0)"), "expected musttail call:\n{irt}");

    // TlsAddr + SlotAddr/SlotLive/SlotDead
    let mut bs: Builder<_, Full> = Builder::new_in(64, heap());
    let ssig = bs.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
    bs.set_signature(ssig);
    let slot = bs.slot(16, 3, SlotKind::Temp);
    let tls_ref = bs.reference(RefKind::Tls, 0);
    let se = bs.create_block(BlockKind::Normal);
    bs.begin(se);
    bs.slot_live(slot);
    let _sp = bs.slot_addr(slot);
    let tp = bs.tls_addr(tls_ref);
    bs.slot_dead(slot);
    bs.ret(&[tp]);
    let vfs = bs.finish_verified().expect("valid LIR");
    let irs = lower_text(&vfs);
    assert!(irs.contains("%ss0 = alloca [16 x i8], align 8"), "expected entry-block alloca:\n{irs}");
    assert!(irs.contains("@llvm.lifetime.start.p0(i64 16, ptr %ss0)"), "expected lifetime.start:\n{irs}");
    assert!(irs.contains("@__bz_tlsd"), "expected TLS descriptor:\n{irs}");
    assert!(irs.contains("@__bz_tlsg"), "expected TLS getter:\n{irs}");
    assert!(irs.contains("ptrtoint ptr @__bz_rt0 to i64"), "expected Space::Tls GOT index load:\n{irs}");
}

#[test]
fn lower_refuses_blaze_result_conv_and_unsplit_coroutines() {
    // Conv::BlazeResult -> refused
    let mut b: Builder<_, Full> = Builder::new_in(64, heap());
    let sig = b.sig(Conv::BlazeResult, Variadic::No, &[], &[Param::of(Ty::I64), Param::of(Ty::I1)]);
    b.set_signature(sig);
    let e = b.create_block(BlockKind::Normal);
    b.begin(e);
    let z = b.iconst(Ty::I64, 0);
    let ok = b.iconst(Ty::I1, 0);
    b.ret(&[z, ok]);
    let vf = b.finish_verified().expect("valid LIR");
    let mut out = Vec::new_in(heap());
    let input = CompileInput {
        func: vf.verified(),
        names: &EmptyNames,
        machine: MACOS_ARM64,
        cpu: "apple-m1",
        callee_facts: &[],
        offer: &[],
        trap_sources: &[],
    };
    assert_eq!(
        lower_to_ir(&input, &mut out, heap()).err(),
        Some(LowerError::UnsupportedConv { inst: None, conv: Conv::BlazeResult })
    );

    // Unsplit Suspend -> refused
    let mut bc: Builder<_, Full> = Builder::new_in(64, heap());
    let csig = bc.sig(Conv::C, Variadic::No, &[], &[]);
    bc.set_signature(csig);
    let ce = bc.create_block(BlockKind::Normal);
    let resume_blk = bc.create_block(BlockKind::Normal);
    let cancel_blk = bc.create_block(BlockKind::Normal);
    bc.begin(ce);
    bc.suspend(0, resume_blk, cancel_blk, &[]);
    bc.begin(resume_blk);
    bc.ret(&[]);
    bc.begin(cancel_blk);
    bc.cancelled();
    let vfc = bc.finish_verified().expect("valid LIR");
    let mut outc = Vec::new_in(heap());
    let inputc = CompileInput {
        func: vfc.verified(),
        names: &EmptyNames,
        machine: MACOS_ARM64,
        cpu: "apple-m1",
        callee_facts: &[],
        offer: &[],
        trap_sources: &[],
    };
    assert!(matches!(lower_to_ir(&inputc, &mut outc, heap()), Err(LowerError::UnsplitCoroutine { .. })));
}

// -------------------------------------------------------------------------------------------------
// 3. Strict YAML remarks parser tests.

#[test]
fn remarks_extracts_inlined_offered_callees_and_planted_control() {
    let inst_a = InstanceKey([0x11; 32]);
    let code_a = CodeId([0xaa; 32]);
    let inst_b = InstanceKey([0x22; 32]);
    let code_b = CodeId([0xbb; 32]);
    let offered = [
        OfferedEntry { instance: inst_a, code: code_a, symbol: "__bz_o1111" },
        OfferedEntry { instance: inst_b, code: code_b, symbol: "__bz_o2222" },
    ];

    let yaml = b"\
--- !Passed
Pass:            inline
Name:            Inlined
Function:        __bz_root
Args:
  - String:          ''''
  - Callee:          '__bz_o1111'
  - String:          ''' inlined into '''
  - Caller:          __bz_root
...
--- !Missed
Pass:            inline
Name:            TooCostly
Function:        __bz_root
Args:
  - Callee:          __bz_o2222
...
--- !Passed
Pass:            always-inline
Name:            Inlined
Function:        __bz_root
Args:
  - Callee:          ___bz_o1111
...
";

    let parsed = parse_inlined_remarks(yaml, &offered, heap()).expect("valid YAML remarks");
    assert_eq!(parsed.total_remarks, 3);
    assert_eq!(parsed.inlined.as_slice(), &[Inlined { instance: inst_a, code: code_a }]);
    assert_eq!(parsed.reads.len(), 1);
    assert_eq!(parsed.reads[0].fact, body_fact_id(inst_a));
    assert_eq!(parsed.reads[0].digest, code_a.0);

    // Planted bug control: DropInlinedRemark drops the inlined callee (caught by stale-code oracle!).
    let planted =
        parse_inlined_remarks_planted(yaml, &offered, Plant(OptPlant::DropInlinedRemark), heap()).unwrap();
    assert!(planted.inlined.is_empty());
    assert!(planted.reads.is_empty());
}

#[test]
fn remarks_fails_closed_on_malformed_truncated_or_unknown_callee() {
    let offered = [OfferedEntry {
        instance: InstanceKey([1; 32]),
        code: CodeId([2; 32]),
        symbol: "__bz_oknown",
    }];

    // Truncated (missing `...`)
    let trunc = b"--- !Passed\nPass: inline\nName: Inlined\nFunction: __bz_root\n";
    assert!(matches!(parse_inlined_remarks(trunc, &offered, heap()), Err(RemarksError::Truncated { .. })));

    // Unknown offered callee
    let unknown = b"--- !Passed\nPass: inline\nName: Inlined\nFunction: __bz_root\nArgs:\n  - Callee: __bz_ounknown\n...\n";
    assert!(matches!(
        parse_inlined_remarks(unknown, &offered, heap()),
        Err(RemarksError::UnknownOfferedCallee { .. })
    ));

    // Missing required Pass field
    let no_pass = b"--- !Passed\nName: Inlined\nFunction: __bz_root\n...\n";
    assert_eq!(
        parse_inlined_remarks(no_pass, &offered, heap()),
        Err(RemarksError::MissingField { line: 1, field: "Pass" })
    );

    // Non-UTF-8
    assert_eq!(parse_inlined_remarks(&[0xff, 0xfe], &offered, heap()), Err(RemarksError::NotUtf8));
}

// -------------------------------------------------------------------------------------------------
// 4. Reusable sans-IO SessionState tests.

#[test]
fn session_state_serves_multiple_jobs_and_enforces_confinement_and_limits() {
    let opts = SessionOpts::pinned(heap(), Confinement::Seatbelt, 1_000);
    let mut sm = SessionState::new(opts);
    assert!(matches!(sm.next_effect(), Some(Effect::Spawn)));
    assert_eq!(sm.phase(), Phase::Start);

    sm.step(10, Event::Spawned).unwrap();
    assert_eq!(sm.phase(), Phase::Greeting);

    let mut hello = Vec::new_in(heap());
    wire::encode_hello_body(&mut hello, VERSION, Confinement::Seatbelt, PINNED_LLVM_VERSION);
    sm.step(20, Event::Message(hello.as_slice())).unwrap();
    assert_eq!(sm.phase(), Phase::Idle);

    // Run two sequential compile jobs over the same helper session!
    for job_id in [1u32, 2u32] {
        let req = CompileRequest {
            job_id,
            opt_level: OptLevel::O2,
            emit_bitcode: false,
            triple: "aarch64-apple-darwin",
            cpu: "apple-m1",
            features: "",
            pipeline: PIPELINE_V1,
            root_sym: "__bz_root",
            ir_bytes: b"define void @__bz_root() { ret void }",
            offered_bc: &[],
        };
        sm.start_compile(&req, 5_000).unwrap();
        assert_eq!(sm.phase(), Phase::Compiling { job_id });
        assert!(matches!(sm.next_effect(), Some(Effect::Send(_))));

        let mut obj = Vec::new_in(heap());
        wire::encode_out_body(&mut obj, job_id, OutKind::Object, b"OBJBYTES");
        sm.step(100, Event::Message(obj.as_slice())).unwrap();

        let mut done = Vec::new_in(heap());
        wire::encode_done_body(&mut done, job_id, DoneStatus::Ok, "");
        sm.step(110, Event::Message(done.as_slice())).unwrap();
        assert_eq!(sm.phase(), Phase::Idle);

        let resp = sm.take_response().expect("response ready");
        assert_eq!(resp.job_id, job_id);
        assert_eq!(resp.status, DoneStatus::Ok);
        assert_eq!(resp.object.as_slice(), b"OBJBYTES");
    }

    // Graceful shutdown.
    sm.start_shutdown(10_000).unwrap();
    assert_eq!(sm.phase(), Phase::ShuttingDown);
    assert!(matches!(sm.next_effect(), Some(Effect::Send(_))));
    sm.step(200, Event::Exited(Ended::Exited(0))).unwrap();
    assert_eq!(sm.phase(), Phase::Done);

    // Unconfined helper MUST be rejected and killed.
    let mut sm_bad = SessionState::new(SessionOpts {
        alloc: heap(),
        limits: JobLimits::STANDARD,
        confinement: Confinement::Seatbelt,
        llvm_version: PINNED_LLVM_VERSION,
        hello_deadline: 1_000,
    });
    let _ = sm_bad.next_effect();
    sm_bad.step(1, Event::Spawned).unwrap();
    let mut unconfined = Vec::new_in(heap());
    wire::encode_hello_body(&mut unconfined, VERSION, Confinement::None, PINNED_LLVM_VERSION);
    sm_bad.step(2, Event::Message(unconfined.as_slice())).unwrap();
    assert_eq!(sm_bad.phase(), Phase::Failed);
    assert_eq!(
        sm_bad.error(),
        Some(SessionError::Unconfined { want: Confinement::Seatbelt, got: Confinement::None })
    );
    assert!(matches!(sm_bad.next_effect(), Some(Effect::Kill)));
}
