//! Fast register allocation, selector integration and native execution.

use crate::test_support::{must_err, must_ok, must_ok_msg};
use blaze_lir::{
    Flags, Op, Ty,
    builder::{Builder, Full, Param, Variadic},
    func::{BlockKind, Conv},
};
use blaze_own::{Alloc, Vec};
use blaze_tier::{Arch, CallClobbers, Machine, Named, Names, Os, Outside, RoutinePlaces};

use super::mra::fixtures::{new_ssa, test_alloc};
use super::mra::{MRaError, MRaOpts, allocate_mfunc};
use super::mra::mra_fast::{allocate_mfunc_fast, allocate_mfunc_tpde_forward};
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use super::mra::MRaOut;
use crate::opt::mfunc::{
    FpAluOp, MCond, MFunc, MInstFlags, MOp, MReg,
    MVerifyError, NO_VFLAG, PReg, VReg, VRegClass, VecAluOp, mverify,
};
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use super::mra_tests::compile_executable;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use super::mfunc::{DEFAULT_RET_LIVE_GPRS, MFuncOpts};

struct LocalNoNames;
impl Names for LocalNoNames {
    fn name(&self, _of: Outside) -> Option<Named<'_>> {
        None
    }
    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

#[test]
fn fast_and_tpde_preserve_incoming_returns_and_call_arguments() {
    use super::mra_tests::{
        check_call_passthrough, check_fp_return_passthrough, check_return_passthrough,
    };

    let alloc = test_alloc();
    for forward in [None, Some(false), Some(true)] {
        let allocate = |f: &mut MFunc<'static>, opts: MRaOpts<'_>| {
            match forward {
                None => must_ok(allocate_mfunc_fast(f, opts, alloc)),
                Some(free) => must_ok(allocate_mfunc_tpde_forward(f, opts, free, alloc)).0,
            }
        };
        check_return_passthrough(allocate);
        check_fp_return_passthrough(allocate);
        check_call_passthrough(allocate);
    }
}

#[test]
fn fast_and_full_agree_on_empty_and_return_only_functions() {
    let alloc = test_alloc();
    for fast_mode in [false, true] {
        let opts = MRaOpts { fast_mode, verify_ir: true, ..MRaOpts::default() };
        let mut f = new_ssa(Os::MacOs);
        f.ret_live_gprs &= !0xff;
        assert_eq!(
            must_err(allocate_mfunc(&mut f, opts, alloc)),
            MRaError::InputMalformed(MVerifyError::EmptyFunction),
        );
        assert!(f.is_ssa);
        let block = f.new_block(false);
        f.begin_block(block);
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(block);
        let out = must_ok(allocate_mfunc(&mut f, opts, alloc));
        assert!(!f.is_ssa);
        assert!(matches!(f.ops.as_slice(), [MOp::Ret]));
        assert_eq!(out.stats.fast_ra_hits, u32::from(fast_mode));
        assert_eq!(out.stats.spill_slots_used, 0);
        assert_eq!(out.spill_bytes, 0);
        assert_eq!(out.used_callee_saved_gprs | out.used_callee_saved_fps, 0);
    }
}

#[test]
fn self_loop_preserves_scratch_read_on_the_next_iteration() {
    let alloc = test_alloc();
    for forward in [false, true] {
        let mut f = new_ssa(Os::MacOs);
        f.ret_live_gprs &= !0xff;
        let block = f.new_block(false);
        f.begin_block(block);
        f.push_inst(
            MOp::Mov { dst: MReg::gpr(2), src: MReg::gpr(16), wide: true },
            MInstFlags::NONE,
        );
        f.push_parallel_copy(
            &[(MReg::gpr(0), MReg::gpr(1)), (MReg::gpr(1), MReg::gpr(0))],
            MInstFlags::NONE,
        );
        f.push_inst(MOp::B { target: block }, MInstFlags::TERMINATOR);
        f.end_block(block);
        let opts = MRaOpts { verify_ir: true, ..MRaOpts::default() };
        let out = if forward {
            must_ok(allocate_mfunc_tpde_forward(&mut f, opts, true, alloc)).0
        } else {
            must_ok(allocate_mfunc_fast(&mut f, opts, alloc))
        };
        assert_eq!(out.clobbers.clobbered.0, (1u64 << 17) | 0b111);
        assert_eq!(out.stats.parallel_copies_lowered, 1);
    }
}

/// Deep-clones an SSA `MFunc` so identical inputs can be fed to both `allocate_mfunc_fast`
/// and full coalescing `allocate_mfunc` for bit-identical execution & compile-time comparison.
fn clone_mfunc(src: &MFunc<'static>, alloc: Alloc<'static>) -> MFunc<'static> {
    let mut dst = MFunc::with_rebuild_capacity(src, src.is_ssa, 0, 0, alloc);
    for &cls in src.vreg_class().iter() {
        dst.alloc_vreg(cls);
    }
    for &align in src.block_align16.iter() {
        dst.new_block(align);
    }
    for &blk in src.block_order.iter() {
        dst.begin_block(blk);
        for i in src.block_inst_range(blk) {
            let op = src.ops[i];
            let fl = src.flags[i];
            let inst = if let MOp::ParallelCopy { start, len } = op {
                let s = usize::try_from(start).unwrap_or(0);
                let e = s + usize::from(len);
                dst.push_parallel_copy(&src.copy_pairs[s..e], fl)
            } else {
                dst.push_inst(op, fl)
            };
            if src.vflag_def[i] != NO_VFLAG {
                dst.set_vflag_def(inst, src.vflag_def[i]);
            }
            if src.vflag_use[i] != NO_VFLAG {
                dst.set_vflag_use(inst, src.vflag_use[i]);
            }
        }
        dst.end_block(blk);
    }
    dst.rebuild_cfg(alloc);
    dst
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn make_clobber_callee(alloc: Alloc<'static>) -> blaze_launch_rt::exec::Executable {
    let mut f = MFunc::new(MFuncOpts {
        os: Os::MacOs,
        is_ssa: false,
        ret_live_gprs: (DEFAULT_RET_LIVE_GPRS & !0xff) | 1,
        alloc,
    });
    let b0 = f.new_block(false);
    f.begin_block(b0);
    // Compute x0 = x0 * 3 + 1 and clobber every caller-saved GPR x1..=x17 & V0..=V7, V16..=V31.
    f.push_inst(
        MOp::AddReg {
            dst: MReg::gpr(1),
            rn: MReg::gpr(0),
            rm: MReg::gpr(0),
            shift: None,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    f.push_inst(
        MOp::AddReg {
            dst: MReg::gpr(0),
            rn: MReg::gpr(0),
            rm: MReg::gpr(1),
            shift: None,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    f.push_inst(
        MOp::AddImm {
            dst: MReg::gpr(0),
            rn: MReg::gpr(0),
            imm12: 1,
            shift12: false,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    for r in 1u8..=17 {
        f.push_inst(
            MOp::MovImm { dst: MReg::gpr(r), imm: 0xbad0_0000 + u64::from(r), wide: true },
            MInstFlags::NONE,
        );
    }
    for v in (0u8..=7).chain(16u8..=31) {
        f.push_inst(
            MOp::VecAlu {
                op: VecAluOp::Zero,
                dst: MReg::vec(v),
                rn: MReg::vec(0),
                rm: None,
                elem_size: 0,
            },
            MInstFlags::NONE,
        );
    }
    f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    f.end_block(b0);
    f.rebuild_cfg(alloc);
    let leaf = MRaOut {
        clobbers: CallClobbers::C_ABI_ARM64,
        used_callee_saved_gprs: 0,
        used_callee_saved_fps: 0,
        spill_bytes: 0,
        stats: super::mra::MRaStats::default(),
    };
    compile_executable(&f, &leaf, alloc)
}

/// Builds a rich multi-block SSA function combining:
/// - Loop with cyclic `ParallelCopy` back-edge (swap + accumulate)
/// - Indirect call inside the loop with live GPRs, Fp64s, and Vec128s across the call
/// - High register pressure (34 simultaneous live GPRs forcing Belady spill/reload)
/// - `Udiv`, `ShiftVar`, and scalar FP64 (`Fadd`/`Fmul`/`Fcvtzs`) + NEON `Vec128` (`Add`)!
fn build_complex_loop_calls_spills_fp_simd(
    alloc: Alloc<'static>,
) -> (MFunc<'static>, Vec<(u32, CallClobbers), Alloc<'static>>) {
    let mut func = new_ssa(Os::MacOs);
    let mut calls: Vec<(u32, CallClobbers), Alloc<'static>> = Vec::new_in(alloc);

    let v_n = func.alloc_vreg(VRegClass::Gpr64);
    let v_fn = func.alloc_vreg(VRegClass::Gpr64);
    let v_a0 = func.alloc_vreg(VRegClass::Gpr64);
    let v_b0 = func.alloc_vreg(VRegClass::Gpr64);
    let v_i0 = func.alloc_vreg(VRegClass::Gpr64);
    let v_a = func.alloc_vreg(VRegClass::Gpr64);
    let v_b = func.alloc_vreg(VRegClass::Gpr64);
    let v_i = func.alloc_vreg(VRegClass::Gpr64);
    let v_fp0 = func.alloc_vreg(VRegClass::Fp64);
    let v_fp1 = func.alloc_vreg(VRegClass::Fp64);
    let v_vec0 = func.alloc_vreg(VRegClass::Vec128);
    let v_vec1 = func.alloc_vreg(VRegClass::Vec128);

    // 32 live GPRs across the loop to force register pressure & eviction beyond 21 GPRs!
    let mut pressure: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(32, alloc);
    for _ in 0..32 {
        pressure.push(func.alloc_vreg(VRegClass::Gpr64));
    }

    let b_entry = func.new_block(false);
    let b_loop = func.new_block(true);
    let b_exit = func.new_block(false);

    func.begin_block(b_entry);
    func.push_inst(MOp::Mov { dst: MReg::V(v_n), src: MReg::gpr(0), wide: true }, MInstFlags::NONE);
    func.push_inst(MOp::Mov { dst: MReg::V(v_fn), src: MReg::gpr(1), wide: true }, MInstFlags::NONE);
    func.push_inst(MOp::MovImm { dst: MReg::V(v_a0), imm: 1, wide: true }, MInstFlags::NONE);
    func.push_inst(MOp::MovImm { dst: MReg::V(v_b0), imm: 2, wide: true }, MInstFlags::NONE);
    func.push_inst(MOp::MovImm { dst: MReg::V(v_i0), imm: 0, wide: true }, MInstFlags::NONE);
    func.push_inst(
        MOp::FpAlu {
            op: FpAluOp::Scvtf { int_wide: true },
            dst: MReg::V(v_fp0),
            rn: MReg::V(v_n),
            rm: None,
            ra: None,
            double: true,
        },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::FpAlu {
            op: FpAluOp::Scvtf { int_wide: true },
            dst: MReg::V(v_fp1),
            rn: MReg::V(v_b0),
            rm: None,
            ra: None,
            double: true,
        },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::VecAlu { op: VecAluOp::DupGen, dst: MReg::V(v_vec0), rn: MReg::V(v_n), rm: None, elem_size: 3 },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::VecAlu { op: VecAluOp::DupGen, dst: MReg::V(v_vec1), rn: MReg::V(v_b0), rm: None, elem_size: 3 },
        MInstFlags::NONE,
    );
    for (k, &vp) in pressure.iter().enumerate() {
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(vp),
                rn: MReg::V(v_n),
                imm12: u16::try_from(k + 1).unwrap_or(1),
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
    }
    func.push_parallel_copy(
        &[
            (MReg::V(v_a), MReg::V(v_a0)),
            (MReg::V(v_b), MReg::V(v_b0)),
            (MReg::V(v_i), MReg::V(v_i0)),
        ],
        MInstFlags::NONE,
    );
    func.push_inst(MOp::Cbz { rt: MReg::V(v_n), target: b_exit, wide: true }, MInstFlags::TERMINATOR);
    func.end_block(b_entry);

    // Loop body: call `v_fn(v_a)`, compute `Udiv`, `ShiftVar`, FP + NEON, and cyclic ParallelCopy!
    func.begin_block(b_loop);
    let v_call_ret = func.alloc_vreg(VRegClass::Gpr64);
    let v_div = func.alloc_vreg(VRegClass::Gpr64);
    let v_sh = func.alloc_vreg(VRegClass::Gpr64);
    let v_sum = func.alloc_vreg(VRegClass::Gpr64);
    let v_three = func.alloc_vreg(VRegClass::Gpr64);
    let v_one = func.alloc_vreg(VRegClass::Gpr64);
    let v_inext = func.alloc_vreg(VRegClass::Gpr64);

    func.push_inst(MOp::Mov { dst: MReg::gpr(0), src: MReg::V(v_a), wide: true }, MInstFlags::NONE);
    let blr = func.push_inst(MOp::Blr { target: MReg::V(v_fn) }, MInstFlags::CALL);
    calls.push((blr.0, CallClobbers::C_ABI_ARM64));
    func.push_inst(MOp::Mov { dst: MReg::V(v_call_ret), src: MReg::gpr(0), wide: true }, MInstFlags::NONE);

    func.push_inst(MOp::MovImm { dst: MReg::V(v_three), imm: 3, wide: true }, MInstFlags::NONE);
    func.push_inst(MOp::MovImm { dst: MReg::V(v_one), imm: 1, wide: true }, MInstFlags::NONE);
    func.push_inst(
        MOp::Udiv { dst: MReg::V(v_div), rn: MReg::V(v_call_ret), rm: MReg::V(v_three), wide: true },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::ShiftVar {
            dst: MReg::V(v_sh),
            rn: MReg::V(v_div),
            rm: MReg::V(v_one),
            kind: crate::opt::mfunc::ShiftKind::Lsl,
            wide: true,
        },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::AddReg {
            dst: MReg::V(v_sum),
            rn: MReg::V(v_sh),
            rm: MReg::V(v_b),
            shift: None,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::AddImm {
            dst: MReg::V(v_inext),
            rn: MReg::V(v_i),
            imm12: 1,
            shift12: false,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    // Advance the loop values, then swap through an actual copy cycle.
    func.push_parallel_copy(
        &[
            (MReg::V(v_a), MReg::V(v_b)),
            (MReg::V(v_b), MReg::V(v_sum)),
            (MReg::V(v_i), MReg::V(v_inext)),
        ],
        MInstFlags::NONE,
    );
    func.push_parallel_copy(
        &[(MReg::V(v_a), MReg::V(v_b)), (MReg::V(v_b), MReg::V(v_a))],
        MInstFlags::NONE,
    );
    let cmp = func.push_inst(
        MOp::CmpReg { rn: MReg::V(v_i), rm: MReg::V(v_n), shift: None, wide: true },
        MInstFlags::NONE,
    );
    func.set_vflag_def(cmp, 0);
    let br = func.push_inst(MOp::BCond { cond: MCond::Lo, target: b_loop }, MInstFlags::TERMINATOR);
    func.set_vflag_use(br, 0);
    func.end_block(b_loop);

    // Exit: combine `v_a`, `v_b`, all 32 pressured GPRs, FP64 result, and Vec128 lane 0!
    func.begin_block(b_exit);
    let v_fp_add = func.alloc_vreg(VRegClass::Fp64);
    let v_fp_int = func.alloc_vreg(VRegClass::Gpr64);
    let v_vec_add = func.alloc_vreg(VRegClass::Vec128);
    let v_vec_lane = func.alloc_vreg(VRegClass::Gpr64);
    func.push_inst(
        MOp::FpAlu {
            op: FpAluOp::Add,
            dst: MReg::V(v_fp_add),
            rn: MReg::V(v_fp0),
            rm: Some(MReg::V(v_fp1)),
            ra: None,
            double: true,
        },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::FpAlu {
            op: FpAluOp::Fcvtzs { int_wide: true },
            dst: MReg::V(v_fp_int),
            rn: MReg::V(v_fp_add),
            rm: None,
            ra: None,
            double: true,
        },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::VecAlu {
            op: VecAluOp::Add,
            dst: MReg::V(v_vec_add),
            rn: MReg::V(v_vec0),
            rm: Some(MReg::V(v_vec1)),
            elem_size: 3,
        },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::VecAlu {
            op: VecAluOp::UmovLane { lane: 0 },
            dst: MReg::V(v_vec_lane),
            rn: MReg::V(v_vec_add),
            rm: None,
            elem_size: 3,
        },
        MInstFlags::NONE,
    );
    let mut acc = v_a;
    let extras = [v_b, v_fp_int, v_vec_lane];
    for &v in extras.iter().chain(pressure.iter()) {
        let next = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(next),
                rn: MReg::V(acc),
                rm: MReg::V(v),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        acc = next;
    }
    func.push_inst(MOp::Mov { dst: MReg::gpr(0), src: MReg::V(acc), wide: true }, MInstFlags::NONE);
    func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    func.end_block(b_exit);
    func.rebuild_cfg(alloc);
    (func, calls)
}

/// Rule 23 causal proof + `mverify` (`PostRa`) + bit-identical native ARM64 execution of
/// `allocate_mfunc_fast` vs full coalescing `allocate_mfunc` on a complex multi-block function
/// with loops, cyclic `ParallelCopy`, calls, 32+ live GPR spills, `Udiv`, `ShiftVar`, FP64,
/// and `Vec128` live across calls!
#[test]
fn mra_fast_causal_mverify_and_bit_identical_arm64_execution() {
    let alloc = test_alloc();
    let (orig, calls) = build_complex_loop_calls_spills_fp_simd(alloc);
    assert_eq!(mverify(&orig), Ok(()));

    let mut f_fast = clone_mfunc(&orig, alloc);
    let mut f_opt = clone_mfunc(&orig, alloc);

    let out_fast = must_ok_msg(
        allocate_mfunc_fast(
            &mut f_fast,
            MRaOpts { call_clobbers: &calls, fast_mode: true, verify_ir: true, ..MRaOpts::default() },
            alloc,
        ),
        "allocate_mfunc_fast must succeed",
    );
    let out_opt = must_ok_msg(
        allocate_mfunc(
            &mut f_opt,
            MRaOpts { call_clobbers: &calls, fast_mode: false, verify_ir: true, ..MRaOpts::default() },
            alloc,
        ),
        "full coalescing allocate_mfunc must succeed",
    );

    // Rule 23 causal proof: fast RA hits > 0 for fast path, 0 for full coalescing path!
    assert!(out_fast.stats.fast_ra_hits > 0, "fast RA must record fast_ra_hits > 0");
    assert_eq!(out_opt.stats.fast_ra_hits, 0, "full coalescing RA must record fast_ra_hits == 0");
    assert!(out_fast.stats.spill_slots_used > 0, "34 live GPRs across call must spill");
    assert!((23..=27).all(|r| !out_fast.clobbers.clobbers_gpr(r)));
    assert_eq!(mverify(&f_fast), Ok(()), "mra_fast output must pass PostRa mverify");
    assert_eq!(mverify(&f_opt), Ok(()), "mra full output must pass PostRa mverify");

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let callee = make_clobber_callee(alloc);
        let ex_fast = compile_executable(&f_fast, &out_fast, alloc);
        let ex_opt = compile_executable(&f_opt, &out_opt, alloc);
        // SAFETY: both functions are verified AAPCS64 `(n: u64, callee: u64) -> u64`.
        let fn_fast: extern "C" fn(u64, u64) -> u64 = unsafe { ex_fast.as_fn() };
        let fn_opt: extern "C" fn(u64, u64) -> u64 = unsafe { ex_opt.as_fn() };
        for n in [0u64, 1, 2, 5, 12, 25] {
            let got_fast = fn_fast(n, callee.code_address());
            let got_opt = fn_opt(n, callee.code_address());
            assert_eq!(got_fast, got_opt, "fast RA vs opt RA mismatch at n={n}");
        }
    }
}

#[test]
fn direct_tpde_allocator_preserves_loop_and_call_values() {
    let alloc = test_alloc();
    let (orig, calls) = build_complex_loop_calls_spills_fp_simd(alloc);
    let opts = MRaOpts { call_clobbers: &calls, verify_ir: true, ..MRaOpts::default() };
    let mut forward = clone_mfunc(&orig, alloc);
    let mut legacy = clone_mfunc(&orig, alloc);
    let (out, stats) = must_ok(allocate_mfunc_tpde_forward(&mut forward, opts, true, alloc));
    let legacy_out = must_ok(allocate_mfunc_fast(&mut legacy, opts, alloc));
    assert!(stats.spills > 0 && stats.reloads > 0);
    assert!(stats.freed_on_last_use > 0);
    assert_eq!(mverify(&forward), Ok(()));
    assert_eq!(mverify(&legacy), Ok(()));
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let callee = make_clobber_callee(alloc);
        let forward_exec = compile_executable(&forward, &out, alloc);
        let legacy_exec = compile_executable(&legacy, &legacy_out, alloc);
        // SAFETY: Both functions use the verified fixture's AAPCS64 signature.
        let forward_fn: extern "C" fn(u64, u64) -> u64 = unsafe { forward_exec.as_fn() };
        let legacy_fn: extern "C" fn(u64, u64) -> u64 = unsafe { legacy_exec.as_fn() };
        for n in [0, 1, 2, 5, 12, 25] {
            assert_eq!(
                forward_fn(n, callee.code_address()),
                legacy_fn(n, callee.code_address())
            );
        }
    }
    assert_eq!(out.stats.parallel_copies_lowered, legacy_out.stats.parallel_copies_lowered);
}

#[test]
fn direct_tpde_allocator_counts_duplicate_reads_and_keeps_tied_operands() {
    let alloc = test_alloc();
    let mut f = new_ssa(Os::MacOs);
    let b = f.new_block(false);
    let input = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
    let doubled = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
    let tied = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
    f.begin_block(b);
    let mut push = |op| f.push_inst(op, MInstFlags::NONE);
    push(MOp::Mov { dst: input, src: MReg::gpr(0), wide: true });
    push(MOp::AddReg {
        dst: doubled, rn: input, rm: input, shift: None, wide: true, sets_flags: false,
    });
    push(MOp::MovImm { dst: tied, imm: 0x1234, wide: true });
    push(MOp::Bfxil { dst: tied, rn: doubled, lsb: 4, width: 4, wide: true });
    push(MOp::Bfxil { dst: tied, rn: input, lsb: 8, width: 8, wide: true });
    push(MOp::AddReg {
        dst: MReg::gpr(0), rn: tied, rm: doubled, shift: None, wide: true, sets_flags: false,
    });
    f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    f.end_block(b);
    f.rebuild_cfg(alloc);
    let (out, stats) = must_ok(allocate_mfunc_tpde_forward(
        &mut f, MRaOpts { verify_ir: true, ..MRaOpts::default() }, true, alloc,
    ));
    assert!(stats.freed_on_last_use >= 2);
    assert_eq!(mverify(&f), Ok(()));
    assert_eq!(out.stats.spill_slots_used, 1, "only the multi-def tied value needs a home");
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let exec = compile_executable(&f, &out, alloc);
        // SAFETY: The verified function takes and returns one AAPCS64 integer.
        let run: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
        for x in [0u64, 0x33, 0x3141, u64::MAX] {
            assert_eq!(run(x), x.wrapping_mul(2).wrapping_add(0x1200 | ((x >> 8) & 0xff)));
        }
    }
}

/// Verifies `mra_fast` handles extreme single-block pressure (48 live GPRs + 36 live FP64s)
/// exercising Belady furthest-next-use eviction with bit-identical Apple Silicon execution!
#[test]
fn mra_fast_high_pressure_gpr_and_fp_eviction_executes_identically() {
    let alloc = test_alloc();
    let mut orig = new_ssa(Os::MacOs);
    let b0 = orig.new_block(false);
    orig.begin_block(b0);
    let v_x = orig.alloc_vreg(VRegClass::Gpr64);
    orig.push_inst(MOp::Mov { dst: MReg::V(v_x), src: MReg::gpr(0), wide: true }, MInstFlags::NONE);

    let mut gprs: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(48, alloc);
    for k in 0..48u16 {
        let v = orig.alloc_vreg(VRegClass::Gpr64);
        orig.push_inst(
            MOp::AddImm {
                dst: MReg::V(v),
                rn: MReg::V(v_x),
                imm12: k + 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        gprs.push(v);
    }

    let mut fps: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(36, alloc);
    for &vg in gprs.iter().take(36) {
        let vf = orig.alloc_vreg(VRegClass::Fp64);
        orig.push_inst(
            MOp::FpAlu {
                op: FpAluOp::Scvtf { int_wide: true },
                dst: MReg::V(vf),
                rn: MReg::V(vg),
                rm: None,
                ra: None,
                double: true,
            },
            MInstFlags::NONE,
        );
        fps.push(vf);
    }

    let mut g_acc = gprs[0];
    for &vg in gprs.iter().skip(1) {
        let next = orig.alloc_vreg(VRegClass::Gpr64);
        orig.push_inst(
            MOp::AddReg {
                dst: MReg::V(next),
                rn: MReg::V(g_acc),
                rm: MReg::V(vg),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        g_acc = next;
    }
    let mut f_acc = fps[0];
    for &vf in fps.iter().skip(1) {
        let next = orig.alloc_vreg(VRegClass::Fp64);
        orig.push_inst(
            MOp::FpAlu {
                op: FpAluOp::Add,
                dst: MReg::V(next),
                rn: MReg::V(f_acc),
                rm: Some(MReg::V(vf)),
                ra: None,
                double: true,
            },
            MInstFlags::NONE,
        );
        f_acc = next;
    }
    let f_int = orig.alloc_vreg(VRegClass::Gpr64);
    orig.push_inst(
        MOp::FpAlu {
            op: FpAluOp::Fcvtzs { int_wide: true },
            dst: MReg::V(f_int),
            rn: MReg::V(f_acc),
            rm: None,
            ra: None,
            double: true,
        },
        MInstFlags::NONE,
    );
    let total = orig.alloc_vreg(VRegClass::Gpr64);
    orig.push_inst(
        MOp::AddReg {
            dst: MReg::V(total),
            rn: MReg::V(g_acc),
            rm: MReg::V(f_int),
            shift: None,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    orig.push_inst(MOp::Mov { dst: MReg::gpr(0), src: MReg::V(total), wide: true }, MInstFlags::NONE);
    orig.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    orig.end_block(b0);
    orig.rebuild_cfg(alloc);

    let mut f_fast = clone_mfunc(&orig, alloc);
    let mut f_opt = clone_mfunc(&orig, alloc);
    let out_fast = must_ok_msg(
        allocate_mfunc_fast(
            &mut f_fast,
            MRaOpts { fast_mode: true, verify_ir: true, ..MRaOpts::default() },
            alloc,
        ),
        "high-pressure fast RA must succeed",
    );
    let out_opt = must_ok_msg(
        allocate_mfunc(
            &mut f_opt,
            MRaOpts { fast_mode: false, verify_ir: true, ..MRaOpts::default() },
            alloc,
        ),
        "high-pressure full RA must succeed",
    );

    assert!(out_fast.stats.fast_ra_hits > 0);
    assert!(out_fast.stats.spill_slots_used > 0);
    assert_eq!(out_opt.stats.fast_ra_hits, 0);
    assert_eq!(mverify(&f_fast), Ok(()));
    assert_eq!(mverify(&f_opt), Ok(()));

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let ex_fast = compile_executable(&f_fast, &out_fast, alloc);
        let ex_opt = compile_executable(&f_opt, &out_opt, alloc);
        // SAFETY: Both framed leaves take and return X0. The mappings
        // outlive every call in this loop.
        let fn_fast: extern "C" fn(u64) -> u64 = unsafe { ex_fast.as_fn() };
        let fn_opt: extern "C" fn(u64) -> u64 = unsafe { ex_opt.as_fn() };
        for x in [0u64, 1, 7, 100, 1024] {
            assert_eq!(fn_fast(x), fn_opt(x), "high-pressure mismatch at x={x}");
        }
    }
}

/// End-to-end `misel::emit_mfunc_ssa_a64` causal wiring proof: `fast_mode: true` MUST route
/// through `allocate_mfunc_fast` (`stats.mra.fast_ra_hits == 1`), whereas `fast_mode: false`
/// MUST route through full coalescing `allocate_mfunc` (`stats.mra.fast_ra_hits == 0`)!
#[test]
fn mra_fast_misel_wiring_causal_proof() {
    let alloc = test_alloc();
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let b0 = b.create_block(BlockKind::Normal);
    b.begin(b0);
    let a = b.param(Ty::I64);
    let bv = b.param(Ty::I64);
    let sum = b.binary(Op::Add, Flags::NONE, a, bv);
    let prod = b.binary(Op::Mul, Flags::NONE, sum, a);
    b.ret(&[prod]);
    let verified_func = must_ok_msg(b.finish_verified(), "LIR verify");

    let machine = Machine { arch: Arch::Arm64, os: Os::MacOs, features: 0 };
    let base_opts = crate::opt::misel::MIseOpts {
        machine,
        call_mode: crate::opt::CallMode::DirectBl,
        scratch_gpr_order: None,
        preserve_all_cold: false,
        call_clobbers: &[],
        internal_fast: false,
        internal_fast_calls: &[],
        fast_mode: true,
        sfi: None,
    };
    let names: &dyn Names = &LocalNoNames;
    let (_em_fast, _clob_fast, st_fast) =
        must_ok_msg(
            crate::opt::misel::emit_mfunc_ssa_a64(verified_func.verified(), names, base_opts, alloc),
            "misel fast emit",
        );
    let (_em_opt, _clob_opt, st_opt) = must_ok_msg(
        crate::opt::misel::emit_mfunc_ssa_a64(
            verified_func.verified(),
            names,
            crate::opt::misel::MIseOpts { fast_mode: false, ..base_opts },
            alloc,
        ),
        "misel opt emit",
    );

    assert_eq!(st_fast.mra.fast_ra_hits, 1, "misel fast_mode must hit allocate_mfunc_fast");
    assert_eq!(st_opt.mra.fast_ra_hits, 0, "misel opt mode must use full coalescing allocate_mfunc");
}

/// Before/after RA compile-time benchmark on large multi-block functions (400 blocks, ~3200
/// instructions, cross-block values, and calls) comparing single-pass backwards `mra_fast`
/// against full coalescing `mra`!
#[test]
fn mra_fast_compile_time_benchmark_large_fn() {
    let alloc = test_alloc();
    let n_blocks = 400usize;
    let insts_per_block = 8usize;
    let mut template = new_ssa(Os::MacOs);
    let mut calls: Vec<(u32, CallClobbers), Alloc<'static>> = Vec::new_in(alloc);

    let mut blocks = Vec::with_capacity_in(n_blocks, alloc);
    for _ in 0..n_blocks {
        blocks.push(template.new_block(false));
    }
    let v_seed = template.alloc_vreg(VRegClass::Gpr64);
    let v_fn = template.alloc_vreg(VRegClass::Gpr64);
    let mut carried = Vec::with_capacity_in(12, alloc);
    for _ in 0..12 {
        carried.push(template.alloc_vreg(VRegClass::Gpr64));
    }

    let mut chain_v = template.alloc_vreg(VRegClass::Gpr64);
    for i in 0..n_blocks {
        template.begin_block(blocks[i]);
        if i == 0 {
            template.push_inst(
                MOp::Mov { dst: MReg::V(v_seed), src: MReg::gpr(0), wide: true },
                MInstFlags::NONE,
            );
            template.push_inst(
                MOp::Mov { dst: MReg::V(v_fn), src: MReg::gpr(1), wide: true },
                MInstFlags::NONE,
            );
            template.push_inst(
                MOp::Mov { dst: MReg::V(chain_v), src: MReg::V(v_seed), wide: true },
                MInstFlags::NONE,
            );
            for (k, &vc) in carried.iter().enumerate() {
                template.push_inst(
                    MOp::AddImm {
                        dst: MReg::V(vc),
                        rn: MReg::V(v_seed),
                        imm12: u16::try_from(k + 1).unwrap_or(1),
                        shift12: false,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                );
            }
        } else {
            let mut cur = chain_v;
            for step in 0..insts_per_block {
                let next = template.alloc_vreg(VRegClass::Gpr64);
                let partner = carried[(i + step) % carried.len()];
                template.push_inst(
                    MOp::AddReg {
                        dst: MReg::V(next),
                        rn: MReg::V(cur),
                        rm: MReg::V(partner),
                        shift: None,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                );
                cur = next;
            }
            if i % 25 == 0 && i + 1 < n_blocks {
                template.push_inst(
                    MOp::Mov { dst: MReg::gpr(0), src: MReg::V(cur), wide: true },
                    MInstFlags::NONE,
                );
                let blr = template.push_inst(MOp::Blr { target: MReg::V(v_fn) }, MInstFlags::CALL);
                calls.push((blr.0, CallClobbers::C_ABI_ARM64));
                let ret_v = template.alloc_vreg(VRegClass::Gpr64);
                template.push_inst(
                    MOp::Mov { dst: MReg::V(ret_v), src: MReg::gpr(0), wide: true },
                    MInstFlags::NONE,
                );
                cur = ret_v;
            }
            chain_v = cur;
        }
        if i + 1 < n_blocks {
            template.push_inst(MOp::B { target: blocks[i + 1] }, MInstFlags::TERMINATOR);
        } else {
            template.push_inst(
                MOp::Mov { dst: MReg::gpr(0), src: MReg::V(chain_v), wide: true },
                MInstFlags::NONE,
            );
            template.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        }
        template.end_block(blocks[i]);
    }
    template.rebuild_cfg(alloc);

    // Pre-clone iterations outside timing so we measure strictly RA wall time!
    const ITERS: usize = 5;
    let mut fast_funcs: Vec<MFunc<'static>, Alloc<'static>> = Vec::with_capacity_in(ITERS, alloc);
    let mut opt_funcs: Vec<MFunc<'static>, Alloc<'static>> = Vec::with_capacity_in(ITERS, alloc);
    for _ in 0..ITERS {
        fast_funcs.push(clone_mfunc(&template, alloc));
        opt_funcs.push(clone_mfunc(&template, alloc));
    }

    let opts_fast = MRaOpts {
        call_clobbers: &calls,
        fast_mode: true,
        verify_ir: false,
        ..MRaOpts::default()
    };
    let opts_opt = MRaOpts {
        call_clobbers: &calls,
        fast_mode: false,
        verify_ir: false,
        ..MRaOpts::default()
    };

    let t_opt = std::time::Instant::now();
    for f in opt_funcs.iter_mut() {
        let out = must_ok_msg(allocate_mfunc(f, opts_opt, alloc), "full mra bench");
        assert_eq!(out.stats.fast_ra_hits, 0);
    }
    let opt_time = t_opt.elapsed();
    let opt_us = opt_time.as_micros();

    let t_fast = std::time::Instant::now();
    for f in fast_funcs.iter_mut() {
        let out = must_ok_msg(allocate_mfunc_fast(f, opts_fast, alloc), "fast mra bench");
        assert_eq!(out.stats.fast_ra_hits, 1);
    }
    let fast_time = t_fast.elapsed();
    let fast_us = fast_time.as_micros();

    // Both must pass PostRa mverify.
    assert_eq!(mverify(&fast_funcs[0]), Ok(()));
    assert_eq!(mverify(&opt_funcs[0]), Ok(()));

    eprintln!(
        "[mra_fast bench] {n_blocks} blocks ({} ops, {ITERS} iters): full mra = {opt_us} us, mra_fast = {fast_us} us (speedup = {:.2}x)",
        template.ops.len(),
        opt_time.div_duration_f64(fast_time.max(std::time::Duration::from_micros(1))),
    );
    assert!(
        fast_us < opt_us,
        "single-pass mra_fast ({fast_us} us) must be strictly faster than full coalescing mra ({opt_us} us)"
    );
}

fn eval_straight_line_gprs(ops: &[MOp], init: [u64; 31]) -> u64 {
    let mut regs: [u64; 31] = init;
    let read_gpr = |regs: &[u64; 31], r: MReg| -> u64 {
        match r {
            MReg::P(PReg::Gpr(n)) => regs[usize::from(n)],
            MReg::P(PReg::Xzr) => 0,
            MReg::P(PReg::Sp | PReg::V(_) | PReg::Nzcv) | MReg::V(_) => {
                panic!("unexpected register in GPR evaluator: {r:?}")
            }
        }
    };
    let write_gpr = |regs: &mut [u64; 31], r: MReg, val: u64| {
        match r {
            MReg::P(PReg::Gpr(n)) => regs[usize::from(n)] = val,
            MReg::P(PReg::Xzr) => {}
            MReg::P(PReg::Sp | PReg::V(_) | PReg::Nzcv) | MReg::V(_) => {
                panic!("unexpected destination register in GPR evaluator: {r:?}")
            }
        }
    };
    for &op in ops {
        if let MOp::MovImm { dst, imm, wide } = op {
            let val = if wide { imm } else { imm & 0xffff_ffff };
            write_gpr(&mut regs, dst, val);
        } else if let MOp::Mov { dst, src, wide } = op {
            let raw = read_gpr(&regs, src);
            let val = if wide { raw } else { raw & 0xffff_ffff };
            write_gpr(&mut regs, dst, val);
        } else if let MOp::AddImm { dst, rn, imm12, shift12, wide, sets_flags: false } = op {
            let addend = u64::from(imm12) << if shift12 { 12 } else { 0 };
            let sum = read_gpr(&regs, rn).wrapping_add(addend);
            let val = if wide { sum } else { sum & 0xffff_ffff };
            write_gpr(&mut regs, dst, val);
        } else if let MOp::AddReg { dst, rn, rm, shift: None, wide, sets_flags: false } = op {
            let sum = read_gpr(&regs, rn).wrapping_add(read_gpr(&regs, rm));
            let val = if wide { sum } else { sum & 0xffff_ffff };
            write_gpr(&mut regs, dst, val);
        } else if op == MOp::Ret {
            return regs[0];
        } else if op == MOp::Nop {
            continue;
        } else {
            panic!("unexpected instruction in GPR evaluator: {op:?}");
        }
    }
    panic!("test block did not terminate with Ret");
}

#[test]
fn fast_ra_evacuation_never_clobbers_fixed_physical_def() {
    let alloc = test_alloc();
    let mut f = new_ssa(Os::MacOs);
    let entry = f.new_block(false);
    let v = f.alloc_vreg(VRegClass::Gpr64);
    f.begin_block(entry);
    f.push_inst(MOp::MovImm { dst: MReg::gpr(9), imm: 5, wide: true }, MInstFlags::NONE);
    f.push_inst(MOp::MovImm { dst: MReg::V(v), imm: 42, wide: true }, MInstFlags::NONE);
    f.push_inst(
        MOp::AddImm {
            dst: MReg::gpr(10),
            rn: MReg::gpr(9),
            imm12: 1,
            shift12: false,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    f.push_inst(
        MOp::AddReg {
            dst: MReg::gpr(0),
            rn: MReg::V(v),
            rm: MReg::gpr(10),
            shift: None,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    f.end_block(entry);
    f.rebuild_cfg(alloc);

    let opts = MRaOpts { fast_mode: true, verify_ir: true, ..MRaOpts::default() };
    let out = must_ok_msg(allocate_mfunc_fast(&mut f, opts, alloc), "fast RA succeeds");
    assert_eq!(out.stats.fast_ra_hits, 1);
    assert_eq!(mverify(&f), Ok(()));
    // Previously evacuation moved `%v` from X9 into X10 (the fixed def of `add x10, x9, #1`)
    // and emitted `mov x9, x10` after the add, returning 6 + 6 = 12 instead of 42 + 6 = 48.
    assert_eq!(eval_straight_line_gprs(f.ops.as_slice(), [0u64; 31]), 48);
}

#[test]
fn fast_ra_pick_def_temp_respects_live_x16_and_x17() {
    let alloc = test_alloc();
    let build = |also_live_x17: bool| -> MFunc<'static> {
        let mut f = new_ssa(Os::MacOs);
        let entry = f.new_block(false);
        let dead = f.alloc_vreg(VRegClass::Gpr64);
        f.begin_block(entry);
        f.push_inst(MOp::MovImm { dst: MReg::gpr(16), imm: 42, wide: true }, MInstFlags::NONE);
        if also_live_x17 {
            f.push_inst(
                MOp::MovImm { dst: MReg::gpr(17), imm: 100, wide: true },
                MInstFlags::NONE,
            );
        }
        f.push_inst(MOp::MovImm { dst: MReg::V(dead), imm: 7, wide: true }, MInstFlags::NONE);
        let last_reg: u8 = if also_live_x17 { 17 } else { 16 };
        for r in 1u8..=last_reg {
            f.push_inst(
                MOp::AddReg {
                    dst: MReg::gpr(0),
                    rn: MReg::gpr(0),
                    rm: MReg::gpr(r),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(entry);
        f.rebuild_cfg(alloc);
        f
    };

    let opts = MRaOpts { fast_mode: true, verify_ir: true, ..MRaOpts::default() };

    // Case 1: X0..=X16 live across dead virtual def -> must pick X17 and preserve X16 = 42.
    let mut f_ok = build(false);
    must_ok_msg(allocate_mfunc_fast(&mut f_ok, opts, alloc), "X17 is free for dead def temp");
    assert_eq!(mverify(&f_ok), Ok(()));
    assert_eq!(eval_straight_line_gprs(f_ok.ops.as_slice(), [0u64; 31]), 42);
    assert!(f_ok.ops.iter().any(|op| {
        matches!(op, MOp::MovImm { dst, imm: 7, wide: true } if *dst == MReg::gpr(17))
    }));

    // Case 2: X0..=X17 all live across dead virtual def -> must return SpillScratchExhausted
    // rather than silently clobbering X16 or X17.
    let mut f_full = build(true);
    let err = must_err(allocate_mfunc_fast(&mut f_full, opts, alloc));
    assert!(
        matches!(err, MRaError::SpillScratchExhausted { .. }),
        "expected SpillScratchExhausted when X0..=X17 are all live, got {err:?}",
    );
}
