//! Register allocation integration tests and the shared AAPCS64 execution harness.

use crate::test_support::{must_ok, must_ok_msg, must_some_msg};
use blaze_own::{Alloc, Vec};
use blaze_tier::{CallClobbers, Os};

use super::mra::{self, MRaOpts, allocate_mfunc};
use super::mra::fixtures::{VOID_RET_LIVE_GPRS, new_ssa, test_alloc};
use crate::opt::mfunc::{
    MCond, MFunc, MFuncOpts, MInstFlags, MOp, MReg, MShift, PReg,
    VReg, VRegClass, mverify,
};
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use super::mra::MRaOut;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use crate::opt::mfunc::{AddrMode, MemSize, NO_VFLAG, mencode};

/// Shared AAPCS64 harness for post-RA fixtures with SP-relative spills starting
/// at offset zero. Save nonvolatile registers above the spills and restore them
/// on every return. Each caller must match its fixture's signature and keep the
/// executable and any indirect callees live through the last call.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub(in crate::opt) fn compile_executable(
    func: &MFunc<'static>,
    out: &MRaOut,
    alloc: Alloc<'static>,
) -> blaze_launch_rt::exec::Executable {
    // BLR writes LR even when the allocator has reserved it. Derive the
    // extra save from the body without replacing any reported save bits.
    let save_lr = func.ops.iter().enumerate().any(|(i, op)| mra::is_call_op(op, func.flags[i]));
    let gpr_mask = out.used_callee_saved_gprs | if save_lr { 1u32 << 30 } else { 0 };
    let mut save_gprs: Vec<u8, Alloc<'static>> = Vec::new_in(alloc);
    for r in 19u8..=30u8 {
        if (gpr_mask & (1u32 << u32::from(r))) != 0 {
            save_gprs.push(r);
        }
    }
    let mut save_fps: Vec<u8, Alloc<'static>> = Vec::new_in(alloc);
    for v in 8u8..=15u8 {
        if (out.used_callee_saved_fps & (1u32 << u32::from(v))) != 0 {
            save_fps.push(v);
        }
    }
    let saved_regs = must_ok_msg(u32::try_from(save_gprs.len() + save_fps.len()), "saved regs fit u32");
    let saved_bytes = must_some_msg(saved_regs.checked_mul(8), "saved bytes fit u32");
    let frame_bytes = must_some_msg(
        out.spill_bytes.checked_add(saved_bytes).and_then(|size| crate::scalar::align_u32(size, 16)),
        "test frame fits u32",
    );

    let mut wrapped = MFunc::with_rebuild_capacity(func, false, 0, 0, alloc);
    for &align in func.block_align16.iter() {
        wrapped.new_block(align);
    }
    for (ord_pos, &blk) in func.block_order.iter().enumerate() {
        wrapped.begin_block(blk);
        if ord_pos == 0 && frame_bytes > 0 {
            let (ops, len) = super::mfunc::frame_off_ops(
                MReg::SP,
                MReg::SP,
                frame_bytes,
                MReg::p(PReg::X16),
                true,
            );
            for &op in ops.iter().take(len) {
                wrapped.push_inst(op, MInstFlags::NONE);
            }
            let mut cur_off = must_ok_msg(i32::try_from(out.spill_bytes), "spill_bytes fits i32");
            for &r in save_gprs.iter() {
                wrapped.push_inst(
                    MOp::Str {
                        src: MReg::gpr(r),
                        addr: AddrMode::BaseOff { base: MReg::SP, off: cur_off },
                        size: MemSize::X64,
                    },
                    MInstFlags::MEM_WRITE,
                );
                cur_off += 8;
            }
            for &v in save_fps.iter() {
                wrapped.push_inst(
                    MOp::Str {
                        src: MReg::vec(v),
                        addr: AddrMode::BaseOff { base: MReg::SP, off: cur_off },
                        size: MemSize::D64,
                    },
                    MInstFlags::MEM_WRITE,
                );
                cur_off += 8;
            }
        }
        for i in func.block_inst_range(blk) {
            if matches!(func.ops[i], MOp::Ret) && frame_bytes > 0 {
                let mut cur_off = must_ok_msg(i32::try_from(out.spill_bytes), "spill_bytes fits i32");
                for &r in save_gprs.iter() {
                    wrapped.push_inst(
                        MOp::Ldr {
                            dst: MReg::gpr(r),
                            addr: AddrMode::BaseOff { base: MReg::SP, off: cur_off },
                            size: MemSize::X64,
                            signed: false,
                        },
                        MInstFlags::MEM_READ,
                    );
                    cur_off += 8;
                }
                for &v in save_fps.iter() {
                    wrapped.push_inst(
                        MOp::Ldr {
                            dst: MReg::vec(v),
                            addr: AddrMode::BaseOff { base: MReg::SP, off: cur_off },
                            size: MemSize::D64,
                            signed: false,
                        },
                        MInstFlags::MEM_READ,
                    );
                    cur_off += 8;
                }
                let (ops, len) = super::mfunc::frame_off_ops(
                    MReg::SP,
                    MReg::SP,
                    frame_bytes,
                    MReg::p(PReg::X16),
                    false,
                );
                for &op in ops.iter().take(len) {
                    wrapped.push_inst(op, MInstFlags::NONE);
                }
            }
            let inst = wrapped.push_inst(func.ops[i], func.flags[i]);
            if func.vflag_def[i] != NO_VFLAG {
                wrapped.set_vflag_def(inst, func.vflag_def[i]);
            }
            if func.vflag_use[i] != NO_VFLAG {
                wrapped.set_vflag_use(inst, func.vflag_use[i]);
            }
        }
        wrapped.end_block(blk);
    }
    wrapped.rebuild_cfg(alloc);
    assert_eq!(mverify(&wrapped), Ok(()), "framed post-RA MFunc must verify");
    let enc = must_ok_msg(mencode(&wrapped, alloc), "mencode must succeed");
    let mut bytes: Vec<u8, Alloc<'static>> = Vec::with_capacity_in(enc.words.len() * 4, alloc);
    for &w in enc.words.iter() {
        for b in w.to_le_bytes() {
            bytes.push(b);
        }
    }
    must_ok_msg(blaze_launch_rt::exec::Executable::new(&bytes, 0), "W^X exec mapping must succeed")
}

/// X0 has no explicit operand anywhere. Its only use is the ABI return.
pub(in crate::opt) fn check_return_passthrough(
    mut allocate: impl FnMut(&mut MFunc<'static>, MRaOpts<'static>) -> mra::MRaOut,
) {
    fn emit_store(f: &mut MFunc<'static>, imm: u64) {
        use crate::opt::mfunc::{AddrMode, MemSize};

        let tmp = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        f.push_inst(MOp::MovImm { dst: tmp, imm, wide: true }, MInstFlags::NONE);
        f.push_inst(
            MOp::Str {
                src: tmp,
                addr: AddrMode::BaseOff { base: MReg::gpr(1), off: 0 },
                size: MemSize::X64,
            },
            MInstFlags::MEM_WRITE,
        );
    }

    let alloc = test_alloc();
    for diamond in [false, true] {
        let mut f = new_ssa(Os::MacOs);
        f.ret_live_gprs = 1;
        let entry = f.new_block(false);
        f.begin_block(entry);
        let exit = if diamond {
            let left = f.new_block(false);
            let right = f.new_block(false);
            let join = f.new_block(false);
            f.push_inst(
                MOp::Cbz { rt: MReg::gpr(2), target: right, wide: true },
                MInstFlags::TERMINATOR,
            );
            f.end_block(entry);
            for (block, value) in [(left, 17), (right, 29)] {
                f.begin_block(block);
                emit_store(&mut f, value);
                f.push_inst(MOp::B { target: join }, MInstFlags::TERMINATOR);
                f.end_block(block);
            }
            f.begin_block(join);
            join
        } else {
            emit_store(&mut f, 17);
            entry
        };
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(exit);
        f.rebuild_cfg(alloc);
        // Prefer X0 over the usual X9 so the test exercises its exclusion.
        let opts = MRaOpts {
            scratch_gpr_order: Some([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
            verify_ir: true,
            ..MRaOpts::default()
        };
        let out = allocate(&mut f, opts);
        assert!(!f.is_ssa);
        assert_eq!(mverify(&f), Ok(()));
        let mut stores = 0;
        for op in f.ops.iter() {
            let (_, defs) = mra::explicit_phys_masks(op, &f.copy_pairs);
            assert_eq!(defs & 1, 0, "incoming X0 overwritten by {op:?}, diamond={diamond}");
            if matches!(*op, MOp::Str {
                addr: super::mfunc::AddrMode::BaseOff { base: MReg::P(PReg::Gpr(1)), off: 0 }, ..
            }) {
                stores += 1;
            }
        }
        assert_eq!(stores, if diamond { 2 } else { 1 });
        assert!(!out.clobbers.clobbers_gpr(0));

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = compile_executable(&f, &out, alloc);
            // SAFETY: AAPCS64 returns X0, stores one u64 through X1 and branches on X2.
            // The destination is live and aligned for the entire call.
            let run: extern "C" fn(u64, *mut u64, u64) -> u64 = unsafe { exec.as_fn() };
            let incoming = 0x1234_5678_9abc_def0u64;
            for selector in [0u64, 1] {
                let mut stored = 0u64;
                assert_eq!(run(incoming, &mut stored, selector), incoming);
                assert_eq!(stored, if diamond && selector == 0 { 29 } else { 17 });
            }
        }
    }
}

#[test]
fn incoming_x0_survives_a_local_store_until_return() {
    check_return_passthrough(|f, opts| must_ok(allocate_mfunc(f, opts, test_alloc())));
}

pub(in crate::opt) fn check_fp_return_passthrough(
    mut allocate: impl FnMut(&mut MFunc<'static>, MRaOpts<'static>) -> mra::MRaOut,
) {
    use crate::opt::mfunc::{AddrMode, MemSize};

    let mut f = new_ssa(Os::MacOs);
    f.ret_live_gprs = VOID_RET_LIVE_GPRS;
    f.ret_live_fps = 1;
    let block = f.new_block(false);
    f.begin_block(block);
    // V0 follows the thirteen V16..V28 scratch registers in allocation order.
    let values = [(); 14].map(|()| MReg::V(f.alloc_vreg(VRegClass::Fp64)));
    for (off, &dst) in (0..).step_by(8).zip(values.iter()) {
        let addr = AddrMode::BaseOff { base: MReg::gpr(0), off };
        f.push_inst(MOp::Ldr { dst, addr, size: MemSize::D64, signed: false }, MInstFlags::MEM_READ);
    }
    for (off, src) in (0..).step_by(8).zip(values) {
        let addr = AddrMode::BaseOff { base: MReg::gpr(1), off };
        f.push_inst(MOp::Str { src, addr, size: MemSize::D64 }, MInstFlags::MEM_WRITE);
    }
    f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    f.end_block(block);
    f.rebuild_cfg(test_alloc());
    allocate(&mut f, MRaOpts { verify_ir: true, ..MRaOpts::default() });
    for op in f.ops.iter() {
        let (_, defs) = mra::explicit_phys_masks(op, &f.copy_pairs);
        assert_eq!(defs & (1u64 << 32), 0, "incoming V0 overwritten by {op:?}");
    }
}

#[test]
fn incoming_v0_survives_fourteen_live_fp_values() {
    check_fp_return_passthrough(|f, opts| must_ok(allocate_mfunc(f, opts, test_alloc())));
}

pub(in crate::opt) fn check_call_passthrough(
    mut allocate: impl FnMut(&mut MFunc<'static>, MRaOpts<'_>) -> mra::MRaOut,
) {
    use crate::opt::mfunc::{AddrMode, MemSize};

    for split in [false, true] {
        let mut f = new_ssa(Os::MacOs);
        f.ret_live_gprs = VOID_RET_LIVE_GPRS;
        f.entry_live_phys = 1;
        let entry = f.new_block(false);
        f.begin_block(entry);
        let tmp = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        f.push_inst(MOp::MovImm { dst: tmp, imm: 17, wide: true }, MInstFlags::NONE);
        let addr = AddrMode::BaseOff { base: MReg::gpr(1), off: 0 };
        f.push_inst(MOp::Str { src: tmp, addr, size: MemSize::X64 }, MInstFlags::MEM_WRITE);
        let exit = if split {
            let target = f.new_block(false);
            f.push_inst(MOp::B { target }, MInstFlags::TERMINATOR);
            f.end_block(entry);
            f.begin_block(target);
            target
        } else {
            entry
        };
        let call = f.push_inst(MOp::Bl, MInstFlags::CALL);
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(exit);
        f.rebuild_cfg(test_alloc());
        let calls = [(call.0, CallClobbers::C_ABI_ARM64)];
        let opts = MRaOpts {
            scratch_gpr_order: Some([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
            call_clobbers: &calls,
            verify_ir: true,
            ..MRaOpts::default()
        };
        allocate(&mut f, opts);
        let bl = must_some_msg(f.ops.iter().position(|op| matches!(op, MOp::Bl)), "missing call");
        let mut x0 = 42;
        for op in f.ops.iter().take(bl) {
            if let MOp::MovImm { dst: MReg::P(PReg::Gpr(0)), imm, .. } = *op {
                x0 = imm;
            } else {
                let (_, defs) = mra::explicit_phys_masks(op, &f.copy_pairs);
                assert_eq!(defs & 1, 0, "unexpected X0 write before BL by {op:?}");
            }
        }
        assert_eq!(x0, 42, "wrong argument at BL, split={split}");
    }
}

#[test]
fn incoming_x0_survives_a_local_store_until_call() {
    check_call_passthrough(|f, opts| must_ok(allocate_mfunc(f, opts, test_alloc())));
}

#[test]
fn mra_allocates_loop_with_coalescing_and_executes_on_apple_silicon() {
    let alloc = test_alloc();
    let mut func = new_ssa(Os::MacOs);

    let v_n = func.alloc_vreg(VRegClass::Gpr64);
    let v_acc_init = func.alloc_vreg(VRegClass::Gpr64);
    let v_i_init = func.alloc_vreg(VRegClass::Gpr64);
    let v_acc = func.alloc_vreg(VRegClass::Gpr64);
    let v_i = func.alloc_vreg(VRegClass::Gpr64);
    let v_acc_next = func.alloc_vreg(VRegClass::Gpr64);
    let v_i_next = func.alloc_vreg(VRegClass::Gpr64);

    let b_entry = func.new_block(false);
    let b_loop = func.new_block(true);
    let b_exit = func.new_block(false);

    // Entry: v_n = x0; v_acc = 0; v_i = 1; if v_n == 0 -> b_exit
    func.begin_block(b_entry);
    func.push_inst(
        MOp::Mov { dst: MReg::V(v_n), src: MReg::p(PReg::X0), wide: true },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::MovImm { dst: MReg::V(v_acc_init), imm: 0, wide: true },
        MInstFlags::REMATERIALIZABLE,
    );
    func.push_inst(
        MOp::MovImm { dst: MReg::V(v_i_init), imm: 1, wide: true },
        MInstFlags::REMATERIALIZABLE,
    );
    func.push_parallel_copy(
        &[
            (MReg::V(v_acc), MReg::V(v_acc_init)),
            (MReg::V(v_i), MReg::V(v_i_init)),
        ],
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::Cbz { rt: MReg::V(v_n), target: b_exit, wide: true },
        MInstFlags::TERMINATOR,
    );
    func.end_block(b_entry);

    // Loop: sum_{i=1..=n} i with SSA back-edge ParallelCopy!
    func.begin_block(b_loop);
    func.push_inst(
        MOp::AddReg {
            dst: MReg::V(v_acc_next),
            rn: MReg::V(v_acc),
            rm: MReg::V(v_i),
            shift: None,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::AddImm {
            dst: MReg::V(v_i_next),
            rn: MReg::V(v_i),
            imm12: 1,
            shift12: false,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    func.push_parallel_copy(
        &[
            (MReg::V(v_acc), MReg::V(v_acc_next)),
            (MReg::V(v_i), MReg::V(v_i_next)),
        ],
        MInstFlags::NONE,
    );
    let cmp = func.push_inst(
        MOp::CmpReg { rn: MReg::V(v_i), rm: MReg::V(v_n), shift: None, wide: true },
        MInstFlags::NONE,
    );
    func.set_vflag_def(cmp, 0);
    let br = func.push_inst(
        MOp::BCond { cond: MCond::Ls, target: b_loop },
        MInstFlags::TERMINATOR,
    );
    func.set_vflag_use(br, 0);
    func.end_block(b_loop);

    // Exit: return v_acc in x0.
    func.begin_block(b_exit);
    func.push_inst(
        MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_acc), wide: true },
        MInstFlags::NONE,
    );
    func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    func.end_block(b_exit);

    func.rebuild_cfg(alloc);
    let out = must_ok_msg(
        allocate_mfunc(
            &mut func,
            MRaOpts { block_weights: &[1, 64, 1], ..MRaOpts::default() },
            alloc,
        ),
        "mra must succeed on SSA loop",
    );

    assert!(!func.is_ssa);
    assert_eq!(out.spill_bytes, 0);
    assert_eq!(out.stats.spill_slots_used, 0);
    assert_eq!(out.stats.parallel_copies_lowered, 2);
    assert!(out.stats.vregs_coalesced >= 2, "loop back-edge copies must coalesce");
    assert_eq!(mverify(&func), Ok(()));

    // Verify the hot loop body has ZERO `Mov` copies left after coalescing!
    for i in func.block_inst_range(b_loop) {
        assert!(
            !matches!(func.ops[i], MOp::Mov { .. }),
            "loop back-edge ParallelCopy must coalesce with zero Movs in b_loop: {:?}",
            func.ops[i]
        );
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let exec = compile_executable(&func, &out, alloc);
        // SAFETY: Valid AAPCS64 function taking `u64` in `X0` and returning `u64` in `X0`.
        let f: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
        for &n in &[0u64, 1, 2, 5, 10, 100, 1000] {
            assert_eq!(f(n), n * (n + 1) / 2);
        }
    }
}

#[test]
fn mra_rematerializes_movimm_under_pressure_with_zero_spills() {
    let alloc = test_alloc();
    let mut func = new_ssa(Os::MacOs);
    let b0 = func.new_block(false);

    let mut imm_vregs: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(32, alloc);
    for _ in 0..32 {
        imm_vregs.push(func.alloc_vreg(VRegClass::Gpr64));
    }

    func.begin_block(b0);
    for (k, &v) in imm_vregs.iter().enumerate() {
        let val = must_ok_msg(u64::try_from(k + 1), "k+1 fits u64");
        func.push_inst(
            MOp::MovImm { dst: MReg::V(v), imm: val, wide: true },
            MInstFlags::REMATERIALIZABLE,
        );
    }

    // Sum all 32 live `MovImm` vregs so all 32 are live simultaneously (> 21 allocatable GPRs).
    let mut acc = imm_vregs[0];
    for &v in &imm_vregs[1..] {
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
    func.push_inst(
        MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(acc), wide: true },
        MInstFlags::NONE,
    );
    func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    func.end_block(b0);

    let out = must_ok_msg(
        allocate_mfunc(&mut func, MRaOpts::default(), alloc),
        "mra must rematerialize 32 live MovImms",
    );

    assert!(!func.is_ssa);
    assert!(
        out.stats.vregs_rematerialized > 0,
        "32 live MovImms must trigger rematerialization"
    );
    assert_eq!(out.stats.spill_slots_used, 0, "rematerialization must require zero spill slots");
    assert_eq!(out.spill_bytes, 0);
    assert_eq!(mverify(&func), Ok(()));

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let exec = compile_executable(&func, &out, alloc);
        // SAFETY: Valid AAPCS64 function returning `u64` in `X0` with callee-saved regs preserved.
        let f: extern "C" fn() -> u64 = unsafe { exec.as_fn() };
        assert_eq!(f(), 32 * 33 / 2);
    }
}

#[test]
fn mra_spills_35_live_gprs_and_computes_exact_sum_on_hardware() {
    let alloc = test_alloc();
    let mut func = new_ssa(Os::MacOs);
    let b0 = func.new_block(false);

    let v_base = func.alloc_vreg(VRegClass::Gpr64);
    let mut vals: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(35, alloc);
    for _ in 0..35 {
        vals.push(func.alloc_vreg(VRegClass::Gpr64));
    }

    func.begin_block(b0);
    func.push_inst(
        MOp::Mov { dst: MReg::V(v_base), src: MReg::p(PReg::X0), wide: true },
        MInstFlags::NONE,
    );
    // Define 35 non-rematerializable runtime values: vals[k] = base + (k + 1).
    for k in 0..35 {
        let prev = if k == 0 { v_base } else { vals[k - 1] };
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(vals[k]),
                rn: MReg::V(prev),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
    }

    // Sum all 35 live values simultaneously -> forces >= 9 real stack spills & reloads!
    let mut acc = vals[0];
    for &v in &vals[1..] {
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
    func.push_inst(
        MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(acc), wide: true },
        MInstFlags::NONE,
    );
    func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    func.end_block(b0);

    let out = must_ok_msg(
        allocate_mfunc(&mut func, MRaOpts::default(), alloc),
        "mra must spill 35 live GPRs cleanly",
    );

    assert!(!func.is_ssa);
    assert!(out.stats.spill_slots_used >= 14, "35 live GPRs must spill >= 14 slots");
    assert!(out.spill_bytes >= 112 && (out.spill_bytes & 15) == 0);
    assert_ne!(out.used_callee_saved_gprs, 0);
    assert_eq!(mverify(&func), Ok(()));

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let exec = compile_executable(&func, &out, alloc);
        // SAFETY: Valid AAPCS64 function taking `base: u64` and returning `35*base + 630`.
        let f: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
        for &base in &[0u64, 1, 7, 42, 1000] {
            let expected = 35u64.wrapping_mul(base).wrapping_add(35 * 36 / 2);
            assert_eq!(f(base), expected);
        }
    }
}

#[test]
fn hot_loop_copy_only_state_survives_cold_call_pressure() {
    let alloc = test_alloc();
    let mut f = new_ssa(Os::MacOs);
    let entry = f.new_block(false);
    let header = f.new_block(false);
    let cold = f.new_block(false);
    let latch = f.new_block(false);
    let exit = f.new_block(false);
    let cursor = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
    let len = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
    let callee = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
    let carried = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
    let next = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
    f.begin_block(entry);
    f.push_parallel_copy(&[
        (cursor, MReg::gpr(0)), (callee, MReg::gpr(1)), (len, MReg::gpr(2)),
    ], MInstFlags::NONE);
    f.push_inst(MOp::B { target: header }, MInstFlags::TERMINATOR);
    f.end_block(entry);
    f.begin_block(header);
    f.push_parallel_copy(&[(carried, len)], MInstFlags::NONE);
    f.push_inst(MOp::Cbz { rt: callee, target: latch, wide: true }, MInstFlags::TERMINATOR);
    f.end_block(header);
    f.begin_block(cold);
    let call = f.push_inst(MOp::Blr { target: callee }, MInstFlags::CALL);
    f.push_inst(MOp::B { target: latch }, MInstFlags::TERMINATOR);
    f.end_block(cold);
    f.begin_block(latch);
    f.push_inst(MOp::SubImm {
        dst: next, rn: cursor, imm12: 1, shift12: false, wide: true, sets_flags: false,
    }, MInstFlags::NONE);
    f.push_parallel_copy(&[(cursor, next), (len, carried)], MInstFlags::NONE);
    f.push_inst(MOp::Cbnz { rt: cursor, target: header, wide: true }, MInstFlags::TERMINATOR);
    f.end_block(latch);
    f.begin_block(exit);
    f.push_inst(MOp::Mov { dst: MReg::gpr(0), src: len, wide: true }, MInstFlags::NONE);
    f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    f.end_block(exit);
    f.rebuild_cfg(alloc);
    // No callee registers are free, but cursor, callee and the copy-only length
    // all cross it. The synthetic latch has a lower weight than the header.
    let calls = [(call.0, CallClobbers::C_ABI_ARM64)];
    let opts = MRaOpts {
        block_weights: &[2, 64, 1, 2, 1], call_clobbers: &calls,
        reserved_gprs: super::mfunc::a64_abi::CALLEE_SAVED_GPR_MASK,
        ..MRaOpts::default()
    };
    let out = must_ok(allocate_mfunc(&mut f, opts, alloc));
    assert_eq!(out.stats.spill_slots_used, 3);
    for block in [entry, header, latch, exit] {
        for i in f.block_inst_range(block) {
            assert!(!matches!(f.ops[i], MOp::Str { .. } | MOp::Ldr { .. }), "{:?}", f.ops[i]);
        }
    }
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let junk = junk_callee(alloc);
        let code = compile_executable(&f, &out, alloc);
        // SAFETY: AAPCS64 (iterations, optional live callee, length), with LR saved.
        let run: extern "C" fn(u64, u64, u64) -> u64 = unsafe { code.as_fn() };
        for ptr in [0, junk.code_address()] {
            assert_eq!(run(5, ptr, 0x1234_5678_9abc_def0), 0x1234_5678_9abc_def0);
        }
    }
}

#[test]
fn hot_diamond_saves_the_selected_argument_only_at_the_cold_call() {
    let alloc = test_alloc();
    let mut f = new_ssa(Os::MacOs);
    let entry = f.new_block(false);
    let left = f.new_block(false);
    let right = f.new_block(false);
    let join = f.new_block(false);
    let cold = f.new_block(false);
    let exit = f.new_block(false);
    let chosen = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
    f.begin_block(entry);
    f.push_inst(MOp::Cbz { rt: MReg::gpr(0), target: right, wide: true }, MInstFlags::TERMINATOR);
    f.end_block(entry);
    for (block, input) in [(left, 2), (right, 3)] {
        f.begin_block(block);
        f.push_parallel_copy(&[(chosen, MReg::gpr(input))], MInstFlags::NONE);
        f.push_inst(MOp::B { target: join }, MInstFlags::TERMINATOR);
        f.end_block(block);
    }
    f.begin_block(join);
    f.push_inst(MOp::Cbz { rt: MReg::gpr(1), target: exit, wide: true }, MInstFlags::TERMINATOR);
    f.end_block(join);
    f.begin_block(cold);
    let call = f.push_inst(MOp::Blr { target: MReg::gpr(1) }, MInstFlags::CALL);
    f.push_inst(MOp::B { target: exit }, MInstFlags::TERMINATOR);
    f.end_block(cold);
    f.begin_block(exit);
    f.push_inst(MOp::Mov { dst: MReg::gpr(0), src: chosen, wide: true }, MInstFlags::NONE);
    f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    f.end_block(exit);
    f.rebuild_cfg(alloc);
    let calls = [(call.0, CallClobbers::C_ABI_ARM64)];
    let out = must_ok(allocate_mfunc(&mut f, MRaOpts {
        block_weights: &[64, 32, 32, 64, 1, 64], call_clobbers: &calls,
        reserved_gprs: super::mfunc::a64_abi::CALLEE_SAVED_GPR_MASK,
        ..MRaOpts::default()
    }, alloc));
    assert_eq!(out.stats.spill_slots_used, 1);
    assert_eq!(f.ops.iter().filter(|op| matches!(op, MOp::Ldr { .. } | MOp::Str { .. })).count(), 2);
    assert!(matches!(&f.ops[f.block_inst_range(cold)],
        [MOp::Str { src, addr: a, .. }, MOp::Blr { .. }, MOp::Ldr { dst, addr: b, .. }, MOp::B { .. }]
        if src == dst && a == b));
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let junk = junk_callee(alloc);
        let code = compile_executable(&f, &out, alloc);
        // SAFETY: AAPCS64 (selector, optional live callee, left, right), with LR saved.
        let run: extern "C" fn(u64, u64, u64, u64) -> u64 = unsafe { code.as_fn() };
        for ptr in [0, junk.code_address()] {
            assert_eq!(run(1, ptr, 17, 23), 17);
            assert_eq!(run(0, ptr, 17, 23), 23);
        }
    }
}

#[test]
fn mra_cold_exit_splitting_keeps_hot_loop_spill_free() {
    let alloc = test_alloc();
    let mut func = new_ssa(Os::MacOs);

    let b_entry = func.new_block(false);
    let b_loop = func.new_block(true);
    let b_hot_exit = func.new_block(false);
    let b_cold_exit = func.new_block(false);

    let v_n = func.alloc_vreg(VRegClass::Gpr64);
    let v_flag = func.alloc_vreg(VRegClass::Gpr64);

    // 14 cold-exit-only non-rematerializable values (zero uses in `b_loop`, only used in `b_cold_exit`).
    let mut cold_vals: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(14, alloc);
    for _ in 0..14 {
        cold_vals.push(func.alloc_vreg(VRegClass::Gpr64));
    }

    // 13 hot loop values (all live & used inside `b_loop`). Total live across `b_loop` = 14 + 13 + 4 = 31 > 21!
    let hot_vals: [VReg; 13] = core::array::from_fn(|_| func.alloc_vreg(VRegClass::Gpr64));

    let v_zero = func.alloc_vreg(VRegClass::Gpr64);
    let v_acc = func.alloc_vreg(VRegClass::Gpr64);
    let v_i = func.alloc_vreg(VRegClass::Gpr64);

    // Entry (weight 2): build 14 cold-exit values & 13 hot loop values.
    func.begin_block(b_entry);
    func.push_inst(
        MOp::Mov { dst: MReg::V(v_n), src: MReg::p(PReg::X0), wide: true },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::Mov { dst: MReg::V(v_flag), src: MReg::p(PReg::X1), wide: true },
        MInstFlags::NONE,
    );
    for (k, &cv) in cold_vals.iter().enumerate() {
        let add_imm = must_ok_msg(u16::try_from((k + 1) * 10), "cold offset fits imm12");
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(cv),
                rn: MReg::V(v_flag),
                imm12: add_imm,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
    }
    for k in 0..hot_vals.len() {
        let prev = if k == 0 { v_n } else { hot_vals[k - 1] };
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(hot_vals[k]),
                rn: MReg::V(prev),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
    }
    func.push_inst(
        MOp::MovImm { dst: MReg::V(v_zero), imm: 0, wide: true },
        MInstFlags::REMATERIALIZABLE,
    );
    func.push_parallel_copy(
        &[(MReg::V(v_acc), MReg::V(v_zero)), (MReg::V(v_i), MReg::V(v_zero))],
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::Cbz { rt: MReg::V(v_n), target: b_hot_exit, wide: true },
        MInstFlags::TERMINATOR,
    );
    func.end_block(b_entry);

    // Hot loop (weight 64): sums all 13 `hot_vals` into `v_acc` every iteration.
    func.begin_block(b_loop);
    let mut cur_acc = v_acc;
    for &hv in hot_vals.iter() {
        let next_acc = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(next_acc),
                rn: MReg::V(cur_acc),
                rm: MReg::V(hv),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        cur_acc = next_acc;
    }
    let v_i_next = func.alloc_vreg(VRegClass::Gpr64);
    func.push_inst(
        MOp::AddImm {
            dst: MReg::V(v_i_next),
            rn: MReg::V(v_i),
            imm12: 1,
            shift12: false,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    func.push_parallel_copy(
        &[(MReg::V(v_acc), MReg::V(cur_acc)), (MReg::V(v_i), MReg::V(v_i_next))],
        MInstFlags::NONE,
    );
    let cmp = func.push_inst(
        MOp::CmpReg { rn: MReg::V(v_i), rm: MReg::V(v_n), shift: None, wide: true },
        MInstFlags::NONE,
    );
    func.set_vflag_def(cmp, 0);
    let br = func.push_inst(
        MOp::BCond { cond: MCond::Lo, target: b_loop },
        MInstFlags::TERMINATOR,
    );
    func.set_vflag_use(br, 0);
    func.end_block(b_loop);

    // Hot exit (weight 2): if `v_flag != 0` branch to `b_cold_exit`, else return `v_acc`.
    func.begin_block(b_hot_exit);
    func.push_inst(
        MOp::Cbnz { rt: MReg::V(v_flag), target: b_cold_exit, wide: true },
        MInstFlags::TERMINATOR,
    );
    func.end_block(b_hot_exit);

    let b_ret_hot = func.new_block(false);
    func.begin_block(b_ret_hot);
    func.push_inst(
        MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_acc), wide: true },
        MInstFlags::NONE,
    );
    func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    func.end_block(b_ret_hot);

    // Cold exit (weight 1): adds all 14 `cold_vals` to `v_acc` and returns.
    func.begin_block(b_cold_exit);
    let mut cold_acc = v_acc;
    for &cv in cold_vals.iter() {
        let next_cold = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(next_cold),
                rn: MReg::V(cold_acc),
                rm: MReg::V(cv),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        cold_acc = next_cold;
    }
    func.push_inst(
        MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(cold_acc), wide: true },
        MInstFlags::NONE,
    );
    func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    func.end_block(b_cold_exit);

    // Block order: [b_entry(0), b_loop(1), b_hot_exit(2), b_ret_hot(4), b_cold_exit(3)]
    // Weights indexed by MBlock id: 0=entry(2), 1=loop(64), 2=hot_exit(2), 3=cold_exit(1), 4=ret_hot(2).
    let weights = [2u32, 64, 2, 1, 2];
    func.rebuild_cfg(alloc);
    let out = must_ok_msg(
        allocate_mfunc(
            &mut func,
            MRaOpts { block_weights: &weights, ..MRaOpts::default() },
            alloc,
        ),
        "mra with cold-exit splitting must succeed",
    );

    assert!(!func.is_ssa);
    assert!(
        out.stats.vregs_cold_split >= 14,
        "all 14 cold-exit-only vregs must be cold-split, got {}",
        out.stats.vregs_cold_split
    );
    assert_eq!(mverify(&func), Ok(()));

    // Prove the hot loop `b_loop` has ZERO spill loads or spill stores!
    for i in func.block_inst_range(b_loop) {
        assert!(
            !matches!(func.ops[i], MOp::Ldr { .. } | MOp::Str { .. }),
            "hot loop must remain 100% spill-free, found {:?}",
            func.ops[i]
        );
    }

    // Verify `b_cold_exit` actually reloads the cold-split values!
    let mut cold_reloads = 0u32;
    for i in func.block_inst_range(b_cold_exit) {
        if matches!(func.ops[i], MOp::Ldr { .. }) {
            cold_reloads += 1;
        }
    }
    assert!(cold_reloads >= 14, "cold exit must reload the split values");

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let exec = compile_executable(&func, &out, alloc);
        // SAFETY: Valid AAPCS64 function `(n, take_cold) -> u64`.
        let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
        let hot_sum_per_iter = |n: u64| -> u64 {
            // hot_vals[k] = n + (k + 1) for k in 0..13.
            13u64.wrapping_mul(n).wrapping_add(91)
        };
        let cold_bonus = |flag: u64| -> u64 {
            // cold_vals[k] = flag + 10*(k + 1) for k in 0..14 => sum = 14*flag + 10*(14*15/2) = 14*flag + 1050
            14u64.wrapping_mul(flag).wrapping_add(1050)
        };
        for &n in &[0u64, 1, 5, 20] {
            let expected_hot = n.wrapping_mul(hot_sum_per_iter(n));
            assert_eq!(f(n, 0), expected_hot);
            assert_eq!(f(n, 1), expected_hot.wrapping_add(cold_bonus(1)));
            assert_eq!(f(n, 7), expected_hot.wrapping_add(cold_bonus(7)));
        }
    }
}

#[test]
fn mra_parallel_copy_breaks_4_reg_cycle_and_executes_on_hardware() {
    let alloc = test_alloc();
    let mut func = new_ssa(Os::MacOs);
    let b0 = func.new_block(false);

    let v_a = func.alloc_vreg(VRegClass::Gpr64);
    let v_b = func.alloc_vreg(VRegClass::Gpr64);
    let v_c = func.alloc_vreg(VRegClass::Gpr64);
    let v_d = func.alloc_vreg(VRegClass::Gpr64);
    let v_s1 = func.alloc_vreg(VRegClass::Gpr64);
    let v_s2 = func.alloc_vreg(VRegClass::Gpr64);
    let v_s3 = func.alloc_vreg(VRegClass::Gpr64);

    // 4-register permutation cycle: `(x0, x1, x2, x3) <- (x1, x2, x3, x0)` via `ParallelCopy`.
    func.begin_block(b0);
    func.push_parallel_copy(
        &[
            (MReg::p(PReg::X0), MReg::p(PReg::X1)),
            (MReg::p(PReg::X1), MReg::p(PReg::X2)),
            (MReg::p(PReg::X2), MReg::p(PReg::X3)),
            (MReg::p(PReg::X3), MReg::p(PReg::X0)),
        ],
        MInstFlags::NONE,
    );
    // Pack rotated `(x0, x1, x2, x3)` into `x0 = x0 + (x1 << 8) + (x2 << 16) + (x3 << 24)`.
    func.push_inst(MOp::Mov { dst: MReg::V(v_a), src: MReg::p(PReg::X0), wide: true }, MInstFlags::NONE);
    func.push_inst(MOp::Mov { dst: MReg::V(v_b), src: MReg::p(PReg::X1), wide: true }, MInstFlags::NONE);
    func.push_inst(MOp::Mov { dst: MReg::V(v_c), src: MReg::p(PReg::X2), wide: true }, MInstFlags::NONE);
    func.push_inst(MOp::Mov { dst: MReg::V(v_d), src: MReg::p(PReg::X3), wide: true }, MInstFlags::NONE);
    func.push_inst(
        MOp::AddReg {
            dst: MReg::V(v_s1),
            rn: MReg::V(v_a),
            rm: MReg::V(v_b),
            shift: Some(MShift::Lsl(8)),
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::AddReg {
            dst: MReg::V(v_s2),
            rn: MReg::V(v_s1),
            rm: MReg::V(v_c),
            shift: Some(MShift::Lsl(16)),
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::AddReg {
            dst: MReg::V(v_s3),
            rn: MReg::V(v_s2),
            rm: MReg::V(v_d),
            shift: Some(MShift::Lsl(24)),
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    func.push_inst(MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_s3), wide: true }, MInstFlags::NONE);
    func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    func.end_block(b0);

    let out = must_ok_msg(
        allocate_mfunc(&mut func, MRaOpts::default(), alloc),
        "mra must break 4-reg ParallelCopy cycle",
    );

    assert!(!func.is_ssa);
    assert_eq!(out.stats.parallel_copies_lowered, 1);
    assert_eq!(out.spill_bytes, 0);
    assert_eq!(mverify(&func), Ok(()));
    // Cycle breaking uses `X16`, which must appear in the exact `CallClobbers` summary!
    assert!(out.clobbers.clobbers_gpr(16));

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let exec = compile_executable(&func, &out, alloc);
        // SAFETY: Valid AAPCS64 frameless leaf taking 4 `u64` args and returning packed `u64`.
        let f: extern "C" fn(u64, u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
        // `(a, b, c, d)` rotated -> `(b, c, d, a)` -> `b + (c << 8) + (d << 16) + (a << 24)`.
        assert_eq!(f(1, 2, 3, 4), 2 + (3 << 8) + (4 << 16) + (1 << 24));
        assert_eq!(
            f(0x11, 0x22, 0x33, 0x44),
            0x22 + (0x33 << 8) + (0x44 << 16) + (0x11 << 24)
        );
    }
}

#[test]
fn mra_leaf_23_live_gprs_allocates_x30_and_reserves_sfi_registers_without_spills() {
    let alloc = test_alloc();

    let build_23_live = || -> MFunc<'static> {
        let mut func = new_ssa(Os::MacOs);
        let b0 = func.new_block(false);
        let v_in = func.alloc_vreg(VRegClass::Gpr64);
        let mut gprs = [v_in; 23];
        for reg in &mut gprs {
            *reg = func.alloc_vreg(VRegClass::Gpr64);
        }
        func.begin_block(b0);
        func.push_inst(
            MOp::Mov { dst: MReg::V(v_in), src: MReg::p(PReg::X0), wide: true },
            MInstFlags::NONE,
        );
        for k in 0..gprs.len() {
            let prev = if k == 0 { v_in } else { gprs[k - 1] };
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(gprs[k]),
                    rn: MReg::V(prev),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        let mut acc = gprs[0];
        for &v in &gprs[1..] {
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
        func.push_inst(
            MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(acc), wide: true },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b0);
        func.rebuild_cfg(alloc);
        func
    };

    // 1. Leaf mode (`allow_x29_leaf: true`): 23 simultaneously live GPRs allocate `X30` (`LR`)
    //    with ZERO spills and pass `mverify` + Apple Silicon hardware execution.
    let mut func = build_23_live();
    let out = must_ok_msg(
        allocate_mfunc(
            &mut func,
            MRaOpts { allow_x29_leaf: true, ..MRaOpts::default() },
            alloc,
        ),
        "23-GPR leaf with allow_x29_leaf must allocate cleanly",
    );

    assert!(!func.is_ssa);
    assert_eq!(out.stats.spill_slots_used, 0, "23 live GPRs must fit in X0..=X15, X19..=X22 and X28..=X30");
    assert!((23..=27).all(|r| !out.clobbers.clobbers_gpr(r)), "leaf allocation must preserve SFI registers");
    assert_eq!(out.spill_bytes, 0);
    assert_ne!(out.used_callee_saved_gprs & (1u32 << 29), 0, "X29 must be reported in used_callee_saved_gprs");
    assert_ne!(out.used_callee_saved_gprs & (1u32 << 30), 0, "X30 must be reported in used_callee_saved_gprs");
    assert!(out.clobbers.clobbers_gpr(30), "X30 must appear in clobbers when allocated in leaf");
    assert!(!out.clobbers.clobbers_gpr(18), "X18 must remain untouched on macOS");
    assert_eq!(mverify(&func), Ok(()));

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let exec = compile_executable(&func, &out, alloc);
        // SAFETY: Valid AAPCS64 function saving/restoring used nonvolatiles and returning `23*base + 276`.
        let f: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
        for &base in &[0u64, 1, 7, 42, 1000] {
            let expected = 23u64.wrapping_mul(base).wrapping_add(23 * 24 / 2);
            assert_eq!(f(base), expected);
        }
    }

    // 2. Non-leaf mode (`allow_x29_leaf: false`): `X29` and `X30` stay strictly excluded.
    let mut func_no_leaf = build_23_live();
    let out_no_leaf = must_ok_msg(
        allocate_mfunc(&mut func_no_leaf, MRaOpts::default(), alloc),
        "23-GPR non-leaf allocation must succeed with spills",
    );
    assert!((23..=27).all(|r| !out_no_leaf.clobbers.clobbers_gpr(r)), "spilling must preserve SFI registers");
    assert_eq!(
        out_no_leaf.used_callee_saved_gprs & ((1u32 << 29) | (1u32 << 30)),
        0,
        "X29 and X30 must be strictly excluded when !allow_x29_leaf"
    );
    assert!(!out_no_leaf.clobbers.clobbers_gpr(30), "X30 must not be clobbered when !allow_x29_leaf");
    assert!(out_no_leaf.stats.spill_slots_used >= 2);
    assert_eq!(mverify(&func_no_leaf), Ok(()));
}

#[test]
fn mra_hot_loop_evicts_non_hot_before_long_lived_loop_counter() {
    let alloc = test_alloc();
    let mut func = new_ssa(Os::MacOs);

    let b_entry = func.new_block(false);
    let b_loop = func.new_block(true);
    let b_exit = func.new_block(false);

    let v_n = func.alloc_vreg(VRegClass::Gpr64);
    let v_base = func.alloc_vreg(VRegClass::Gpr64);
    let v_cold_base = func.alloc_vreg(VRegClass::Gpr64);
    let v_zero = func.alloc_vreg(VRegClass::Gpr64);
    let v_acc = func.alloc_vreg(VRegClass::Gpr64);
    let v_rem = func.alloc_vreg(VRegClass::Gpr64);

    // 8 entry/exit-only non-hot values (`!used_in_hot`, defined FIRST so they occupy registers
    // before the hot loop values) + 17 hot values + `v_acc` + `v_rem` = 27 live across `b_loop`
    // (> 23 GPRs). Exit has weight 2 so cold-exit pre-splitting does not trigger;
    // the pressure sweep chooses victims by hot activity and damped spill density.
    let mut non_hot_vals: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(8, alloc);
    for _ in 0..8 {
        non_hot_vals.push(func.alloc_vreg(VRegClass::Gpr64));
    }
    let hot_vals: [VReg; 17] = core::array::from_fn(|_| func.alloc_vreg(VRegClass::Gpr64));

    func.begin_block(b_entry);
    func.push_parallel_copy(
        &[
            (MReg::V(v_n), MReg::p(PReg::X0)),
            (MReg::V(v_base), MReg::p(PReg::X1)),
            (MReg::V(v_cold_base), MReg::p(PReg::X2)),
        ],
        MInstFlags::NONE,
    );
    for (k, &cv) in non_hot_vals.iter().enumerate() {
        let imm12 = must_ok_msg(u16::try_from((k + 1) * 10), "imm12");
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(cv),
                rn: MReg::V(v_cold_base),
                imm12,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
    }
    for (k, &hv) in hot_vals.iter().enumerate() {
        let imm12 = must_ok_msg(u16::try_from(k + 1), "imm12");
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(hv),
                rn: MReg::V(v_base),
                imm12,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
    }
    func.push_inst(
        MOp::MovImm { dst: MReg::V(v_zero), imm: 0, wide: true },
        MInstFlags::REMATERIALIZABLE,
    );
    func.push_parallel_copy(
        &[(MReg::V(v_acc), MReg::V(v_zero)), (MReg::V(v_rem), MReg::V(v_n))],
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::Cbz { rt: MReg::V(v_n), target: b_exit, wide: true },
        MInstFlags::TERMINATOR,
    );
    func.end_block(b_entry);

    // Long hot loop (weight 64, ~55 instructions) so `v_rem` spans a long live range while
    // only being decremented/tested at the bottom of `b_loop`.
    func.begin_block(b_loop);
    let mut cur = v_acc;
    for &hv in hot_vals.iter() {
        let t1 = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(t1),
                rn: MReg::V(cur),
                rm: MReg::V(hv),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        let t2 = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(t2),
                rn: MReg::V(t1),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        let t3 = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(t3),
                rn: MReg::V(t2),
                rm: MReg::V(hv),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        cur = t3;
    }
    let v_rem_next = func.alloc_vreg(VRegClass::Gpr64);
    func.push_inst(
        MOp::SubImm {
            dst: MReg::V(v_rem_next),
            rn: MReg::V(v_rem),
            imm12: 1,
            shift12: false,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    func.push_parallel_copy(
        &[(MReg::V(v_acc), MReg::V(cur)), (MReg::V(v_rem), MReg::V(v_rem_next))],
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::Cbnz { rt: MReg::V(v_rem), target: b_loop, wide: true },
        MInstFlags::TERMINATOR,
    );
    func.end_block(b_loop);

    // Exit (weight 2): consumes all 8 non-hot values.
    func.begin_block(b_exit);
    let mut exit_acc = v_acc;
    for &cv in non_hot_vals.iter() {
        let next = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(next),
                rn: MReg::V(exit_acc),
                rm: MReg::V(cv),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        exit_acc = next;
    }
    func.push_parallel_copy(&[(MReg::p(PReg::X0), MReg::V(exit_acc))], MInstFlags::NONE);
    func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    func.end_block(b_exit);

    let weights = [2u32, 64, 2];
    func.rebuild_cfg(alloc);
    let out = must_ok_msg(
        allocate_mfunc(
            &mut func,
            MRaOpts { allow_x29_leaf: true, block_weights: &weights, ..MRaOpts::default() },
            alloc,
        ),
        "hot loop with overflowing non-hot values must allocate cleanly",
    );

    assert!(!func.is_ssa);
    assert_eq!(
        out.stats.vregs_cold_split, 0,
        "weight-2 exit must exercise the pressure sweep's hot-vs-cold spill priority"
    );
    assert!(out.stats.spill_slots_used >= 4, "overflowing non-hot values must spill");
    assert_eq!(mverify(&func), Ok(()));

    // Prove `b_loop` has ZERO spill loads or stores (`v_rem` and all hot values stayed in regs!).
    for i in func.block_inst_range(b_loop) {
        assert!(
            !matches!(func.ops[i], MOp::Ldr { .. } | MOp::Str { .. }),
            "long-lived loop counter v_rem and hot values must never spill while !used_in_hot values exist, found {:?}",
            func.ops[i]
        );
    }

    let mut exit_reloads = 0u32;
    for i in func.block_inst_range(b_exit) {
        if matches!(func.ops[i], MOp::Ldr { .. }) {
            exit_reloads += 1;
        }
    }
    assert!(exit_reloads >= 4, "evicted non-hot values must reload in b_exit, got {exit_reloads}");

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let exec = compile_executable(&func, &out, alloc);
        // SAFETY: Valid AAPCS64 function `(n, base, cold_base) -> u64`.
        let f: extern "C" fn(u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
        for &n in &[0u64, 1, 3, 10] {
            let base = 5u64;
            let cold_base = 11u64;
            let per_iter = 34u64.wrapping_mul(base).wrapping_add(323);
            let cold_sum = 8u64.wrapping_mul(cold_base).wrapping_add(360);
            let expected = n.wrapping_mul(per_iter).wrapping_add(cold_sum);
            assert_eq!(f(n, base, cold_base), expected);
        }
    }
}

#[test]
fn mra_mega_function_sparse_liveness_stays_within_tight_memory_budget() {
    use core::alloc::{AllocError, Allocator, Layout};
    use core::ptr::NonNull;
    use core::sync::atomic::{AtomicUsize, Ordering};
    use blaze_own::Erased;
    use blaze_own::testing::TestHeap;

    /// Test allocator enforcing a hard live-byte ceiling and tracking exact peak live bytes.
    struct BudgetAlloc {
        live: AtomicUsize,
        peak: AtomicUsize,
        limit: AtomicUsize,
    }
    impl BudgetAlloc {
        fn new(limit: usize) -> Self {
            Self {
                live: AtomicUsize::new(0),
                peak: AtomicUsize::new(0),
                limit: AtomicUsize::new(limit),
            }
        }
        fn live_bytes(&self) -> usize {
            self.live.load(Ordering::Relaxed)
        }
        fn peak_bytes(&self) -> usize {
            self.peak.load(Ordering::Relaxed)
        }
        fn reset_peak_and_set_limit(&self, new_limit: usize) {
            let cur = self.live.load(Ordering::Relaxed);
            self.peak.store(cur, Ordering::Relaxed);
            self.limit.store(new_limit, Ordering::Relaxed);
        }
        fn reserve_bytes(&self, add: usize) -> Result<(), AllocError> {
            let mut cur = self.live.load(Ordering::Relaxed);
            loop {
                let next = cur.checked_add(add).ok_or(AllocError)?;
                if next > self.limit.load(Ordering::Relaxed) {
                    return Err(AllocError);
                }
                match self.live.compare_exchange_weak(
                    cur,
                    next,
                    Ordering::AcqRel,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        let mut p = self.peak.load(Ordering::Relaxed);
                        while next > p {
                            match self.peak.compare_exchange_weak(
                                p,
                                next,
                                Ordering::AcqRel,
                                Ordering::Relaxed,
                            ) {
                                Ok(_) => break,
                                Err(actual) => p = actual,
                            }
                        }
                        return Ok(());
                    }
                    Err(actual) => cur = actual,
                }
            }
        }
        fn release_bytes(&self, sub: usize) {
            self.live.fetch_sub(sub, Ordering::AcqRel);
        }
    }
    // SAFETY: All blocks come from the same TestHeap. Forward the caller's
    // layouts and zeroing request unchanged. Refusing a growth leaves the
    // old block live, and a failed heap request rolls back its reservation.
    unsafe impl Allocator for BudgetAlloc {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            self.reserve_bytes(layout.size())?;
            match TestHeap.allocate(layout) {
                Ok(ptr) => Ok(ptr),
                Err(e) => {
                    self.release_bytes(layout.size());
                    Err(e)
                }
            }
        }
        fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            self.reserve_bytes(layout.size())?;
            match TestHeap.allocate_zeroed(layout) {
                Ok(ptr) => Ok(ptr),
                Err(e) => {
                    self.release_bytes(layout.size());
                    Err(e)
                }
            }
        }
        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            // SAFETY: Caller contract matches `TestHeap::deallocate`.
            unsafe { TestHeap.deallocate(ptr, layout) };
            self.release_bytes(layout.size());
        }
        unsafe fn grow(
            &self,
            ptr: NonNull<u8>,
            old: Layout,
            new: Layout,
        ) -> Result<NonNull<[u8]>, AllocError> {
            let delta = new.size().saturating_sub(old.size());
            self.reserve_bytes(delta)?;
            // SAFETY: Caller contract matches `TestHeap::grow`.
            match unsafe { TestHeap.grow(ptr, old, new) } {
                Ok(p) => Ok(p),
                Err(e) => {
                    self.release_bytes(delta);
                    Err(e)
                }
            }
        }
        unsafe fn grow_zeroed(
            &self,
            ptr: NonNull<u8>,
            old: Layout,
            new: Layout,
        ) -> Result<NonNull<[u8]>, AllocError> {
            let delta = new.size().saturating_sub(old.size());
            self.reserve_bytes(delta)?;
            // SAFETY: Caller contract matches `TestHeap::grow_zeroed`.
            match unsafe { TestHeap.grow_zeroed(ptr, old, new) } {
                Ok(p) => Ok(p),
                Err(e) => {
                    self.release_bytes(delta);
                    Err(e)
                }
            }
        }
        unsafe fn shrink(
            &self,
            ptr: NonNull<u8>,
            old: Layout,
            new: Layout,
        ) -> Result<NonNull<[u8]>, AllocError> {
            // SAFETY: Caller contract matches `TestHeap::shrink`.
            let res = unsafe { TestHeap.shrink(ptr, old, new) };
            if res.is_ok() {
                self.release_bytes(old.size().saturating_sub(new.size()));
            }
            res
        }
    }

    // 16,384 blocks x 16,384 cross-block global VRegs:
    // 4 dense bitsets (`v_use`, `v_def`, `v_live_in`, `v_live_out`) would require:
    //   4 * 16_384 * (16_384 / 64) * 8 bytes = 128 MiB!
    // Plus one global accumulator `v_long` live across ALL 16,384 blocks!
    const N_BLOCKS: usize = 16_384;
    const DENSE_BITSET_BYTES: usize = 4 * N_BLOCKS * (N_BLOCKS / 64) * 8;
    const TIGHT_MRA_BUDGET_BYTES: usize = 12 * 1024 * 1024; // 12 MiB (< 1/10 of 128 MiB!)
    assert_eq!(DENSE_BITSET_BYTES, 128 * 1024 * 1024);

    let budget = Erased::new(BudgetAlloc::new(usize::MAX));
    let alloc = budget.handle();
    let mut func = MFunc::new(MFuncOpts {
        os: Os::MacOs,
        is_ssa: true,
        ret_live_gprs: VOID_RET_LIVE_GPRS | 1,
        alloc,
    });

    let mut blocks: Vec<crate::opt::mfunc::MBlock, Alloc<'_>> =
        Vec::with_capacity_in(N_BLOCKS, alloc);
    for _ in 0..N_BLOCKS {
        blocks.push(func.new_block(false));
    }
    let v_long = func.alloc_vreg(VRegClass::Gpr64);
    let mut chain_vregs: Vec<VReg, Alloc<'_>> = Vec::with_capacity_in(N_BLOCKS, alloc);
    for _ in 0..N_BLOCKS {
        chain_vregs.push(func.alloc_vreg(VRegClass::Gpr64));
    }

    // Block 0: defines `v_long` and `chain_vregs[0]`.
    func.begin_block(blocks[0]);
    func.push_parallel_copy(
        &[
            (MReg::V(v_long), MReg::p(PReg::X0)),
            (MReg::V(chain_vregs[0]), MReg::p(PReg::X1)),
        ],
        MInstFlags::NONE,
    );
    func.end_block(blocks[0]);

    // Blocks 1..N_BLOCKS-1: each block uses `chain_vregs[i - 1]` (making it upward-exposed /
    // global!) and defines `chain_vregs[i]`. `v_long` passes through all 16,384 blocks.
    for i in 1..(N_BLOCKS - 1) {
        func.begin_block(blocks[i]);
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(chain_vregs[i]),
                rn: MReg::V(chain_vregs[i - 1]),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.end_block(blocks[i]);
    }

    // Final block: consumes both `chain_vregs[N_BLOCKS - 2]` and `v_long` (so all 16,384
    // VRegs are genuinely upward-exposed cross-block globals!).
    let last = N_BLOCKS - 1;
    func.begin_block(blocks[last]);
    func.push_inst(
        MOp::AddReg {
            dst: MReg::V(chain_vregs[last]),
            rn: MReg::V(chain_vregs[last - 1]),
            rm: MReg::V(v_long),
            shift: None,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(chain_vregs[last]), wide: true },
        MInstFlags::NONE,
    );
    func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    func.end_block(blocks[last]);
    func.rebuild_cfg(alloc);

    // Lock in a 12 MiB headroom ceiling above `func`'s own baseline live bytes.
    let baseline_live = budget.inner().live_bytes();
    budget
        .inner()
        .reset_peak_and_set_limit(baseline_live + TIGHT_MRA_BUDGET_BYTES);

    let out = must_ok_msg(
        allocate_mfunc(&mut func, MRaOpts::default(), alloc),
        "16384x16384 mega-function must allocate cleanly under tight 12 MiB budget",
    );
    let peak_delta = budget.inner().peak_bytes().saturating_sub(baseline_live);

    assert!(!func.is_ssa);
    assert_eq!(out.stats.spill_slots_used, 0);
    assert_eq!(mverify(&func), Ok(()));
    assert!(
        peak_delta <= TIGHT_MRA_BUDGET_BYTES,
        "peak MRA allocation delta ({peak_delta} bytes) exceeded budget ({TIGHT_MRA_BUDGET_BYTES} bytes); dense bitsets alone would be {DENSE_BITSET_BYTES} bytes"
    );
}

#[test]
fn large_offset_ldp_dual_spilled_defs_preserves_both_values() {
    // Reproduces the Stage-2 `blaze::run_package::locate` crash: `Ldp` defines 2 spilled GPRs
    // (`X16` and `X17`) whose spill slots both exceed `32 KiB` (`spill_base_off = 0xa000`).
    // Previously `emit_spill_store(X16, off0, X64, X17)` emitted `add x17, sp, #0xa, lsl #12`,
    // overwriting `X17` before `post_stores[1]` stored `X17` to `[sp + off1]`.
    let alloc = test_alloc();
    let mut func = new_ssa(Os::MacOs);
    let b0 = func.new_block(false);
    let v_ptr = func.alloc_vreg(VRegClass::Gpr64);
    let v_a = func.alloc_vreg(VRegClass::Gpr64);
    let v_b = func.alloc_vreg(VRegClass::Gpr64);

    // Pin 32 non-remat GPR live ranges across the `Ldp` so ALL allocatable GPRs are busy
    // with shorter live ranges than `(v_a, v_b)` and BOTH `v_a` and `v_b` spill at `>= 0xa000`.
    let mut crowd: Vec<VReg, Alloc<'static>> = Vec::new_in(alloc);
    for _ in 0..32 {
        crowd.push(func.alloc_vreg(VRegClass::Gpr64));
    }

    func.begin_block(b0);
    func.push_inst(
        MOp::Mov { dst: MReg::V(v_ptr), src: MReg::p(PReg::X0), wide: true },
        MInstFlags::NONE,
    );
    for (idx, &vc) in crowd.iter().enumerate() {
        // Non-rematerializable `AddImm` from `v_ptr` so linear scan cannot remat them.
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(vc),
                rn: MReg::V(v_ptr),
                imm12: must_ok_msg(u16::try_from(idx + 1), "fits u16"),
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
    }
    // `Ldp` defines `v_a` and `v_b` simultaneously while all 21 GPRs are occupied.
    func.push_inst(
        MOp::Ldp {
            dst0: MReg::V(v_a),
            dst1: MReg::V(v_b),
            base: MReg::V(v_ptr),
            off: 0,
            size: crate::opt::mfunc::MemSize::X64,
            post_idx: false,
            pre_idx: false,
        },
        MInstFlags::MEM_READ,
    );
    // Keep `v_ptr` and every crowd vreg live strictly past `Ldp` (so `v_ptr` does not free
    // a register at `Ldp`), leaving 0 free GPRs for both `v_a` and `v_b`!
    let mut v_sum = v_ptr;
    for &vc in crowd.iter() {
        let next = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(next),
                rn: MReg::V(v_sum),
                rm: MReg::V(vc),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        v_sum = next;
    }
    // Return `v_a + (v_b << 1) + (v_sum - v_sum)` so the exact pair dominates.
    let v_zero = func.alloc_vreg(VRegClass::Gpr64);
    func.push_inst(
        MOp::SubReg {
            dst: MReg::V(v_zero),
            rn: MReg::V(v_sum),
            rm: MReg::V(v_sum),
            shift: None,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    let v_res = func.alloc_vreg(VRegClass::Gpr64);
    func.push_inst(
        MOp::AddReg {
            dst: MReg::V(v_res),
            rn: MReg::V(v_a),
            rm: MReg::V(v_b),
            shift: Some(MShift::Lsl(1)),
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    func.push_inst(
        MOp::AddReg {
            dst: MReg::p(PReg::X0),
            rn: MReg::V(v_res),
            rm: MReg::V(v_zero),
            shift: None,
            wide: true,
            sets_flags: false,
        },
        MInstFlags::NONE,
    );
    func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    func.end_block(b0);
    func.rebuild_cfg(alloc);

    let opts = MRaOpts { spill_base_off: 0xa000, allow_x29_leaf: false, ..MRaOpts::default() };
    let out = must_ok_msg(
        allocate_mfunc(&mut func, opts, alloc),
        "large-offset dual-spilled Ldp must allocate cleanly",
    );
    assert_eq!(mverify(&func), Ok(()));
    assert!(out.stats.spill_slots_used >= 2);

    // Structural proof: right after `Ldp x16, x17, [...]`, `X17` MUST be parked via `fmov d, x17`
    // BEFORE any `add x17, sp, #hi, lsl #12` overwrites `X17`!
    let mut saw_ldp_x16_x17 = false;
    for (i, op) in func.ops.iter().enumerate() {
        if matches!(*op, MOp::Ldp {
            dst0: MReg::P(PReg::X16), dst1: MReg::P(PReg::X17), ..
        }) {
            saw_ldp_x16_x17 = true;
            let window = &func.ops[i + 1..(i + 8).min(func.ops.len())];
            let park_pos = window.iter().position(|w| {
                matches!(
                    *w,
                    MOp::FpAlu {
                        op: crate::opt::mfunc::FpAluOp::MovFromGpr,
                        rn: MReg::P(PReg::X17),
                        double: true,
                        ..
                    }
                )
            });
            let clobber_pos = window.iter().position(|w| {
                matches!(
                    *w,
                    MOp::AddImm { dst: MReg::P(PReg::X17), rn: MReg::SP, shift12: true, .. }
                )
            });
            assert!(
                park_pos.is_some() && clobber_pos.is_some() && park_pos < clobber_pos,
                "X17 must be parked in FP scratch before `add x17, sp, #hi, lsl #12` clobbers it: window={window:?}"
            );
        }
    }
    assert!(saw_ldp_x16_x17, "test must exercise dual-spilled Ldp x16, x17");

    // Live execution proof on Apple Silicon hardware with a real `> 0xa000`-byte frame!
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        let mut framed = MFunc::with_rebuild_capacity(&func, false, 0, 0, alloc);
        let fb = framed.new_block(false);
        framed.begin_block(fb);
        // The manual frame below has 4 KiB for spills and saves only X19..X28.
        assert!(out.spill_bytes <= 0x1000);
        assert_eq!(out.used_callee_saved_gprs >> 29, 0);
        assert_eq!(out.used_callee_saved_fps, 0);
        // Reserve `0xb000` bytes on stack (`0xa000` base + `0x1000` spill + callee saves).
        framed.push_inst(
            MOp::SubImm {
                dst: MReg::SP,
                rn: MReg::SP,
                imm12: 0xb,
                shift12: true,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        // Save all callee-saved GPRs `X19..=X28` at `[sp + 0..80]`.
        for r in 19u8..=28u8 {
            framed.push_inst(
                MOp::Str {
                    src: MReg::gpr(r),
                    addr: AddrMode::BaseOff { base: MReg::SP, off: i32::from(r - 19) * 8 },
                    size: MemSize::X64,
                },
                MInstFlags::MEM_WRITE,
            );
        }
        for &op in func.ops.iter() {
            if matches!(op, MOp::Ret) {
                for r in 19u8..=28u8 {
                    framed.push_inst(
                        MOp::Ldr {
                            dst: MReg::gpr(r),
                            addr: AddrMode::BaseOff { base: MReg::SP, off: i32::from(r - 19) * 8 },
                            size: MemSize::X64,
                            signed: false,
                        },
                        MInstFlags::MEM_READ,
                    );
                }
                framed.push_inst(
                    MOp::AddImm {
                        dst: MReg::SP,
                        rn: MReg::SP,
                        imm12: 0xb,
                        shift12: true,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                );
            }
            framed.push_inst(op, MInstFlags::NONE);
        }
        framed.end_block(fb);
        framed.rebuild_cfg(alloc);
        assert_eq!(mverify(&framed), Ok(()));
        let enc = must_ok_msg(mencode(&framed, alloc), "mencode must succeed");
        let mut bytes: Vec<u8, Alloc<'static>> = Vec::with_capacity_in(enc.words.len() * 4, alloc);
        for &w in enc.words.iter() {
            for b in w.to_le_bytes() {
                bytes.push(b);
            }
        }
        let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&bytes, 0), "W^X mapping");
        // SAFETY: The framed leaf loads two u64s at X0, then returns one in X0.
        // Both the aligned pair and executable remain live for the call.
        let f: extern "C" fn(*const u64) -> u64 = unsafe { exec.as_fn() };
        let pair: [u64; 2] = [0x1122_3344_5566_7788, 0x0000_0000_0000_000a];
        let got = f(pair.as_ptr());
        let want = pair[0].wrapping_add(pair[1] << 1);
        assert_eq!(got, want, "Ldp second word (len=10) must not be clobbered by sp+0xa000");
    }
}

/// A [`chain_fn`] function and its calls' clobber rows.
struct Chain {
    func: MFunc<'static>,
    calls: Vec<(u32, CallClobbers), Alloc<'static>>,
}

/// `f(base: x0, callee: x1) -> u64` over `n_blocks >= 2` blocks in a chain (block `i` jumps
/// to `i + 1`), laid out `[0, n - 1, .., 1]` when `backwards`, else in order. The entry makes
/// `keep` values `base + 1 ..= base + keep` and writes `x2` (a physical definition the
/// forward reach carries down the chain); every later block steps a counter (from `base`)
/// by one; every `call_every`th middle block (`0`: none) calls `callee` by `blr` with the C
/// ABI's clobbers; the last block returns the counter plus the kept values
/// (`chain_expected`). The kept values are live across every block and every call.
fn chain_fn(n_blocks: usize, backwards: bool, keep: usize, call_every: usize, alloc: Alloc<'static>) -> Chain {
    assert!(n_blocks >= 2, "a chain has an entry and an exit");
    let mut func = new_ssa(Os::MacOs);
    let mut calls: Vec<(u32, CallClobbers), Alloc<'static>> = Vec::new_in(alloc);
    let mut blocks: Vec<crate::opt::mfunc::MBlock, Alloc<'static>> = Vec::with_capacity_in(n_blocks, alloc);
    for _ in 0..n_blocks {
        blocks.push(func.new_block(false));
    }
    let v_base = func.alloc_vreg(VRegClass::Gpr64);
    let v_fn = func.alloc_vreg(VRegClass::Gpr64);
    let mut kept: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(keep, alloc);
    for _ in 0..keep {
        kept.push(func.alloc_vreg(VRegClass::Gpr64));
    }
    let mut counters: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(n_blocks, alloc);
    counters.push(v_base);
    for _ in 1..n_blocks {
        counters.push(func.alloc_vreg(VRegClass::Gpr64));
    }
    let mut order: Vec<usize, Alloc<'static>> = Vec::with_capacity_in(n_blocks, alloc);
    order.push(0);
    if backwards {
        order.extend((1..n_blocks).rev());
    } else {
        order.extend(1..n_blocks);
    }

    for &i in order.iter() {
        let blk = blocks[i];
        func.begin_block(blk);
        if i == 0 {
            func.push_inst(MOp::Mov { dst: MReg::V(v_base), src: MReg::p(PReg::X0), wide: true }, MInstFlags::NONE);
            func.push_inst(MOp::Mov { dst: MReg::V(v_fn), src: MReg::gpr(1), wide: true }, MInstFlags::NONE);
            func.push_inst(MOp::MovImm { dst: MReg::gpr(2), imm: 0, wide: true }, MInstFlags::NONE);
            for (k, &v) in kept.iter().enumerate() {
                let imm12 = must_ok_msg(u16::try_from(k + 1), "a kept value's step fits imm12");
                func.push_inst(
                    MOp::AddImm { dst: MReg::V(v), rn: MReg::V(v_base), imm12, shift12: false, wide: true, sets_flags: false },
                    MInstFlags::NONE,
                );
            }
        } else {
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(counters[i]),
                    rn: MReg::V(counters[i - 1]),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            if call_every != 0 && i + 1 < n_blocks && i % call_every == 0 {
                let blr = func.push_inst(MOp::Blr { target: MReg::V(v_fn) }, MInstFlags::CALL);
                calls.push((blr.0, CallClobbers::C_ABI_ARM64));
            }
        }
        if i + 1 < n_blocks {
            func.push_inst(MOp::B { target: blocks[i + 1] }, MInstFlags::TERMINATOR);
        } else {
            let mut acc = counters[i];
            for &v in kept.iter() {
                let next = func.alloc_vreg(VRegClass::Gpr64);
                func.push_inst(
                    MOp::AddReg { dst: MReg::V(next), rn: MReg::V(acc), rm: MReg::V(v), shift: None, wide: true, sets_flags: false },
                    MInstFlags::NONE,
                );
                acc = next;
            }
            func.push_inst(MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(acc), wide: true }, MInstFlags::NONE);
            func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        }
        func.end_block(blk);
    }
    func.rebuild_cfg(alloc);
    Chain { func, calls }
}

/// What a [`chain_fn`] function returns for `base`: the counter (`base + n_blocks - 1`) plus
/// `base + 1 ..= base + keep`, wrapping.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn chain_expected(n_blocks: usize, keep: usize, base: u64) -> u64 {
    let n = must_ok_msg(u64::try_from(n_blocks), "block count fits u64");
    let k = must_ok_msg(u64::try_from(keep), "keep fits u64");
    base.wrapping_add(n - 1).wrapping_add(k.wrapping_mul(base)).wrapping_add(k * (k + 1) / 2)
}

/// A callee that overwrites caller-saved GPRs (`x0..=x17`; macOS reserves `x18`)
/// and caller-saved FP registers.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub(in crate::opt) fn junk_callee(alloc: Alloc<'static>) -> blaze_launch_rt::exec::Executable {
    let mut f = MFunc::new(MFuncOpts { os: Os::MacOs, is_ssa: false, ret_live_gprs: VOID_RET_LIVE_GPRS, alloc });
    let b0 = f.new_block(false);
    f.begin_block(b0);
    for r in 0u8..=17 {
        f.push_inst(MOp::MovImm { dst: MReg::gpr(r), imm: 0xdead_0000 + u64::from(r), wide: true }, MInstFlags::NONE);
    }
    for r in (0u8..=7).chain(16..=31) {
        f.push_inst(MOp::FpAlu {
            op: super::mfunc::FpAluOp::MovFromGpr, dst: MReg::vec(r), rn: MReg::gpr(0),
            rm: None, ra: None, double: true,
        }, MInstFlags::NONE);
    }
    f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
    f.end_block(b0);
    f.rebuild_cfg(alloc);
    let leaf = MRaOut {
        clobbers: CallClobbers::C_ABI_ARM64,
        used_callee_saved_gprs: 0,
        used_callee_saved_fps: 0,
        spill_bytes: 0,
        stats: mra::MRaStats::default(),
    };
    compile_executable(&f, &leaf, alloc)
}

/// Runs an allocated [`chain_fn`] function on hardware against [`chain_expected`], with
/// `callee` as its callee; the frame also saves `x30`, which its `blr`s overwrite.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn run_chain(chain: &Chain, out: &MRaOut, n_blocks: usize, keep: usize, callee: &blaze_launch_rt::exec::Executable, alloc: Alloc<'static>) {
    let exec = compile_executable(&chain.func, out, alloc);
    // SAFETY: an AAPCS64 function of `(base: u64, callee: u64) -> u64` whose frame saves every
    // callee-saved register it writes and `x30`; `callee` is a live AAPCS64 function.
    let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
    for base in [0u64, 1, 1000, u64::MAX - 7] {
        assert_eq!(f(base, callee.code_address()), chain_expected(n_blocks, keep, base), "n_blocks {n_blocks}, keep {keep}, base {base}");
    }
}

/// K values live across a call, for K from 1 to well past the allocatable callee-saved registers (5,
/// `x19..=x22` and `x28`) and every allocatable GPR: each allocates, in both modes, spilling what does
/// not fit, and computes its sum on hardware with a callee that destroys every caller-saved
/// register. More values across the call than callee-saved registers must spill (the control
/// that the call really constrains them).
#[test]
fn mra_allocates_k_values_live_across_a_call_for_k_past_the_register_count() {
    let alloc = test_alloc();
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    let callee = junk_callee(alloc);
    for keep in 1..=40usize {
        for fast_mode in [false, true] {
            // Blocks: entry, one middle block with the call, exit.
            let mut chain = chain_fn(3, false, keep, 1, alloc);
            assert_eq!(chain.calls.len(), 1, "one call");
            let calls = chain.calls.clone();
            let out = allocate_mfunc(&mut chain.func, MRaOpts { call_clobbers: &calls, fast_mode, ..MRaOpts::default() }, alloc)
                .unwrap_or_else(|e| panic!("{keep} values across a call (fast_mode {fast_mode}): {e}"));
            assert_eq!(mverify(&chain.func), Ok(()));
            // `keep` values and the counter cross the call; 5 available callee-saved GPRs hold them.
            if keep + 1 > 5 {
                assert!(out.stats.spill_slots_used > 0, "{keep} values across a call spill (fast_mode {fast_mode})");
            }
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            run_chain(&chain, &out, 3, keep, &callee, alloc);
        }
    }
}

/// The old forward sweep required one round per block on a reversed chain.
/// Both layouts must propagate the same argument and return registers.
#[test]
fn mra_reach_converges_on_a_chain_laid_out_backwards() {
    let alloc = test_alloc();
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    let callee = junk_callee(alloc);
    for backwards in [true, false] {
        for fast_mode in [false, true] {
            let mut chain = chain_fn(200, backwards, 4, 0, alloc);
            let out = allocate_mfunc(&mut chain.func, MRaOpts { fast_mode, ..MRaOpts::default() }, alloc)
                .unwrap_or_else(|e| panic!("a 200-block chain (backwards {backwards}, fast_mode {fast_mode}): {e}"));
            assert_eq!(mverify(&chain.func), Ok(()));
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            run_chain(&chain, &out, 200, 4, &callee, alloc);
            let _ = out;
        }
    }
}

/// The size class of a large real function (`blaze_typeck`'s `lower_node`: 341 LIR blocks,
/// 2680 instructions, many calls): 3000 blocks laid out backwards, 16 values live across all
/// of them and across a call every 50 blocks, allocated in both modes and run on hardware.
#[test]
fn mra_allocates_thousands_of_blocks_with_values_live_across_calls() {
    let alloc = test_alloc();
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    let callee = junk_callee(alloc);
    for fast_mode in [false, true] {
        let mut chain = chain_fn(3000, true, 16, 50, alloc);
        assert!(chain.calls.len() >= 50, "calls along the chain");
        let calls = chain.calls.clone();
        let out = allocate_mfunc(&mut chain.func, MRaOpts { call_clobbers: &calls, fast_mode, ..MRaOpts::default() }, alloc)
            .unwrap_or_else(|e| panic!("3000 blocks, 16 values across calls (fast_mode {fast_mode}): {e}"));
        assert_eq!(mverify(&chain.func), Ok(()));
        assert!(out.stats.spill_slots_used > 0, "17 values across a call spill");
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        run_chain(&chain, &out, 3000, 16, &callee, alloc);
    }
}
