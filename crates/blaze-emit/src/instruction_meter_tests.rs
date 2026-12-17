use blaze_lir::{BlockKind, Builder, Full, builder::Variadic, func::Conv, verify};
use blaze_own::Vec;
use blaze_sfi_verify::{SfiVerifyPolicy, verify_aarch64_metered_blob};
use blaze_tier::{Arch, Machine, Named, Names, Os, Outside, RoutinePlaces};

use crate::test_support::{must_ok, must_ok_msg, must_some};
use crate::{SfiEmitConfig, emit_sota_sfi_a64};

struct NoNames;

impl Names for NoNames {
    fn name(&self, _: Outside) -> Option<Named<'_>> {
        None
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

#[test]
fn instruction_meter_charges_emitted_loop_before_executing_it() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut builder: Builder<_, Full> = Builder::new_in(64, alloc);
    let signature = builder.sig(Conv::C, Variadic::No, &[], &[]);
    builder.set_signature(signature);
    let entry = builder.create_block(BlockKind::Normal);
    let loop_body = builder.create_block(BlockKind::Normal);
    builder.begin(entry);
    builder.jump((loop_body, &[]));
    builder.begin(loop_body);
    builder.jump((loop_body, &[]));

    let function = must_ok_msg(builder.finish_checked(), "LIR loop builds");
    let verified = must_ok_msg(verify(function.view()), "LIR loop verifies");
    let (emitted, _, _) = must_ok_msg(emit_sota_sfi_a64(
        verified,
        &NoNames,
        Machine { arch: Arch::Arm64, os: Os::MacOs, features: Machine::LSE },
        SfiEmitConfig::uxtw_4gib().with_instruction_metering(),
        alloc,
    ), "metered emission succeeds");
    assert_eq!(emitted.code.len() % 4, 0);
    let mut words = Vec::with_capacity_in(emitted.code.len() / 4, alloc);
    for bytes in emitted.code.chunks_exact(4) {
        words.push(u32::from_le_bytes(must_ok_msg(bytes.try_into(), "instruction word")));
    }
    verify_aarch64_metered_blob(&words, SfiVerifyPolicy::Uxtw4GiB)
        .unwrap_or_else(|error| panic!("word {}: {}", error.word_index(), error.reason()));

    for budget in [0, 1, 7, 64, 1024] {
        assert_eq!(execute_loop(&words, budget), (blaze_code::trap::OUT_OF_FUEL, budget, u64::MAX));
    }
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    native_meter::check(&words, &emitted.code);
}

/// Interpret the AArch64 subset used by this branch-only fixture. Count payload independently
/// of the immediate encoded by the emitter, and bound the run even if a charge is missing.
fn execute_loop(words: &[u32], budget: u64) -> (u32, u64, u64) {
    let mut pc = 0usize;
    let mut fuel = budget;
    let mut borrow = false;
    let mut executed = 0;
    for _ in 0..4 * (budget + 1) + 32 {
        let word = words[pc];
        if let Some(immediate) = blaze_code::trap::brk(word) {
            assert!(borrow);
            return (immediate, executed, fuel);
        }
        match word {
            w if w & 0xffc0_03ff == 0xf100_037b => {
                (fuel, borrow) = fuel.overflowing_sub(u64::from((w >> 10) & 0xfff));
                pc += 1;
            }
            w if w & 0xff00_001f == 0x5400_0003 => {
                let delta = (((w >> 5) & 0x7ffff) << 13).cast_signed() >> 13;
                pc = if borrow { branch_target(pc, delta) } else { pc + 1 };
            }
            w if w & 0xfc00_0000 == 0x1400_0000 => {
                let delta = (w << 6).cast_signed() >> 6;
                pc = branch_target(pc, delta);
                executed += 1;
            }
            0xd503_201f => {
                pc += 1;
                executed += 1;
            }
            _ => panic!("unexpected instruction {word:#010x} at word {pc}"),
        }
    }
    panic!("emitted loop did not trap within its instruction budget");
}

fn branch_target(pc: usize, delta: i32) -> usize {
    must_some(pc.checked_add_signed(must_ok(isize::try_from(delta))))
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod native_meter {
    use crate::test_support::{must_ok, must_ok_msg, must_some_msg};
    use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

    use blaze_launch_rt::exec::Executable;
    use blaze_sys::posix::signal::{self, SA_SIGINFO, SIGTRAP, sigaction, siginfo_t, ucontext_t};

    static TRAP_PC: AtomicU64 = AtomicU64::new(0);
    static TRAPPED_FUEL: AtomicU64 = AtomicU64::new(0);

    /// # Safety
    /// Only Darwin's SA_SIGINFO trampoline may supply the writable signal context.
    unsafe extern "C" fn on_trap(_: i32, _: *mut siginfo_t, context: *mut ucontext_t) {
        // SAFETY: Darwin passes a live writable machine context to this SA_SIGINFO
        // handler. Access only saved PC and x27, without borrowing the entire
        // register file (including reserved fields). The checked PC precedes exit.
        unsafe {
            let regs = &raw mut (*(*context).uc_mcontext).__ss;
            let pc = (*regs).__pc;
            if pc != TRAP_PC.load(Relaxed) {
                signal::abort();
            }
            TRAPPED_FUEL.store((*regs).__x[27], Relaxed);
            (*regs).__pc = pc.wrapping_add(4);
        }
    }

    pub(super) fn check(words: &[u32], code: &[u8]) {
        // The fixture only branches and adjusts x27, so x9 can hold the caller's x27.
        // The prefix falls into the unmodified emitted function. The suffix returns
        // from the exact trap PC confirmed by the signal handler.
        let entry = [0xaa1b_03e9u32, 0xaa00_03fb];
        let exit = [0xaa09_03fbu32, 0xd65f_03c0];
        let trap = must_some_msg(words.iter().position(|&w| {
            blaze_code::trap::brk(w) == Some(blaze_code::trap::OUT_OF_FUEL)
        }), "emitted OUT_OF_FUEL trap");
        assert_eq!(trap + 1, words.len());
        let executable = must_ok_msg(Executable::written(code.len() + 16, 0, |out, _| {
            for (dst, word) in out[..8].chunks_exact_mut(4).zip(entry) {
                dst.copy_from_slice(&word.to_le_bytes());
            }
            out[8..8 + code.len()].copy_from_slice(code);
            for (dst, word) in out[8 + code.len()..].chunks_exact_mut(4).zip(exit) {
                dst.copy_from_slice(&word.to_le_bytes());
            }
        }), "meter test code maps");
        let address = executable.code_address();
        TRAP_PC.store(address + 8 + must_ok(u64::try_from(trap * 4)), Relaxed);
        let handler = sigaction {
            sa_sigaction: (on_trap as *const ()).expose_provenance(),
            sa_flags: SA_SIGINFO,
            ..sigaction::DEFAULT
        };
        // SAFETY: the handler uses the documented signal context and restores the
        // previous action after these synchronous calls.
        let previous = must_ok_msg(unsafe { signal::set_action(SIGTRAP, &handler) }, "install SIGTRAP handler");
        // SAFETY: the mapping stays live, and the prefix/suffix implement AAPCS64
        // around the verified branch-only fixture.
        let function = unsafe { executable.as_fn::<extern "C" fn(u64)>() };
        let mut observed = [0; 5];
        for (result, budget) in observed.iter_mut().zip([0, 1, 7, 64, 1024]) {
            TRAPPED_FUEL.store(0, Relaxed);
            function(budget);
            *result = TRAPPED_FUEL.load(Relaxed);
        }
        // SAFETY: this restores the previously installed action.
        must_ok_msg(unsafe { signal::set_action(SIGTRAP, &previous) }, "restore SIGTRAP handler");
        assert_eq!(observed, [u64::MAX; 5]);
    }
}
