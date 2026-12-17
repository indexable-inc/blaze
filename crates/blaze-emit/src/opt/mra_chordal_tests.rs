//! Chordal allocation probes requiring a counting allocator or executable memory.

use crate::test_support::must_ok_msg;
use blaze_ra::mra_chordal::testing::{allocate_passthrough, sparse_chain};
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use blaze_ra::mra_chordal::testing::{Shape, allocated_loop};
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use blaze_tier::CallClobbers;

#[test]
fn chordal_preserves_incoming_return_gpr() {
    super::mra_tests::check_return_passthrough(|f, opts| {
        must_ok_msg(allocate_passthrough(f, opts), "chordal passthrough allocation")
    });
}

#[test]
fn up_to_ten_thousand_instructions_have_linear_ranges_and_rewrite_size() {
    // Keep the first value live for the whole chain. Each subsequent
    // definition interferes with it and dies at the next instruction.
    use core::alloc::{AllocError, Allocator, Layout};
    use core::cell::Cell;
    use core::ptr::NonNull;
    use blaze_own::{Erased, testing::TestHeap};

    // Count cumulative allocation traffic, including all growth and temporary
    // graph storage. Allocator's default grow, grow_zeroed and shrink
    // allocate the replacement through this wrapper before freeing the old block.
    struct Traffic(Cell<usize>);

    // SAFETY: All allocations and deallocations use the same TestHeap and
    // unmodified layout. The counter is private to this single-threaded test.
    unsafe impl Allocator for Traffic {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            let total = self.0.get().checked_add(layout.size()).ok_or(AllocError)?;
            let block = TestHeap.allocate(layout)?;
            self.0.set(total);
            Ok(block)
        }

        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            // SAFETY: The caller supplies a live block returned by TestHeap.
            unsafe { TestHeap.deallocate(ptr, layout); }
        }
    }

    let mut baseline = 0;
    for n in [1_000usize, 2_000, 4_000, 8_000, 10_000] {
        let traffic = Erased::new(Traffic(Cell::new(0)));
        let bytes = must_ok_msg(
            sparse_chain(n, traffic.handle(), &traffic.inner().0),
            "chordal sparse chain",
        );
        assert!(bytes > 0);
        if n == 1_000 {
            baseline = bytes;
        } else {
            // Doublings keep geometric buffers at matching fill ratios.
            // The final 10k case straddles an extra capacity boundary.
            let factor = if n == 10_000 { 2 } else { 1 };
            let budget = baseline * (n / 1_000) * factor * 115 / 100;
            assert!(bytes <= budget, "{n} instructions allocated {bytes} bytes (limit {budget})");
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn native_parity(shape: Shape) -> super::mra::MRaOut {
    use super::mra_tests::{compile_executable, junk_callee};

    let (func, out) = must_ok_msg(allocated_loop(shape), "chordal native loop");
    assert!((23..=27).all(|r| !out.clobbers.clobbers_gpr(r)));
    let alloc = blaze_own::testing::heap().alloc();
    let callee = junk_callee(alloc);
    let exec = compile_executable(&func, &out, alloc);
    // SAFETY: Both mappings are live AAPCS64 functions. The caller takes X0 and X1
    // as inputs, returns X0, and the frame saves modified nonvolatile registers and LR.
    let call: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
    for base in [0u64, 1, 42, 0x1234] {
        let swap = if shape.rounds % 2 == 0 { 2 * 5 + 19 } else { 2 * 19 + 5 };
        let gprs: u64 = (1..=u64::from(shape.gprs))
            .map(|i| if i % 4 == 0 { i } else { base + i })
            .sum();
        let fps: u64 = (1..=u64::from(shape.fps)).map(|i| base + i).sum();
        assert_eq!(call(base, callee.code_address()), swap + gprs + fps);
    }
    out
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn apple_silicon_unspilled_loop_with_phi_swaps() {
    let out = native_parity(Shape { gprs: 13, fps: 12, rounds: 7, arms: 3, ..Shape::default() });
    assert_eq!(out.stats.chordal.spills_inserted, 0);
    assert_eq!(out.stats.chordal.colors_used, out.stats.chordal.max_clique_width);
    assert!(out.stats.chordal.coalesced_copies > 0);
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn apple_silicon_spills_both_banks_across_calls() {
    let out = native_parity(Shape {
        gprs: 38, fps: 33, rounds: 4, arms: 2, call: Some(CallClobbers::C_ABI_ARM64),
        ..Shape::default()
    });
    assert!(out.stats.chordal.spills_inserted > 0 && out.spill_bytes > 0);
    assert_ne!(out.used_callee_saved_fps, 0);
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn apple_silicon_nested_loop_preserves_live_values_across_calls() {
    // The target, two swap values and counter leave one of five nonvolatile GPRs free.
    let out = native_parity(Shape {
        gprs: 1, fps: 3, rounds: 5, arms: 4, nested: true, call: Some(CallClobbers::C_ABI_ARM64),
        ..Shape::default()
    });
    assert_ne!(out.used_callee_saved_gprs, 0);
    assert_eq!(out.stats.chordal.spills_inserted, 0);
}
