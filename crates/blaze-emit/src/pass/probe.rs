//! Stack probes (THREADS.md D3): a frame larger than a guard page must not step over it.
//!
//! The rule, from the pinned library (std/src/sys/pal/unix/stack_overflow/handler_signal.rs,
//! 19-20): "We've got guard pages (unmapped pages) at the end of every thread's stack, so if a
//! thread ends up running into the guard page it'll trigger"; and 109: "Even for
//! panic=immediate-abort, installing the guard pages is important for soundness." A function
//! whose `sp` drops by more than a guard before it writes below can land its first store in
//! whatever mapping lies under the guard: no Rust program may do that.
//!
//! The bound is [`PROBE_STEP`], 4096 bytes: the smallest page among the hosts (Linux arm64
//! with 4 KiB pages; macOS's is 16 KiB), so never wider than any guard.
//!
//! # How far `sp` drops
//!
//! The prologue saves FP and LR at `entry - 16` (or `entry - 80` for Windows variadics).
//! The two words at
//! `frame_at` then take `F` (the frame) off `sp`; a function whose slots ask more than 16 bytes
//! of alignment (`most_align`) then rounds `sp` down, which drops it by up to `most_align - 16`
//! more (`entry` and `F` are multiples of 16). So the drop below the `stp`'s write is at most
//! `D = F + (most_align - 16)`, and a function with `entry_sp + D <= PROBE_STEP` pays nothing: its two
//! `sub`s stay, no word is added anywhere. (The first version counted `F` alone: a 4080-byte
//! frame with a 1 KiB-aligned slot then dropped up to 5088 bytes untouched.)
//!
//! # Where the probe code lives
//!
//! The frame's size is final when the last instruction is lowered: it depends on the staging
//! words and the `byval` copies, which grow while lowering, and on nothing placed after the
//! code. So [`Pass::place_frame`] runs first in `finish`, before any literal word or data row:
//! a larger frame's two words become `b tail; nop`, and the tail is placed right after the
//! function's last instruction. Every instruction then lies inside the instructions the record
//! form counts (`form.insts`, set by `finish_record` after this; record_check.rs
//! `no_address_word` and record_tests.rs `holds` check the first `insts` bytes and refuse a
//! byte after them that is not a data row). The first version placed the tail in `settle`,
//! after the data, and broke that invariant.
//!
//! ```text
//! tail: movz x17, #(F & 0xffff)
//!       movk x17, #(F >> 16), lsl #16
//! loop: sub  sp, sp, #1, lsl #12      // one step down          } only when F >= 4096: the
//!       str  xzr, [sp]                // touch it: a guard faults } loop runs at least once
//!       sub  x17, x17, #1, lsl #12    //                           } and must not take x17
//!       cmp  x17, #1, lsl #12         //                           } below zero
//!       b.hs loop                     // another whole step left   }
//!       sub  sp, sp, x17, uxtx        // the rest, under one step
//!       str  xzr, [sp]                // only when most_align > 16: the rounding may drop more
//!       b    frame_at + 8
//! ```
//!
//! Untouched stretches: between the `stp` and the first touch, 4096 - 8 bytes; between two
//! touches, 4096 - 8; below the last loop touch, `x17 < 4096` bytes. With `most_align > 16`
//! the closing `str` touches the frame's bottom before the rounding, so the stretch under it is
//! the rounding's drop, at most `most_align - 16 <= 4080` (`MOST_SLOT_ALIGN` is 4 KiB). The loop
//! runs while `x17 >= 4096` (`b.hs`). THREADS.md D3 writes `b.hi` (`x17 > 4096`); that leaves a
//! whole 4096 bytes untouched below the last touch when `F` is a multiple of 4096, which at a
//! page-aligned last touch is exactly a 4 KiB guard, stepped over by the next write: `b.hs` is
//! the smallest change that keeps every stretch under a page (src/probe_tests.rs,
//! `a_1_mib_frame_touches_each_4096_bytes`, runs the tail on an 8 KiB frame and fails on `b.hi`).
//!
//! `x16`/`x17` are free at the prologue (AAPCS64 6.1.1: intra-procedure-call scratch, and no
//! parameter lives there); `lr` is already saved; the frame's address rows are `fp`-based from
//! `add fp, sp, #0` on, which runs before `frame_at`, so the tail needs no unwind row of its
//! own, and it makes no call, so no call-site row covers it. The tail is placed before every
//! patch is resolved (`settle`) and before any literal or data row, so no patch, literal or data
//! offset moves.

use core::alloc::Allocator;

use super::{FRAME_LIMIT, Pass};
use crate::{
    EmitError,
    enc::{self, Cond, Field, SP, Size, ZR},
    enc_probe::{self, X17},
};

/// The step the probes walk down by, and the most `sp` may drop below the prologue's saved
/// `fp`/`lr` (those 16 bytes included) and pay nothing: the smallest page among the hosts. The
/// Fast tier (compose/emit.rs, `prologue`) probes a frame past it by this same bound, with this
/// file's sequence as the table's `glue::PROBE` template (table_gen/arm64_glue.rs).
pub(crate) const PROBE_STEP: u32 = 4096;

/// Subtract the whole pages of an ARM64 stack allocation, touching each
/// page in order. X17 is scratch both on entry and before the call target is
/// loaded. The caller subtracts the remaining bytes with its usual immediate.
pub(crate) fn whole_pages(bytes: u32) -> [u32; 5] {
    debug_assert!(bytes >= PROBE_STEP && u64::from(bytes) < FRAME_LIMIT);
    [
        enc::movz(X17, bytes / PROBE_STEP, 0),
        enc::sub_imm(SP, SP, PROBE_STEP >> 12, true),
        enc::str(Size::X, ZR, SP, 0),
        enc::sub_imm(X17, X17, 1, false),
        enc::cbnz(X17, -3),
    ]
}

impl<A: Allocator> Pass<'_, '_, A> {
    /// The frame size including alignment slack and the offset of the `byval`
    /// copies. Both are final once the last instruction is lowered.
    fn frame_bytes(&self, most_align: u64) -> Result<(u32, u32), EmitError> {
        let too_large = EmitError::TooLarge { what: "the frame (16 MiB)" };
        let staging_bytes = self.staging.checked_mul(8).ok_or(too_large)?;
        let end = self.staging_at.checked_add(staging_bytes).ok_or(too_large)?;
        let copies = super::byval_range(end, self.byval_most, super::MOST_BYVAL_ALIGN)?;
        let slack = most_align.checked_sub(16).ok_or(too_large)?;
        let frame = crate::scalar::align_u64(u64::from(copies.end), 16)
            .and_then(|n| n.checked_add(slack)).ok_or(too_large)?;
        if frame >= FRAME_LIMIT {
            return Err(too_large);
        }
        let Ok(bytes) = u32::try_from(frame) else {
            return Err(EmitError::TooLarge { what: "the aligned frame size in bytes (u32)" });
        };
        Ok((bytes, copies.start))
    }

    /// Writes the frame's adjustment at `frame_at` (the two words the prologue reserved after
    /// `add fp, sp, #0`): the two `sub`s when `sp`'s whole drop stays within [`PROBE_STEP`],
    /// else `b tail; nop` and the probing tail placed right after the last instruction (module
    /// doc). Called once, first in `finish`, after the last instruction is lowered and before
    /// any literal word or data row is placed.
    pub(super) fn place_frame(&mut self, frame_at: u32, most_align: u64) -> Result<(), EmitError> {
        let (frame, byval_at) = self.frame_bytes(most_align)?;
        let second = frame_at.checked_add(4)
            .ok_or(EmitError::TooLarge { what: "the second frame adjustment instruction's offset" })?;
        self.patch_restores(frame)?;
        for i in 0..self.byval_fixes.len() {
            let &(at, rd, off) = self.byval_fixes.get(i)
                .ok_or(EmitError::Record { why: "missing byval address fixup" })?;
            let too_large = EmitError::TooLarge { what: "a `byval` address fixup" };
            let to = byval_at.checked_add(off).filter(|&to| to <= frame).ok_or(too_large)?;
            self.set(at, enc::add_imm(rd, SP, to >> 12, true))?;
            self.set(at.checked_add(4).ok_or(too_large)?, enc::add_imm(rd, rd, to & 0xfff, false))?;
        }
        // Include all saved pairs and up to most_align - 16 more bytes of rounding.
        let drop = u64::from(frame).checked_add(most_align - 16 + u64::from(self.entry_sp))
            .ok_or(EmitError::TooLarge { what: "the stack probe distance" })?;
        if drop <= u64::from(PROBE_STEP) {
            self.set(frame_at, enc::sub_imm(SP, SP, frame >> 12, true))?;
            self.set(second, enc::sub_imm(SP, SP, frame & 0xfff, false))?;
            return Ok(());
        }
        let too_far = EmitError::TooLarge { what: "the stack-probe tail past a `b`'s reach (128 MiB)" };
        if self.out.bytes.len() % 4 != 0 {
            return Err(EmitError::Record { why: "the instructions do not end on a whole word before the stack-probe tail" });
        }
        let tail = self.here();
        self.put(enc::movz(X17, frame & 0xffff, 0));
        self.put(enc::movk(X17, frame >> 16, 1));
        let step = PROBE_STEP >> 12;
        if frame >= PROBE_STEP {
            let probe_loop = self.here();
            self.put(enc::sub_imm(SP, SP, step, true));
            self.put(enc::str(Size::X, ZR, SP, 0));
            self.put(enc::sub_imm(X17, X17, step, true));
            self.put(enc_probe::cmp_imm_lsl12(X17, step));
            let back = Field::Imm19
                .patch(enc::b_cond(Cond::Hs, 0), i64::from(probe_loop) - i64::from(self.here()))
                .ok_or(too_far)?;
            self.put(back);
        }
        self.put(enc_probe::sub_ext_uxtx(SP, SP, X17));
        if most_align > 16 {
            self.put(enc::str(Size::X, ZR, SP, 0));
        }
        let resume = Field::Imm26.patch(enc::b(0), i64::from(frame_at) + 8 - i64::from(self.here())).ok_or(too_far)?;
        self.put(resume);
        let enter = Field::Imm26.patch(enc::b(0), i64::from(tail) - i64::from(frame_at)).ok_or(too_far)?;
        self.set(frame_at, enter)?;
        self.set(second, enc_probe::NOP)?;
        Ok(())
    }
}
