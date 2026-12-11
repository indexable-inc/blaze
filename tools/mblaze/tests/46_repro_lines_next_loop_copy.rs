//! Standalone repro: iterator `.next()` value-copy bug in `emit_c99.c`
//! (live sibling of the PR #3550 `blaze_semver::ident::cmp_pre_text` bug).
//!
//! Diagnosis of PR #3550's `blaze_semver` `ident::cmp_pre_text` equal-strings bug:
//!   - Root cause in PR #3550 (b6a03ae8ea): `MB_RT_STR_SPLIT_NEXT` in `emit_c99.c`
//!     copied `xs` into a local temporary `_mb_so` before calling
//!     `mb_str_split_iter_next(&_mb_so, ...)`, so `xs.next()` never advanced `xs`
//!     and equal strings infinite-looped.
//!   - Fixed in PR #3553 (0b17e52a3b, `emit_c99.c:11803-11827`) by checking
//!     `bool place = ...` and passing `&(recv)` directly. Equal-string checks are
//!     now enabled and passing in `stage1_live_harness.c::run_semver()`.
//!
//! Live unfixed siblings of the EXACT same bug class on `origin/main` (9317054175):
//!   1. `MB_RT_LINES_NEXT` (`tools/mblaze/src/emit_c99.c:11843-11874`): copies
//!      `MbLines _mb_lo = recv;` by value and calls `mb_lines_next(&_mb_lo, ...)`,
//!      so `it.next()` never advances `it`.
//!   2. `MB_RT_SKIP_WHILE_CHARS_NEXT` (`tools/mblaze/src/emit_c99.c:12167-12209`):
//!      copies `sw = recv;` by value and mutates `sw.inner`, so `it.next()` never
//!      advances `it`.
//!
//! Expected output once fixed: `lines=3`
//! Actual output on `origin/main` (9317054175): `lines=100` (hits safety cap; would infinite-loop)

fn main() {
    let mut it = "alpha\nbeta\ngamma".lines();
    let mut count: u32 = 0;
    while count < 100 {
        match it.next() {
            Some(_) => count += 1,
            None => break,
        }
    }
    println!("lines={}", count);
}
