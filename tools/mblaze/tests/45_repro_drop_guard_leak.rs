//! Regression for scope-exit cleanup of `core::mem::DropGuard` in the C99 emitter.
//!
//! Two severe Stage-1 runtime bugs discovered live via `stage1-live` under ASan+UBSan:
//!   1. **Crash / data corruption**: `blaze_own::indexed_vec::RawParts::extend_elem_unchecked`
//!      (called by `blaze_own::cap::BitCol::from_elem` and `Vec::from_elem`) uses
//!      `let mut guard = DropGuard::new(&mut written, |w| { *len_slot = I::from_usize(*w); });`
//!      to commit `self.len` on scope exit. The old emitter produced only `(void)guard;`,
//!      leaving `self.len` at 0 and crashing immediately with:
//!      `mblaze runtime trap (index out of bounds: index 0 >= len 0)` on first `set(0, true)`.
//!   2. **100% buffer leak on `.free()`**: `blaze_own::cap::Vec::free`,
//!      `blaze_own::cap::Box::free`, `blaze_own::indexed_vec::RawParts::free_in`, and
//!      `blaze_hash::cap::Map::free` / `Set::free` wrap `alloc.deallocate(...)` in
//!      `let _dealloc = DropGuard::new(...)`. Skipping the guard on scope exit leaked
//!      each container's final backing slab.
//!
//! Expected output: `drop_guard_fired=1`
//! Previous output (9317054175): `drop_guard_fired=0`

use core::mem::DropGuard;

fn run_guard(flag: &mut u32) {
    let _g = DropGuard::new(flag, |f: &mut u32| {
        *f += 1;
    });
}

fn main() {
    let mut fired: u32 = 0;
    run_guard(&mut fired);
    assert_eq!(fired, 1u32);
    println!("drop_guard_fired={}", fired);
}
