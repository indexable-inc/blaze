//! Standalone repro: generic monomorphization blockers encountered when
//! instantiating `blaze_own::HeapArena` (`std` feature), `blaze_own::Box`,
//! and `blaze_hash::Map<u64, u64, FixedState, Global>` on `origin/main` (9317054175).
//!
//! Exact resolve errors observed when instantiating those real Blaze crates:
//!   1. `crates/blaze-own/src/heap_arena.rs:55:25`:
//!      `field count mismatch in struct literal 'blaze_own__heap_arena__HeapArenaOpts'`
//!      (`#![feature(default_field_values)]` struct literal `Opts { .. }` with defaulted field).
//!   2. `crates/blaze-own/src/heap_arena.rs:150:71`:
//!      `unknown method 'map_err' on type 'MbLayout'`
//!      (`Layout::from_size_align` returns bare `MbLayout` instead of `Result<Layout, LayoutError>`).
//!   3. `crates/blaze-own/src/alloc_ref.rs:259:19`:
//!      `unresolved value path 'allocate'` (inside `Header::of::<A>()` vtable construction).
//!   4. `crates/blaze-own/src/boxed.rs:84:30`:
//!      `internal: expr kind 12 failed without diagnostic` when monomorphizing `Box::new_in`.
//!   5. `crates/blaze-hash/src/plain.rs:190:14` & `sip.rs:121:15`:
//!      `min_specialization` selects blanket `default fn KeyHash::hash_key` on `FixedState`
//!      -> `unknown method 'hash_one' on type 'blaze_hash__FixedState'`, and
//!      `unknown method 'hash' on type 'u64'` for `SipKey`.
//!
//! Minimal self-contained repro for blockers (1) and (2):

use core::alloc::Layout;

struct ArenaOpts {
    chunk: usize = 4096,
}

fn check_layout(size: usize) -> Result<Layout, u32> {
    Layout::from_size_align(size, 16).map_err(|_| 1u32)
}

fn main() {
    let opts = ArenaOpts { .. };
    let ok = check_layout(opts.chunk).is_ok();
    println!("chunk={} ok={}", opts.chunk, ok);
}
