//! Atomics run on this Mac, with the LSE forms and with the exclusive load/store loops: every
//! `atomic_rmw` kind at every size and ordering against Rust's own arithmetic, `cmpxchg`
//! succeeding and failing, ordered loads and stores, fences, and two threads racing
//! `fetch_add`s to an exact total.

#![cfg(target_arch = "aarch64")]

use std::alloc::Global;
use std::arch::is_aarch64_feature_detected;

use blaze_lir::{
    AtomicRmw, Builder, Flags, Full, IntCond, Op, Ordering, Ty, Value,
    builder::{MemAttrs, Param, Variadic},
    func::{BlockKind, Conv, Func},
};

use crate::test_support::{must_ok, must_ok_msg};
use crate::{
    Isa,
    tests::{WIDTHS, emitted_for, mask, run},
};

fn isa(lse: bool) -> Isa {
    Isa { arch: crate::Arch::Arm64, lse, os: crate::tests::HOST_OS }
}

/// Whether the host AArch64 CPU implements FEAT_LSE (`cas`/`ldadd`/`swp`/etc.). Emitting LSE
/// code is always tested, but executing it is skipped on ARMv8.0 hosts lacking LSE to avoid
/// `SIGILL`.
pub(super) fn host_lse() -> bool {
    is_aarch64_feature_detected!("lse")
}

/// `f(params) = body(params)`, returning the values `body` gives, of types `rets`.
fn function(
    params: &[Ty],
    rets: &[Ty],
    body: impl FnOnce(&mut Builder<Global, Full>, &[Value]) -> Vec<Value>,
) -> Func<Global> {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let test_alloc = blaze_own::testing::heap().alloc();
    let sig = with alloc = test_alloc {
        let mut sig_params = crate::scratch_vec(blaze_own::cap::Vec::with_capacity(params.len()));
        for &ty in params {
            sig_params.0.push(Param::of(ty));
        }
        let mut sig_rets = crate::scratch_vec(blaze_own::cap::Vec::with_capacity(rets.len()));
        for &ty in rets {
            sig_rets.0.push(Param::of(ty));
        }
        b.sig(Conv::C, Variadic::No, sig_params.as_slice(), sig_rets.as_slice())
    };
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let out = with alloc = test_alloc {
        let mut values = crate::scratch_vec(blaze_own::cap::Vec::with_capacity(params.len()));
        for &ty in params {
            values.0.push(b.param(ty));
        }
        body(&mut b, values.as_slice())
    };
    b.ret(&out);
    must_ok_msg(b.finish_checked(), "a hand-built function builds")
}

fn attrs(ty: Ty) -> MemAttrs {
    let bits = ty.bits(64);
    let bytes = bits / 8 + u32::from(bits % 8 != 0);
    MemAttrs::aligned(must_ok(u8::try_from(bytes.trailing_zeros())))
}

/// What `rmw` stores, of `old` and `v` at `width` bits (both zero-extended).
fn apply(rmw: AtomicRmw, width: u32, old: u64, v: u64) -> u64 {
    let signed = |x: u64| (x << (64 - width)).cast_signed() >> (64 - width);
    let out = match rmw {
        AtomicRmw::Xchg => v,
        AtomicRmw::Add => old.wrapping_add(v),
        AtomicRmw::Sub => old.wrapping_sub(v),
        AtomicRmw::And => old & v,
        AtomicRmw::Nand => !(old & v),
        AtomicRmw::Or => old | v,
        AtomicRmw::Xor => old ^ v,
        AtomicRmw::Max => signed(old).max(signed(v)).cast_unsigned(),
        AtomicRmw::Min => signed(old).min(signed(v)).cast_unsigned(),
        AtomicRmw::Umax => old.max(v),
        AtomicRmw::Umin => old.min(v),
    };
    out & mask(width)
}

/// Every kind, size and ordering, LSE and not: the old value is returned, the new one stored,
/// and the bytes past the access are untouched.
#[test]
fn every_rmw_kind_stores_what_rust_computes() {
    for lse in [true, false] {
        for ty in WIDTHS {
            let width = ty.bits(64);
            let values = crate::tests::edges(width);
            for rmw in AtomicRmw::ALL {
                for ordering in Ordering::ALL {
                    let func = function(&[Ty::PTR, ty], &[Ty::I64], |b, v| {
                        let old = b.atomic_rmw(rmw, Flags::NONE.with_ordering(ordering), v[0], v[1], attrs(ty));
                        vec![if width < 64 { b.convert(Op::Zext, Flags::NONE, Ty::I64, old) } else { old }]
                    });
                    let code = must_ok_msg(emitted_for(func.view(), &[], isa(lse)), "emits");
                    if lse && !host_lse() {
                        continue;
                    }
                    let exec = run::place(&code, |_| unreachable!());
                    for &old in &values {
                        for &v in &values {
                            let (old, v) = (must_ok(u64::try_from(old)), must_ok(u64::try_from(v)));
                            let sentinel = 0xa5a5_a5a5_a5a5_a5a5 & !mask(width);
                            let mut cell = Box::new(old | sentinel);
                            let at = crate::tests::addr_u64(&raw mut *cell);
                            let got = run::call(&exec, [at, v, 0, 0]);
                            let what = format!("{rmw:?} {ordering:?} i{width} lse {lse}: old {old:#x}, operand {v:#x}");
                            assert_eq!(got, old, "{what}: the returned old value");
                            assert_eq!(*cell & mask(width), apply(rmw, width, old, v), "{what}: the stored value");
                            assert_eq!(*cell & !mask(width), sentinel & !mask(width.max(8)), "{what}: padding and adjacent bytes");
                        }
                    }
                }
            }
        }
    }
}

/// `cmpxchg` returns `(old, old == expected)` and stores only on success.
#[test]
fn cmpxchg_succeeds_and_fails() {
    let pairs = [
        (Ordering::SeqCst, Ordering::SeqCst),
        (Ordering::Relaxed, Ordering::Relaxed),
        (Ordering::Acquire, Ordering::Acquire),
        (Ordering::Release, Ordering::Relaxed),
        (Ordering::AcqRel, Ordering::Acquire),
        (Ordering::Relaxed, Ordering::SeqCst),
    ];
    for lse in [true, false] {
        for ty in WIDTHS {
            let width = ty.bits(64);
            for (success, failure) in pairs {
                for weak in [false, true] {
                    let flags = Flags::NONE.with_ordering(success).with_failure(failure);
                    let flags = match weak {
                        true => flags.union(Flags::WEAK),
                        false => flags,
                    };
                    let func = function(&[Ty::PTR, ty, ty], &[Ty::I64, Ty::I64], |b, v| {
                        let pair = b.cmpxchg(flags, v[0], v[1], v[2], attrs(ty));
                        let old = b.project(pair, 0);
                        let ok = b.project(pair, 1);
                        let old = if width < 64 { b.convert(Op::Zext, Flags::NONE, Ty::I64, old) } else { old };
                        vec![old, b.convert(Op::Zext, Flags::NONE, Ty::I64, ok)]
                    });
                    let code = must_ok_msg(emitted_for(func.view(), &[], isa(lse)), "emits");
                    if lse && !host_lse() {
                        continue;
                    }
                    let exec = run::place(&code, |_| unreachable!());
                    let top = mask(width);
                    for (old, expected, new) in [(5u64, 5u64, 9u64), (5, 6, 9), (top, top, 0), (top, top - 1, 1), (0, 0, top)] {
                        let (old, expected, new) = (old & top, expected & top, new & top);
                        let sentinel = 0x5a5a_5a5a_5a5a_5a5a & !top;
                        let mut cell = Box::new(old | sentinel);
                        let (got, ok) = call_cmpxchg(&exec, &mut cell, expected, new);
                        let what = format!("{success:?}/{failure:?} weak {weak} i{width} lse {lse}: {old:#x} {expected:#x} {new:#x}");
                        assert_eq!(got, old, "{what}: the old value");
                        assert_eq!(ok, u64::from(old == expected), "{what}: the flag");
                        let want = match old == expected {
                            true => new | (sentinel & !mask(width.max(8))),
                            false => old | sentinel,
                        };
                        assert_eq!(*cell, want, "{what}: the cell");
                    }
                }
            }
        }
    }
}

/// A `cmpxchg` whose cell is past `sp + 32 KiB` (the 2048th value on) returns its old value:
/// before pass.rs `FAR` the far address was made in `x12`, the register the old value is held
/// in, and `st` wrote the cell's address as the old value. Padded by unused constants on each
/// side of the boundary; the control (rule 23): with `FAR` back at `X12` the cases from 2048
/// on fail on "the old value" and those below pass.
#[test]
fn far_cells_keep_cmpxchg_old_values() {
    let flags = Flags::NONE.with_ordering(Ordering::SeqCst).with_failure(Ordering::SeqCst);
    for lse in [true, false] {
        for pad in [2040u32, 2047, 2048, 4200] {
            let func = function(&[Ty::PTR, Ty::I64, Ty::I64], &[Ty::I64, Ty::I1], |b, v| {
                for n in 0..pad {
                    let _ = b.iconst(Ty::I64, u128::from(n));
                }
                let pair = b.cmpxchg(flags, v[0], v[1], v[2], attrs(Ty::I64));
                vec![b.project(pair, 0), b.project(pair, 1)]
            });
            let code = must_ok_msg(emitted_for(func.view(), &[], isa(lse)), "emits");
            if lse && !host_lse() {
                continue;
            }
            let exec = run::place(&code, |_| unreachable!());
            for (old, expected, new) in [(5u64, 5u64, 9u64), (5, 6, 9)] {
                let mut cell = Box::new(old);
                let (got, ok) = call_cmpxchg(&exec, &mut cell, expected, new);
                let what = format!("lse {lse}, after {pad} values: {old:#x} {expected:#x} {new:#x}");
                assert_eq!(got, old, "{what}: the old value");
                assert_eq!(ok & 1 == 1, old == expected, "{what}: the flag");
                assert_eq!(*cell, if old == expected { new } else { old }, "{what}: the cell");
            }
        }
    }
}

/// The input widths range from i1 to i64. The far-frame fixture returns an i1
/// flag, so only bit zero of x1 is significant there.
fn call_cmpxchg(
    exec: &blaze_launch_rt::exec::Executable,
    cell: &mut u64,
    expected: u64,
    new: u64,
) -> (u64, u64) {
    let old: u64;
    let flag: u64;
    // SAFETY: both live fixtures take a naturally aligned, exclusive cell in x0
    // and width-masked values in x1 and x2. They return old and success in x0
    // and x1, restore SP and callee-saved registers, and never unwind. Permit
    // memory and stack accesses and declare all AAPCS64 call clobbers.
    unsafe {
        core::arch::asm!(
            "blr x16",
            in("x16") exec.code_address(),
            inlateout("x0") cell as *mut u64 => old,
            inlateout("x1") expected => flag,
            in("x2") new,
            clobber_abi("C"),
        );
    }
    (old, flag)
}

/// `atomic_load` and `atomic_store` at every size and ordering they may take, and every fence.
#[test]
fn ordered_loads_stores_and_fences_run() {
    let lse = host_lse();
    for ty in WIDTHS {
        let width = ty.bits(64);
        for ordering in [Ordering::Relaxed, Ordering::Acquire, Ordering::SeqCst] {
            let load = function(&[Ty::PTR], &[Ty::I64], |b, v| {
                let value = b.atomic_load(ty, Flags::NONE.with_ordering(ordering), v[0], attrs(ty));
                vec![if width < 64 { b.convert(Op::Zext, Flags::NONE, Ty::I64, value) } else { value }]
            });
            let exec = run::place(&must_ok_msg(emitted_for(load.view(), &[], isa(lse)), "emits"), |_| unreachable!());
            let cell = Box::new(0x0102_0304_0506_0708u64);
            let got = run::call(&exec, [crate::tests::addr_u64(&raw const *cell), 0, 0, 0]);
            assert_eq!(got, *cell & mask(width), "a {ordering:?} load of i{width}");
        }
        for ordering in [Ordering::Relaxed, Ordering::Release, Ordering::SeqCst] {
            let store = function(&[Ty::PTR, ty], &[Ty::I64], |b, v| {
                b.atomic_store(Flags::NONE.with_ordering(ordering), v[1], v[0], attrs(ty));
                vec![b.iconst(Ty::I64, 0)]
            });
            let exec = run::place(&must_ok_msg(emitted_for(store.view(), &[], isa(lse)), "emits"), |_| unreachable!());
            let mut cell = Box::new(u64::MAX);
            run::call(&exec, [crate::tests::addr_u64(&raw mut *cell), 0x1122_3344_5566_7788, 0, 0]);
            assert_eq!(*cell, (0x1122_3344_5566_7788 & mask(width)) | !mask(width.max(8)), "a {ordering:?} store of i{width}");
        }
    }
    for single in [false, true] {
        for ordering in [Ordering::SeqCst, Ordering::Acquire, Ordering::Release, Ordering::AcqRel] {
            let flags = Flags::NONE.with_ordering(ordering);
            let flags = match single {
                true => flags.union(Flags::SINGLE_THREAD),
                false => flags,
            };
            let fence = function(&[Ty::I64], &[Ty::I64], |b, v| {
                b.fence(flags);
                vec![v[0]]
            });
            let exec = run::place(&must_ok_msg(emitted_for(fence.view(), &[], isa(lse)), "emits"), |_| unreachable!());
            assert_eq!(run::call(&exec, [7, 0, 0, 0]), 7, "a {ordering:?} fence (single thread {single})");
        }
    }
}

/// `f(ptr, n)`: `n` relaxed `fetch_add(1)`s of `ty` at `ptr`, in a loop.
fn adder(ty: Ty, ordering: Ordering) -> Func<Global> {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let (entry, head, body, exit) = (
        b.create_block(BlockKind::Normal),
        b.create_block(BlockKind::Normal),
        b.create_block(BlockKind::Normal),
        b.create_block(BlockKind::Normal),
    );
    b.begin(entry);
    let (ptr, n) = (b.param(Ty::PTR), b.param(Ty::I64));
    let zero = b.iconst(Ty::I64, 0);
    b.jump((head, &[zero]));
    b.begin(head);
    let i = b.param(Ty::I64);
    let done = b.icmp(IntCond::Eq, i, n);
    b.br(Flags::NONE, done, (exit, &[]), (body, &[]));
    b.begin(body);
    let one = b.iconst(ty, 1);
    b.atomic_rmw(AtomicRmw::Add, Flags::NONE.with_ordering(ordering), ptr, one, attrs(ty));
    let one = b.iconst(Ty::I64, 1);
    let next = b.binary(Op::Add, Flags::NONE, i, one);
    b.jump((head, &[next]));
    b.begin(exit);
    let zero = b.iconst(Ty::I64, 0);
    b.ret(&[zero]);
    must_ok_msg(b.finish_checked(), "builds")
}

/// Two threads each add 1 N times to one counter: it ends at exactly 2N, with LSE and with the
/// exclusive loop.
#[test]
fn two_threads_racing_fetch_adds_reach_two_n() {
    const N: u64 = 20_000;
    for lse in [true, false] {
        for (ty, ordering) in [(Ty::I64, Ordering::Relaxed), (Ty::I64, Ordering::SeqCst), (Ty::I16, Ordering::AcqRel)] {
            let func = adder(ty, ordering);
            let code = must_ok_msg(emitted_for(func.view(), &[], isa(lse)), "emits");
            if lse && !host_lse() {
                continue;
            }
            let exec = run::place(&code, |_| unreachable!());
            let counter = std::sync::atomic::AtomicU64::new(0);
            // SAFETY: the live C adder takes a counter pointer and count, returning zero.
            // Both workers use the same atomic width. The full-width read follows both joins.
            let f = unsafe { exec.as_fn::<unsafe extern "C" fn(*mut u64, u64) -> u64>() };
            let gate = std::sync::Barrier::new(2);
            std::thread::scope(|s| {
                for _ in 0..2 {
                    s.spawn(|| {
                        gate.wait();
                        // SAFETY: the aligned counter is live and only accessed atomically.
                        unsafe { f(counter.as_ptr(), N) };
                    });
                }
            });
            assert_eq!(counter.into_inner(), 2 * N, "i{} {ordering:?} lse {lse}", ty.bits(64));
        }
    }
}
