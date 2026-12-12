//! Calls past one integer each way, run on this Mac against Rust's own `extern "C"` functions
//! (rustc's AAPCS64 is the witness): `sret` in x8 both ways, `byval` copies both ways (a large
//! one copied by `memcpy`), `call_indirect`, and two-register returns both ways.

#![cfg(target_arch = "aarch64")]

use std::alloc::Global;
use blaze_own::cap::Vec;

use blaze_lir::{
    Builder, Flags, Full, Op, Ty, Value,
    builder::{Facts, MemAttrs, Param, Variadic},
    func::{BlockKind, Conv, Func, ParamKind, RefKind, SigId, SlotKind},
};

use crate::test_support::{must_ok, must_ok_msg};
use crate::{
    EmitError, Fixup, Isa, Os, RelocTo, Routine, Via,
    tests::{emitted, emitted_for, run},
};

/// 32 bytes: AAPCS64 returns it through x8 and passes it as a pointer to a copy.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Four([u64; 4]);

/// 256 bytes: past the inline copy bound, so a `byval` copy calls `memcpy`.
#[repr(C)]
#[derive(Clone, Copy)]
struct Wide([u64; 32]);

#[repr(C)]
#[derive(PartialEq, Eq, Debug)]
struct Two(u64, u64);

extern "C" fn make_four(a: u64) -> Four {
    Four([a, a + 1, a + 2, a + 3])
}

/// Writes its copy, so a caller that passed its own memory would see the write.
extern "C" fn sum_four(mut four: Four) -> u64 {
    let sum = four.0.iter().sum();
    four.0[0] = 0xdead;
    std::hint::black_box(&mut four);
    sum
}

extern "C" fn sum_wide(mut wide: Wide) -> u64 {
    let sum = wide.0.iter().zip(1u64..).map(|(&it, weight)| it * weight).sum();
    wide.0[31] = 0xdead;
    std::hint::black_box(&mut wide);
    sum
}

extern "C" fn sub(a: u64, b: u64) -> u64 {
    a.wrapping_sub(b)
}

extern "C" fn split(a: u64) -> Two {
    Two(a >> 32, a & 0xffff_ffff)
}

const fn by_value(size: u32, align: u8) -> Param {
    Param {
        kind: ParamKind::Byval,
        facts: Facts { deref: 0, size, range: None, align, bits: 0 },
        ..Param::of(Ty::PTR)
    }
}

const SRET: Param = Param { kind: ParamKind::Sret, ..Param::of(Ty::PTR) };

fn begin<const N: usize>(params: &[Param; N], rets: &[Param]) -> (Builder<Global, Full>, [Value; N]) {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, params, rets);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let values = params.map(|it| b.param(it.ty));
    (b, values)
}

fn sig(b: &mut Builder<Global, Full>, params: &[Param], rets: &[Param]) -> SigId {
    b.sig(Conv::C, Variadic::No, params, rets)
}

fn placed(func: &Func<Global>, callee: u64) -> blaze_launch_rt::exec::Executable {
    let code = emitted(func.view(), &[Via::Address]).unwrap_or_else(|why| panic!("{why}"));
    run::place_all(
        &code,
        |_: Fixup| callee,
        |to| match to {
            RelocTo::Routine(Routine::Memcpy) => memcpy_at(),
            other @ (RelocTo::Static(_)
                | RelocTo::Vtable(_)
                | RelocTo::Code(_)
                | RelocTo::Func(_)
                | RelocTo::SlotStub(_)
                | RelocTo::Routine(_)
                | RelocTo::TlsDesc
                | RelocTo::TlsGetter
                | RelocTo::TlsIndex(_)) => panic!("{other:?}"),
        },
    )
}

fn memcpy_at() -> u64 {
    // SAFETY: C memcpy takes two pointers and a size_t. The byval fixture
    // copies the argument into a separate, equally sized stack slot.
    unsafe extern "C" {
        fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8;
    }
    crate::tests::addr_u64(memcpy as *const ())
}

/// The emitted caller makes room, passes it in x8, and reads the callee's answer from it.
#[test]
fn an_sret_call_passes_x8() {
    let (mut b, v) = begin(&[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    let callee_sig = sig(&mut b, &[SRET, Param::of(Ty::I64)], &[]);
    let callee = b.reference(RefKind::Func, 0);
    let slot = b.slot(32, 3, SlotKind::Temp);
    let room = b.slot_addr(slot);
    b.call(Flags::NONE, callee, callee_sig, &[room, v[0]]);
    let third = b.load(Ty::I64, Flags::NONE, room, 16, MemAttrs::aligned(3));
    let fourth = b.load(Ty::I64, Flags::NONE, room, 24, MemAttrs::aligned(3));
    let both = b.binary(Op::Add, Flags::NONE, third, fourth);
    b.ret(&[both]);
    let func = must_ok_msg(b.finish_checked(), "builds");
    let exec = placed(&func, crate::tests::addr_u64(make_four as *const ()));
    assert_eq!(run::call(&exec, [100, 0, 0, 0]), 102 + 103);
}

/// The emitted callee finds the return's room in x8.
#[test]
fn an_sret_parameter_arrives_in_x8() {
    let (mut b, v) = begin(&[SRET, Param::of(Ty::I64)], &[]);
    for k in 0..4 {
        let add = b.iconst(Ty::I64, 10 * must_ok(u128::try_from(k)));
        let field = b.binary(Op::Add, Flags::NONE, v[1], add);
        b.store(Flags::NONE, field, v[0], 8 * k, MemAttrs::aligned(3));
    }
    b.ret(&[]);
    let func = must_ok_msg(b.finish_checked(), "builds");
    let exec = run::place(&must_ok_msg(emitted(func.view(), &[]), "emits"), |_| unreachable!());
    // SAFETY: an emitted C function of an `sret` pointer and an integer, as Rust calls
    // `extern "C" fn(u64) -> Four` (32 bytes: returned through x8).
    let f = unsafe { exec.as_fn::<extern "C" fn(u64) -> Four>() };
    assert_eq!(f(5), Four([5, 15, 25, 35]));
}

/// The emitted caller copies its value (inline for 32 bytes, by `memcpy` for 256) and passes
/// the copy: the callee's write to its copy leaves the caller's memory as it was.
#[test]
fn a_byval_call_passes_a_copy() {
    for (size, callee) in [
        (32u32, crate::tests::addr_u64(sum_four as *const ())),
        (256, crate::tests::addr_u64(sum_wide as *const ())),
    ] {
        let (mut b, v) = begin(&[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        let callee_sig = sig(&mut b, &[by_value(size, 3)], &[Param::of(Ty::I64)]);
        let callee_ref = b.reference(RefKind::Func, 0);
        let sum = b.call(Flags::NONE, callee_ref, callee_sig, &[v[0]]);
        b.ret(&[sum]);
        let func = must_ok_msg(b.finish_checked(), "builds");
        let code = must_ok_msg(emitted(func.view(), &[Via::Address]), "emits");
        let called = code.relocs.iter().any(|r| r.to == RelocTo::Routine(Routine::Memcpy));
        assert_eq!(called, u64::from(size) > crate::BULK_INLINE_MOST, "{size} bytes: copied by memcpy");
        let exec = placed(&func, callee);
        let alloc = blaze_own::testing::heap().alloc();
        let mut value = crate::guard_scratch(Vec::new(), alloc);
        let mut before = crate::guard_scratch(Vec::new(), alloc);
        with alloc = alloc {
            for i in 1..=u64::from(size) / 8 {
                value.0.push(i);
                before.0.push(i);
            }
        }
        let got = run::call(&exec, [crate::tests::addr_u64(value.as_mut_slice().as_mut_ptr()), 0, 0, 0]);
        let want: u64 = match size {
            32 => value.as_slice().iter().sum(),
            _ => value.as_slice().iter().zip(1u64..).map(|(&it, weight)| it * weight).sum(),
        };
        assert_eq!(got, want, "{size} bytes");
        assert_eq!(value.as_slice(), before.as_slice(), "{size} bytes: the callee wrote only its copy");
    }
}

/// The emitted callee receives the copy's address in its argument register.
#[test]
fn a_byval_parameter_arrives_as_a_pointer() {
    let (mut b, v) = begin(&[Param::of(Ty::I64), by_value(32, 3)], &[Param::of(Ty::I64)]);
    let mut acc = v[0];
    for k in 0..4 {
        let field = b.load(Ty::I64, Flags::NONE, v[1], 8 * k, MemAttrs::aligned(3));
        acc = b.binary(Op::Add, Flags::NONE, acc, field);
    }
    b.ret(&[acc]);
    let func = must_ok_msg(b.finish_checked(), "builds");
    let exec = run::place(&must_ok_msg(emitted(func.view(), &[]), "emits"), |_| unreachable!());
    // SAFETY: an emitted C function of an integer and a 32-byte `byval` struct, as Rust passes
    // `Four` (a pointer to a copy in x1).
    let f = unsafe { exec.as_fn::<extern "C" fn(u64, Four) -> u64>() };
    assert_eq!(f(1000, Four([1, 2, 3, 4])), 1010);
}

/// `call_indirect` calls the pointer it is given.
#[test]
fn call_indirect_calls_its_pointer() {
    let (mut b, v) = begin(&[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    let callee_sig = sig(&mut b, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    let out = b.call_indirect(Flags::NONE, v[0], callee_sig, &[v[1], v[2]]);
    b.ret(&[out]);
    let func = must_ok_msg(b.finish_checked(), "builds");
    let code = must_ok_msg(emitted(func.view(), &[]), "emits");
    assert!(code.fixups.is_empty() && code.relocs.is_empty(), "no literal word: the callee is a value");
    let exec = run::place(&code, |_| unreachable!());
    assert_eq!(run::call(&exec, [crate::tests::addr_u64(sub as *const ()), 50, 8, 0]), 42);
    assert_eq!(run::call(&exec, [crate::tests::addr_u64(sub as *const ()), 0, 1, 0]), u64::MAX);
}

/// A call's two results are a pair; an emitted function returns two values in x0 and x1, each
/// narrowed to its type.
#[test]
fn two_returns_go_in_x0_and_x1_both_ways() {
    let (mut b, v) = begin(&[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    let callee_sig = sig(&mut b, &[Param::of(Ty::I64)], &[Param::of(Ty::I64), Param::of(Ty::I64)]);
    let callee = b.reference(RefKind::Func, 0);
    let pair = b.call(Flags::NONE, callee, callee_sig, &[v[0]]);
    let (hi, lo) = (b.project(pair, 0), b.project(pair, 1));
    let k = b.iconst(Ty::I64, 1000);
    let hi = b.binary(Op::Mul, Flags::NONE, hi, k);
    let out = b.binary(Op::Add, Flags::NONE, hi, lo);
    b.ret(&[out]);
    let func = must_ok_msg(b.finish_checked(), "builds");
    let exec = placed(&func, crate::tests::addr_u64(split as *const ()));
    assert_eq!(run::call(&exec, [(7 << 32) | 9, 0, 0, 0]), 7009);

    let (mut b, v) = begin(&[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I32), Param::of(Ty::I8)]);
    let sum = b.binary(Op::Add, Flags::NONE, v[0], v[1]);
    let (wide, narrow) = (b.convert(Op::Trunc, Flags::NONE, Ty::I32, sum), b.convert(Op::Trunc, Flags::NONE, Ty::I8, v[1]));
    b.ret(&[wide, narrow]);
    let func = must_ok_msg(b.finish_checked(), "builds");
    let exec = run::place(&must_ok_msg(emitted(func.view(), &[]), "emits"), |_| unreachable!());
    // SAFETY: an emitted C function of two integers returning two, in x0 and x1 as AAPCS64
    // returns this 16-byte struct.
    let f = unsafe { exec.as_fn::<extern "C" fn(u64, u64) -> Two>() };
    assert_eq!(f(0xffff_ffff, 0x1_0000_0102), Two(0x101, 0x02), "each narrowed to its type");
}

/// More than eight named integer arguments are built (pass/stack.rs; runs in stack_tests.rs:
/// judge-changed 2026-11-17 by lane TE, it said "refused" while the stack was not built); a
/// C-variadic DEFINITION stays refused by name; a
/// C-variadic CALL is built (pass/variadic.rs; its words and a run against `snprintf` are in
/// variadic_tests.rs). Judge-changed from "variadic calls are refused": that encoded the
/// tier's old gap, not the convention: AAPCS64 places a variadic call's arguments by stage C
/// as named ones, and Apple's arm64 ABI ("Writing ARM64 code for Apple platforms", "Update code
/// that passes arguments to variadic functions") places the variable ones on the stack, so the
/// call is defined on both. A definition (`unsafe extern "C" fn f(x: u64, mut args: ...)`, the
/// unstable `c_variadic`) needs its `va_list` built per platform, which no rung does yet.
#[test]
fn stack_arguments_and_variadic_definitions_are_refused() {
    let nine = [Param::of(Ty::I64); 9];
    let (mut b, v) = begin(&[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    let callee_sig = sig(&mut b, &nine, &[Param::of(Ty::I64)]);
    let callee = b.reference(RefKind::Func, 0);
    let out = b.call(Flags::NONE, callee, callee_sig, &[v[0]; 9]);
    b.ret(&[out]);
    let func = must_ok_msg(b.finish_checked(), "builds");
    let built = emitted(func.view(), &[Via::Address]);
    assert!(built.is_ok(), "nine integer arguments are built: {:?}", built.err());

    // A variadic callee given only its declared argument: the call is a plain one on both
    // platforms (only the `...` values move), and it is built.
    let (mut b, v) = begin(&[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    let callee_sig = b.sig(Conv::C, Variadic::Yes, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    let callee = b.reference(RefKind::Func, 0);
    let out = b.call(Flags::NONE, callee, callee_sig, &[v[0]]);
    b.ret(&[out]);
    let func = must_ok_msg(b.finish_checked(), "builds");
    let built = emitted(func.view(), &[Via::Address]);
    assert!(built.is_ok(), "a variadic call is built: {:?}", built.err());
    // The Windows variadic ABI also changes how named arguments are passed.
    let windows = Isa { os: Os::Windows, ..crate::tests::ISA };
    assert!(matches!(
        emitted_for(func.view(), &[Via::Address], windows),
        Err(EmitError::Unsupported { op: Op::Call, why: crate::pass::variadic::WINDOWS_VARIADIC, .. })
    ));

    // A function whose own signature is variadic: built on Apple arm64 (variadic args sit on
    // the caller's stack at `fp + 16 + nsaa`), refused on Linux (AAPCS64 register save area).
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let own = b.sig(Conv::C, Variadic::Yes, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(own);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let va_sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
    let va_intr = b.intrinsic("blaze.va_start", va_sig);
    let va_ptr = b.target_intrinsic(va_intr, &[]);
    let first = b.load(Ty::I32, Flags::NONE, va_ptr, 0, MemAttrs::aligned(2));
    let first64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, first);
    let second = b.load(Ty::I64, Flags::NONE, va_ptr, 8, MemAttrs::aligned(3));
    let sum1 = b.binary(Op::Add, Flags::NONE, x, first64);
    let sum2 = b.binary(Op::Add, Flags::NONE, sum1, second);
    b.ret(&[sum2]);
    let func = must_ok_msg(b.finish_checked(), "builds");
    let linux_isa = Isa { os: Os::Linux, ..crate::tests::ISA };
    assert!(matches!(
        emitted_for(func.view(), &[], windows),
        Err(EmitError::Signature { why: crate::pass::variadic::WINDOWS_VARIADIC })
    ));
    let refused = emitted_for(func.view(), &[Via::Address], linux_isa).err();
    assert!(
        matches!(refused, Some(EmitError::Unsupported { why: "`blaze.va_start` outside an Apple arm64 C-variadic function", .. })),
        "Apple-only `blaze.va_start` is refused on Linux: {refused:?}"
    );
    let mac_code = must_ok_msg(emitted_for(func.view(), &[], Isa { os: Os::MacOs, ..crate::tests::ISA }), "Mac variadic definition emits");
    #[cfg(target_os = "macos")]
    {
        let exec = run::place(&mac_code, |_| unreachable!());
        // SAFETY: an emitted Apple arm64 C-variadic fn `(u64, ...) -> u64` reading `(u32, u64)` from `...`.
        let f = unsafe { exec.as_fn::<unsafe extern "C" fn(u64, ...) -> u64>() };
        // SAFETY: the trailing arguments have the exact promoted types read by va_arg.
        assert_eq!(unsafe { f(100, 23u32, 4000u64) }, 4123);
    }
    let _ = mac_code;

    // Linux AAPCS64 C-variadic definition via `blaze.va_start_aapcs64(dst)` (32-byte VaListInner):
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let own = b.sig(Conv::C, Variadic::Yes, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(own);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let ap_slot = b.slot(32, 3, blaze_lir::func::SlotKind::Temp);
    let ap = b.slot_addr(ap_slot);
    let va_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
    let va_intr = b.intrinsic("blaze.va_start_aapcs64", va_sig);
    let _ = b.target_intrinsic(va_intr, &[ap]);
    let gr_top = b.load(Ty::PTR, Flags::NONE, ap, 8, MemAttrs::aligned(3));
    let gr_offs = b.load(Ty::I32, Flags::NONE, ap, 24, MemAttrs::aligned(2));
    let offs64 = b.convert(Op::Sext, Flags::NONE, Ty::I64, gr_offs);
    let first_ptr = b.ptr_add(Flags::NONE, gr_top, offs64);
    let first = b.load(Ty::I32, Flags::NONE, first_ptr, 0, MemAttrs::aligned(2));
    let first64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, first);
    let eight = b.iconst(Ty::I64, 8);
    let second_ptr = b.ptr_add(Flags::NONE, first_ptr, eight);
    let second = b.load(Ty::I64, Flags::NONE, second_ptr, 0, MemAttrs::aligned(3));
    let sum1 = b.binary(Op::Add, Flags::NONE, x, first64);
    let sum2 = b.binary(Op::Add, Flags::NONE, sum1, second);
    b.ret(&[sum2]);
    let linux_func = must_ok_msg(b.finish_checked(), "Linux AAPCS64 variadic fn verifies");
    let linux_code = must_ok_msg(emitted_for(linux_func.view(), &[], linux_isa), "Linux AAPCS64 variadic definition emits");
    #[cfg(target_os = "linux")]
    {
        let exec = run::place(&linux_code, |_| unreachable!());
        // SAFETY: an emitted Linux AAPCS64 C-variadic fn `(u64, ...) -> u64` reading `(u32, u64)` from x1/x2.
        let f = unsafe { exec.as_fn::<unsafe extern "C" fn(u64, ...) -> u64>() };
        // SAFETY: the trailing arguments have the exact promoted types read by va_arg.
        assert_eq!(unsafe { f(100, 23u32, 4000u64) }, 4123);
    }
    let _ = linux_code;
}

/// Raw AArch64 `extern "C"` oracle stub (`fn(src: *const f64) -> CGRect` in `d0..d3`):
/// loads 4 `f64`s from `[x0 + 0..32]` directly into hardware registers `d0, d1, d2, d3` and `ret`s.
fn stub_return_4_f64() -> blaze_launch_rt::exec::Executable {
    let words: [u32; 5] = [
        0xfd40_0000, // ldr d0, [x0, #0]
        0xfd40_0401, // ldr d1, [x0, #8]
        0xfd40_0802, // ldr d2, [x0, #16]
        0xfd40_0c03, // ldr d3, [x0, #24]
        crate::enc::ret(),
    ];
    let mut bytes = [0u8; 20];
    for (i, w) in words.iter().enumerate() {
        bytes[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
    }
    must_ok_msg(blaze_launch_rt::exec::Executable::new(&bytes, 0), "stub_return_4_f64 maps")
}

/// Raw AArch64 `extern "C"` oracle stub (`fn(out: *mut f64, d0..d3)`):
/// stores hardware registers `d0, d1, d2, d3` to `[x0 + 0..32]` and `ret`s.
fn stub_capture_4_f64() -> blaze_launch_rt::exec::Executable {
    let words: [u32; 5] = [
        0xfd00_0000, // str d0, [x0, #0]
        0xfd00_0401, // str d1, [x0, #8]
        0xfd00_0802, // str d2, [x0, #16]
        0xfd00_0c03, // str d3, [x0, #24]
        crate::enc::ret(),
    ];
    let mut bytes = [0u8; 20];
    for (i, w) in words.iter().enumerate() {
        bytes[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
    }
    must_ok_msg(blaze_launch_rt::exec::Executable::new(&bytes, 0), "stub_capture_4_f64 maps")
}

/// Raw AArch64 `extern "C"` oracle stub (`fn(src: *const f32) -> [f32; 3]` in `s0..s2`):
/// loads 3 `f32`s from `[x0 + 0..12]` directly into hardware registers `s0, s1, s2` and `ret`s.
fn stub_return_3_f32() -> blaze_launch_rt::exec::Executable {
    let words: [u32; 4] = [
        0xbd40_0000, // ldr s0, [x0, #0]
        0xbd40_0401, // ldr s1, [x0, #4]
        0xbd40_0802, // ldr s2, [x0, #8]
        crate::enc::ret(),
    ];
    let mut bytes = [0u8; 16];
    for (i, w) in words.iter().enumerate() {
        bytes[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
    }
    must_ok_msg(blaze_launch_rt::exec::Executable::new(&bytes, 0), "stub_return_3_f32 maps")
}

/// Raw AArch64 `extern "C"` oracle stub (`fn(out: *mut f32, s0..s3)`):
/// stores hardware registers `s0, s1, s2, s3` to `[x0 + 0..16]` and `ret`s.
fn stub_capture_4_f32() -> blaze_launch_rt::exec::Executable {
    let words: [u32; 5] = [
        0xbd00_0000, // str s0, [x0, #0]
        0xbd00_0401, // str s1, [x0, #4]
        0xbd00_0802, // str s2, [x0, #8]
        0xbd00_0c03, // str s3, [x0, #12]
        crate::enc::ret(),
    ];
    let mut bytes = [0u8; 20];
    for (i, w) in words.iter().enumerate() {
        bytes[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
    }
    must_ok_msg(blaze_launch_rt::exec::Executable::new(&bytes, 0), "stub_capture_4_f32 maps")
}

/// Raw AArch64 `extern "C"` oracle stub (`fn(src: *const u128) -> [f128; 4]` in `q0..q3`):
/// loads 4 128-bit quads from `[x0 + 0..64]` directly into hardware registers `q0..q3` and `ret`s.
fn stub_return_4_f128() -> blaze_launch_rt::exec::Executable {
    let words: [u32; 5] = [
        crate::enc::ldr_q(0, 0, 0),
        crate::enc::ldr_q(1, 0, 1),
        crate::enc::ldr_q(2, 0, 2),
        crate::enc::ldr_q(3, 0, 3),
        crate::enc::ret(),
    ];
    let mut bytes = [0u8; 20];
    for (i, w) in words.iter().enumerate() {
        bytes[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
    }
    must_ok_msg(blaze_launch_rt::exec::Executable::new(&bytes, 0), "stub_return_4_f128 maps")
}

/// AAPCS64 HFA returns and arguments (`d0..d3` for 4-`f64` `CGRect`, `s0..s2`/`s0..s3` for
/// 3/4-`f32`, `q0..q3` for 4-`f128`) work in both directions, for both direct calls and
/// `extern "C"` fn pointers (`call_indirect`), verified directly against hardware registers
/// on arm64 (Issue #1259).
#[test]
fn hfa_returns_and_args_go_in_v0_to_v3_both_ways() {
    let ret4_f64_stub = stub_return_4_f64();
    let cap4_f64_stub = stub_capture_4_f64();
    let ret3_f32_stub = stub_return_3_f32();
    let cap4_f32_stub = stub_capture_4_f32();
    let ret4_f128_stub = stub_return_4_f128();

    // 1. Emitted caller invoking an `extern "C"` fn pointer (`call_indirect`) returning a 4-`f64`
    //    HFA (`CGRect` in `d0..d3`), projecting all 4 lanes and storing them to `out: *mut f64`.
    let (mut b, v) = begin(&[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
    let rect_ret = [Param::of(Ty::F64); 4];
    let callee_sig = sig(&mut b, &[Param::of(Ty::PTR)], &rect_ret);
    let rect = b.call_indirect(Flags::NONE, v[0], callee_sig, &[v[1]]);
    for k in 0..4u32 {
        let lane = b.project(rect, k);
        b.store(Flags::NONE, lane, v[2], must_ok(i32::try_from(k * 8)), MemAttrs::aligned(3));
    }
    b.ret(&[]);
    let func = must_ok_msg(b.finish_checked(), "CGRect indirect-call LIR verifies");
    let exec = run::place(&must_ok_msg(emitted(func.view(), &[]), "Reference tier emits 4-f64 HFA call_indirect"), |_| unreachable!());
    let src = [1.25f64, -2.5, 3.75, 4096.125];
    let mut dst = [0.0f64; 4];
    let _ = run::call(&exec, [
        ret4_f64_stub.code_address(),
        crate::tests::addr_u64(src.as_ptr()),
        crate::tests::addr_u64(dst.as_mut_ptr()),
        0,
    ]);
    assert_eq!(dst, src, "Reference tier 4-f64 HFA call_indirect lane mismatch");

    // 2. Emitted caller calling an emitted callee directly (`Op::Call`) that takes 4-`f64` HFA in
    //    `d0..d3`, transforms each lane, returns 4-`f64` HFA in `d0..d3`, then forwards those 4
    //    lanes into `cap4_f64_stub(out, d0..d3)` to verify outgoing HFA argument registers too.
    let (mut cb, cv) = begin(&[Param::of(Ty::F64); 4], &rect_ret);
    let k1 = cb.fconst(Ty::F64, u128::from(10.0f64.to_bits()));
    let k2 = cb.fconst(Ty::F64, u128::from(20.0f64.to_bits()));
    let k3 = cb.fconst(Ty::F64, u128::from(2.0f64.to_bits()));
    let k4 = cb.fconst(Ty::F64, u128::from(3.0f64.to_bits()));
    let r0 = cb.binary(Op::Fadd, Flags::NONE, cv[0], k1);
    let r1 = cb.binary(Op::Fadd, Flags::NONE, cv[1], k2);
    let r2 = cb.binary(Op::Fmul, Flags::NONE, cv[2], k3);
    let r3 = cb.binary(Op::Fmul, Flags::NONE, cv[3], k4);
    cb.ret(&[r0, r1, r2, r3]);
    let callee_func = must_ok_msg(cb.finish_checked(), "4-f64 HFA callee LIR verifies");
    let callee_exec = run::place(&must_ok_msg(emitted(callee_func.view(), &[]), "Reference tier emits 4-f64 HFA callee"), |_| unreachable!());

    let (mut b, v) = begin(&[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
    let l0 = b.load(Ty::F64, Flags::NONE, v[0], 0, MemAttrs::aligned(3));
    let l1 = b.load(Ty::F64, Flags::NONE, v[0], 8, MemAttrs::aligned(3));
    let l2 = b.load(Ty::F64, Flags::NONE, v[0], 16, MemAttrs::aligned(3));
    let l3 = b.load(Ty::F64, Flags::NONE, v[0], 24, MemAttrs::aligned(3));
    let transform_sig = sig(&mut b, &[Param::of(Ty::F64); 4], &rect_ret);
    let transform_ref = b.reference(RefKind::Func, 0);
    let res = b.call(Flags::NONE, transform_ref, transform_sig, &[l0, l1, l2, l3]);
    let p0 = b.project(res, 0);
    let p1 = b.project(res, 1);
    let p2 = b.project(res, 2);
    let p3 = b.project(res, 3);
    let cap_sig = sig(&mut b, &[Param::of(Ty::PTR), Param::of(Ty::F64), Param::of(Ty::F64), Param::of(Ty::F64), Param::of(Ty::F64)], &[]);
    b.call_indirect(Flags::NONE, v[2], cap_sig, &[v[1], p0, p1, p2, p3]);
    b.ret(&[]);
    let caller_func = must_ok_msg(b.finish_checked(), "4-f64 HFA caller LIR verifies");
    let caller_exec = placed(&caller_func, callee_exec.code_address());
    let input = [1.0f64, 2.0, 3.0, 4.0];
    let mut captured = [0.0f64; 4];
    let _ = run::call(&caller_exec, [
        crate::tests::addr_u64(input.as_ptr()),
        crate::tests::addr_u64(captured.as_mut_ptr()),
        cap4_f64_stub.code_address(),
        0,
    ]);
    assert_eq!(captured, [11.0, 22.0, 6.0, 12.0], "4-f64 HFA direct call + outgoing HFA args mismatch");

    // 3. 3-`f32` HFA (`s0..s2`) via `call_indirect` + 4-`f32` HFA (`s0..s3`) capture.
    let (mut b, v) = begin(&[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
    let v3_sig = sig(&mut b, &[Param::of(Ty::PTR)], &[Param::of(Ty::F32); 3]);
    let v3 = b.call_indirect(Flags::NONE, v[0], v3_sig, &[v[1]]);
    let a = b.project(v3, 0);
    let c = b.project(v3, 1);
    let d = b.project(v3, 2);
    let sum = b.binary(Op::Fadd, Flags::NONE, a, d);
    let cap_sig = sig(&mut b, &[Param::of(Ty::PTR), Param::of(Ty::F32), Param::of(Ty::F32), Param::of(Ty::F32), Param::of(Ty::F32)], &[]);
    b.call_indirect(Flags::NONE, v[3], cap_sig, &[v[2], a, c, d, sum]);
    b.ret(&[]);
    let f32_func = must_ok_msg(b.finish_checked(), "f32 HFA LIR verifies");
    let f32_exec = run::place(&must_ok_msg(emitted(f32_func.view(), &[]), "Reference tier emits f32 HFA"), |_| unreachable!());
    let src32 = [1.5f32, -2.25, 7.75];
    let mut dst32 = [0.0f32; 4];
    let _ = run::call(&f32_exec, [
        ret3_f32_stub.code_address(),
        crate::tests::addr_u64(src32.as_ptr()),
        crate::tests::addr_u64(dst32.as_mut_ptr()),
        cap4_f32_stub.code_address(),
    ]);
    assert_eq!(dst32, [1.5, -2.25, 7.75, 9.25], "3/4-f32 HFA s0..s3 mismatch");

    // 4. 4-`f128` HFA (`q0..q3`) via `call_indirect` (64-byte W64 cell class!).
    let (mut b, v) = begin(&[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
    let q4_sig = sig(&mut b, &[Param::of(Ty::PTR)], &[Param::of(Ty::F128); 4]);
    let q4 = b.call_indirect(Flags::NONE, v[0], q4_sig, &[v[1]]);
    for k in 0..4u32 {
        let lane = b.project(q4, k);
        b.store(Flags::NONE, lane, v[2], must_ok(i32::try_from(k * 16)), MemAttrs::aligned(4));
    }
    b.ret(&[]);
    let f128_func = must_ok_msg(b.finish_checked(), "f128 HFA LIR verifies");
    let f128_exec = run::place(&must_ok_msg(emitted(f128_func.view(), &[]), "Reference tier emits 4-f128 HFA"), |_| unreachable!());
    let src128: [u128; 4] = [
        0x3fff_0000_0000_0000_0000_0000_0000_0001,
        0x4000_0000_0000_0000_0000_0000_0000_0002,
        0x4001_0000_0000_0000_0000_0000_0000_0003,
        0x4002_0000_0000_0000_0000_0000_0000_0004,
    ];
    let mut dst128 = [0u128; 4];
    let _ = run::call(&f128_exec, [
        ret4_f128_stub.code_address(),
        crate::tests::addr_u64(src128.as_ptr()),
        crate::tests::addr_u64(dst128.as_mut_ptr()),
        0,
    ]);
    assert_eq!(dst128, src128, "4-f128 HFA q0..q3 mismatch");
}
