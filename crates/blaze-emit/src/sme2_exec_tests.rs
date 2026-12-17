//! Exercise the SME2 kernels on real hardware. Executable mappings belong to the
//! emitter's integration tests, outside the instruction encoder.
//!
//! SAFETY: `Executable` copies the emitted words to page-aligned memory, seals
//! it RX and flushes the instruction cache. Entry is at offset zero. The GEMM
//! kernels take C/A/B in x0..x2 and m/n/k/flags in x3..x6. The epilogue takes
//! scale bits in w4. Both preserve d8..d15 across streaming
//! mode changes. Typed vectors supply natural alignment and initialized storage.
//! Empty outputs return before any access, and k == 0 skips A and B loads.

use crate::test_support::must_ok;
use blaze_launch_rt::exec::Executable;
use blaze_own::{Alloc, DropWith, LinearGuard, Vec, cap};

use crate::opt::sme2::{
    SME2_GEMM_FLAG_ACCUM, emit_sme2_epilogue_f32_kernel, emit_sme2_gemm_bf16_f32,
    emit_sme2_gemm_f16_f32, emit_sme2_gemm_f32, emit_sme2_gemm_f64, emit_sme2_gemm_i8_i32,
    emit_sme2_gemm_u8_u32,
};

#[track_caller]
fn map_kernel(#[blaze::consumes] code: cap::Vec<u8>, name: &str) -> Executable using alloc: Alloc<'_> {
    let code = LinearGuard::new(code, |bytes| bytes.drop_with(alloc));
    assert!(!code.is_empty(), "SME2 {name} branch encoding failed");
    Executable::new(code.as_slice(), 0)
        .unwrap_or_else(|error| panic!("cannot map SME2 {name} for execution: {error:?}"))
}

fn has_macos_feature(name: &core::ffi::CStr) -> bool {
    match blaze_sys::macos::sysctl_u32(name) {
        Ok(Some(value)) => value != 0,
        Ok(None) => false,
        Err(error) => panic!("cannot query {name:?} for SME2 execution: {error:?}"),
    }
}

fn ref_gemm_f32(c: &mut [f64], a: &[f32], b: &[f32], m: usize, n: usize, k: usize, accum: bool) {
    for i in 0..m {
        for j in 0..n {
            let mut sum = if accum { c[i * n + j] } else { 0.0 };
            for p in 0..k {
                sum += f64::from(a[i * k + p]) * f64::from(b[p * n + j]);
            }
            c[i * n + j] = sum;
        }
    }
}

fn ref_gemm_f64(c: &mut [f64], a: &[f64], b: &[f64], m: usize, n: usize, k: usize, accum: bool) {
    for i in 0..m {
        for j in 0..n {
            let mut sum = if accum { c[i * n + j] } else { 0.0 };
            for p in 0..k {
                sum += a[i * k + p] * b[p * n + j];
            }
            c[i * n + j] = sum;
        }
    }
}

fn ref_gemm_i8_i32(c: &mut [i32], a: &[i8], b: &[i8], m: usize, n: usize, k: usize, accum: bool) {
    for i in 0..m {
        for j in 0..n {
            let mut sum = if accum { c[i * n + j] } else { 0 };
            for p in 0..k {
                sum = sum.wrapping_add(i32::from(a[i * k + p]).wrapping_mul(i32::from(b[p * n + j])));
            }
            c[i * n + j] = sum;
        }
    }
}

fn ref_gemm_u8_u32(c: &mut [u32], a: &[u8], b: &[u8], m: usize, n: usize, k: usize, accum: bool) {
    for i in 0..m {
        for j in 0..n {
            let mut sum = if accum { c[i * n + j] } else { 0 };
            for p in 0..k {
                sum = sum.wrapping_add(u32::from(a[i * k + p]).wrapping_mul(u32::from(b[p * n + j])));
            }
            c[i * n + j] = sum;
        }
    }
}

type GemmF32Fn = unsafe extern "C" fn(*mut f32, *const f32, *const f32, i64, i64, i64, i64);

#[test]
fn sme2_gemm_f32_executes_correctly_on_hardware() {
    if !has_macos_feature(c"hw.optional.arm.FEAT_SME2") {
        return;
    }

    let alloc = blaze_own::testing::heap().alloc();
    let exec = with alloc = alloc {
        map_kernel(emit_sme2_gemm_f32(), "f32 kernel")
    };
    // SAFETY: `code` is valid AArch64 SME2 machine code matching `GemmF32Fn`'s C ABI,
    // and `exec` stays alive for all calls below.
    let kernel: GemmF32Fn = unsafe { exec.as_fn() };

    let shapes: &[(usize, usize, usize)] = &[
        (16, 16, 16),
        (64, 64, 64),
        (256, 256, 256),
        (33, 65, 67),
        (35, 37, 260),
        (19, 37, 23),
        (1, 1, 1),
        (3, 50, 17),
        (48, 48, 32),
        (4, 4, 0),
        (0, 16, 16),
    ];

    for &(m, n, k) in shapes {
        let mut a = Vec::<f32, _>::with_capacity_in(m * k, alloc);
        for idx in 0..m * k {
            a.push((f32::from(must_ok(u8::try_from(idx.wrapping_mul(37).wrapping_add(11) % 97))) - 48.0) * 0.03125);
        }
        let mut b = Vec::<f32, _>::with_capacity_in(k * n, alloc);
        for idx in 0..k * n {
            b.push((f32::from(must_ok(u8::try_from(idx.wrapping_mul(53).wrapping_add(7) % 89))) - 44.0) * 0.03125);
        }

        for &accum in &[false, true] {
            let mut got = Vec::<f32, _>::with_capacity_in(m * n, alloc);
            let mut expected = Vec::<f64, _>::with_capacity_in(m * n, alloc);
            for idx in 0..m * n {
                let v = (f32::from(must_ok(u8::try_from(idx.wrapping_mul(19).wrapping_add(3) % 61))) - 30.0) * 0.125;
                got.push(v);
                expected.push(f64::from(v));
            }

            let flags = if accum { SME2_GEMM_FLAG_ACCUM } else { 0 };
            // SAFETY: A, B and the disjoint writable output contain m*k, k*n and m*n elements.
            unsafe {
                kernel(
                    got.as_mut_ptr(),
                    a.as_ptr(),
                    b.as_ptr(),
                    must_ok(i64::try_from(m)),
                    must_ok(i64::try_from(n)),
                    must_ok(i64::try_from(k)),
                    flags,
                );
            }
            ref_gemm_f32(&mut expected, &a, &b, m, n, k, accum);

            for idx in 0..m * n {
                let diff = (f64::from(got[idx]) - expected[idx]).abs();
                let scale = expected[idx].abs().max(1.0);
                assert!(
                    diff / scale < 1e-5,
                    "SME2 f32 GEMM mismatch at shape=({m},{n},{k}) accum={accum} idx={idx}: got={} expected={} rel={}",
                    got[idx],
                    expected[idx],
                    diff / scale,
                );
            }
        }
    }
}

type GemmF64Fn = unsafe extern "C" fn(*mut f64, *const f64, *const f64, i64, i64, i64, i64);

#[test]
fn sme2_gemm_f64_executes_correctly_on_hardware() {
    if !has_macos_feature(c"hw.optional.arm.FEAT_SME2")
        || !has_macos_feature(c"hw.optional.arm.FEAT_SME_F64F64")
    {
        return;
    }

    let alloc = blaze_own::testing::heap().alloc();
    let exec = with alloc = alloc {
        map_kernel(emit_sme2_gemm_f64(), "f64 kernel")
    };
    // SAFETY: `code` is valid AArch64 SME2+F64F64 machine code matching `GemmF64Fn`'s C ABI,
    // and `exec` stays alive for all calls below.
    let kernel: GemmF64Fn = unsafe { exec.as_fn() };

    let shapes: &[(usize, usize, usize)] = &[
        (8, 8, 8),
        (16, 16, 16),
        (64, 64, 64),
        (19, 37, 23),
        (1, 1, 1),
        (3, 35, 11),
        (4, 4, 0),
        (0, 8, 8),
    ];

    for &(m, n, k) in shapes {
        let mut a = Vec::<f64, _>::with_capacity_in(m * k, alloc);
        for idx in 0..m * k {
            a.push((f64::from(must_ok(u8::try_from(idx.wrapping_mul(37).wrapping_add(11) % 97))) - 48.0) * 0.03125);
        }
        let mut b = Vec::<f64, _>::with_capacity_in(k * n, alloc);
        for idx in 0..k * n {
            b.push((f64::from(must_ok(u8::try_from(idx.wrapping_mul(53).wrapping_add(7) % 89))) - 44.0) * 0.03125);
        }

        for &accum in &[false, true] {
            let mut got = Vec::<f64, _>::with_capacity_in(m * n, alloc);
            let mut expected = Vec::<f64, _>::with_capacity_in(m * n, alloc);
            for idx in 0..m * n {
                let v = (f64::from(must_ok(u8::try_from(idx.wrapping_mul(19).wrapping_add(3) % 61))) - 30.0) * 0.125;
                got.push(v);
                expected.push(v);
            }

            let flags = if accum { SME2_GEMM_FLAG_ACCUM } else { 0 };
            // SAFETY: A, B and the disjoint writable output contain m*k, k*n and m*n elements.
            unsafe {
                kernel(
                    got.as_mut_ptr(),
                    a.as_ptr(),
                    b.as_ptr(),
                    must_ok(i64::try_from(m)),
                    must_ok(i64::try_from(n)),
                    must_ok(i64::try_from(k)),
                    flags,
                );
            }
            ref_gemm_f64(&mut expected, &a, &b, m, n, k, accum);

            for idx in 0..m * n {
                let diff = (got[idx] - expected[idx]).abs();
                let scale = expected[idx].abs().max(1.0);
                assert!(
                    diff / scale < 1e-12,
                    "SME2 f64 GEMM mismatch at shape=({m},{n},{k}) accum={accum} idx={idx}: got={} expected={} rel={}",
                    got[idx],
                    expected[idx],
                    diff / scale,
                );
            }
        }
    }
}

type GemmI8Fn = unsafe extern "C" fn(*mut i32, *const i8, *const i8, i64, i64, i64, i64);

#[test]
fn sme2_gemm_i8_i32_executes_correctly_on_hardware() {
    if !has_macos_feature(c"hw.optional.arm.FEAT_SME2") {
        return;
    }

    let alloc = blaze_own::testing::heap().alloc();
    let exec = with alloc = alloc {
        map_kernel(emit_sme2_gemm_i8_i32(), "i8->i32 SMOPA kernel")
    };
    // SAFETY: `code` is valid AArch64 SME2 machine code matching `GemmI8Fn`'s C ABI,
    // and `exec` stays alive for all calls below.
    let kernel: GemmI8Fn = unsafe { exec.as_fn() };

    let shapes: &[(usize, usize, usize)] = &[
        (16, 16, 16),
        (32, 32, 32),
        (64, 64, 64),
        (33, 65, 67),
        (35, 37, 1030),
        (19, 37, 23),
        (1, 1, 1),
        (3, 50, 17),
        (4, 4, 0),
        (0, 16, 16),
    ];

    for &(m, n, k) in shapes {
        let mut a = Vec::<i8, _>::with_capacity_in(m * k, alloc);
        for idx in 0..m * k {
            a.push(must_ok(i8::try_from(must_ok(i32::try_from(idx.wrapping_mul(37).wrapping_add(11) % 251)) - 125)));
        }
        let mut b = Vec::<i8, _>::with_capacity_in(k * n, alloc);
        for idx in 0..k * n {
            b.push(must_ok(i8::try_from(must_ok(i32::try_from(idx.wrapping_mul(53).wrapping_add(7) % 241)) - 120)));
        }

        for &accum in &[false, true] {
            let mut got = Vec::<i32, _>::with_capacity_in(m * n, alloc);
            let mut expected = Vec::<i32, _>::with_capacity_in(m * n, alloc);
            for idx in 0..m * n {
                let v = must_ok(i32::try_from(idx.wrapping_mul(19).wrapping_add(3) % 1009)) - 500;
                got.push(v);
                expected.push(v);
            }

            let flags = if accum { SME2_GEMM_FLAG_ACCUM } else { 0 };
            // SAFETY: A, B and the disjoint writable output contain m*k, k*n and m*n elements.
            unsafe {
                kernel(
                    got.as_mut_ptr(),
                    a.as_ptr(),
                    b.as_ptr(),
                    must_ok(i64::try_from(m)),
                    must_ok(i64::try_from(n)),
                    must_ok(i64::try_from(k)),
                    flags,
                );
            }
            ref_gemm_i8_i32(&mut expected, &a, &b, m, n, k, accum);

            for idx in 0..m * n {
                assert_eq!(
                    got[idx], expected[idx],
                    "SME2 i8->i32 SMOPA mismatch at shape=({m},{n},{k}) accum={accum} idx={idx}"
                );
            }
        }
    }
}

type GemmU8Fn = unsafe extern "C" fn(*mut u32, *const u8, *const u8, i64, i64, i64, i64);

#[test]
fn sme2_gemm_u8_u32_executes_correctly_on_hardware() {
    if !has_macos_feature(c"hw.optional.arm.FEAT_SME2") {
        return;
    }

    let alloc = blaze_own::testing::heap().alloc();
    let exec = with alloc = alloc {
        map_kernel(emit_sme2_gemm_u8_u32(), "u8->u32 UMOPA kernel")
    };
    // SAFETY: `code` is valid AArch64 SME2 machine code matching `GemmU8Fn`'s C ABI,
    // and `exec` stays alive for all calls below.
    let kernel: GemmU8Fn = unsafe { exec.as_fn() };

    let shapes: &[(usize, usize, usize)] = &[
        (16, 16, 16),
        (32, 32, 32),
        (64, 64, 64),
        (33, 65, 67),
        (35, 37, 1030),
        (19, 37, 23),
        (1, 1, 1),
        (3, 50, 17),
        (4, 4, 0),
        (0, 16, 16),
    ];

    for &(m, n, k) in shapes {
        let mut a = Vec::<u8, _>::with_capacity_in(m * k, alloc);
        for idx in 0..m * k {
            a.push(must_ok(u8::try_from(idx.wrapping_mul(37).wrapping_add(11) % 251)));
        }
        let mut b = Vec::<u8, _>::with_capacity_in(k * n, alloc);
        for idx in 0..k * n {
            b.push(must_ok(u8::try_from(idx.wrapping_mul(53).wrapping_add(7) % 241)));
        }

        for &accum in &[false, true] {
            let mut got = Vec::<u32, _>::with_capacity_in(m * n, alloc);
            let mut expected = Vec::<u32, _>::with_capacity_in(m * n, alloc);
            for idx in 0..m * n {
                let v = must_ok(u32::try_from(idx.wrapping_mul(19).wrapping_add(3) % 1009));
                got.push(v);
                expected.push(v);
            }

            let flags = if accum { SME2_GEMM_FLAG_ACCUM } else { 0 };
            // SAFETY: A, B and the disjoint writable output contain m*k, k*n and m*n elements.
            unsafe {
                kernel(
                    got.as_mut_ptr(),
                    a.as_ptr(),
                    b.as_ptr(),
                    must_ok(i64::try_from(m)),
                    must_ok(i64::try_from(n)),
                    must_ok(i64::try_from(k)),
                    flags,
                );
            }
            ref_gemm_u8_u32(&mut expected, &a, &b, m, n, k, accum);

            for idx in 0..m * n {
                assert_eq!(
                    got[idx], expected[idx],
                    "SME2 u8->u32 UMOPA mismatch at shape=({m},{n},{k}) accum={accum} idx={idx}"
                );
            }
        }
    }
}

fn f32_to_bf16_bits(v: f32) -> u16 {
    let bits = v.to_bits();
    let round = bits.wrapping_add(0x7fff + ((bits >> 16) & 1));
    must_ok(u16::try_from(round >> 16))
}

fn bf16_bits_to_f32(bits: u16) -> f32 {
    f32::from_bits(u32::from(bits) << 16)
}

fn f32_to_f16_bits(v: f32) -> u16 {
    let bits = v.to_bits();
    let sign = must_ok(u16::try_from((bits >> 16) & 0x8000));
    let exp = must_ok(i32::try_from((bits >> 23) & 0xff)) - 127;
    let mant = bits & 0x007f_ffff;
    if v == 0.0 || exp < -14 {
        return sign;
    }
    let h_exp = must_ok(u16::try_from(exp + 15)) << 10;
    let h_mant = must_ok(u16::try_from(mant >> 13));
    sign | h_exp | h_mant
}

fn f16_bits_to_f32(bits: u16) -> f32 {
    let sign = u32::from(bits & 0x8000) << 16;
    let exp = u32::from((bits >> 10) & 0x1f);
    let mant = u32::from(bits & 0x03ff);
    if exp == 0 {
        return f32::from_bits(sign);
    }
    let f_exp = (exp + (127 - 15)) << 23;
    let f_mant = mant << 13;
    f32::from_bits(sign | f_exp | f_mant)
}

type GemmBf16Fn = unsafe extern "C" fn(*mut f32, *const u16, *const u16, i64, i64, i64, i64);

#[test]
fn sme2_gemm_bf16_f32_executes_correctly_on_hardware() {
    if !has_macos_feature(c"hw.optional.arm.FEAT_SME2") {
        return;
    }

    let alloc = blaze_own::testing::heap().alloc();
    let exec = with alloc = alloc {
        map_kernel(emit_sme2_gemm_bf16_f32(), "bf16->f32 BFMOPA kernel")
    };
    // SAFETY: `code` is valid AArch64 SME2 machine code matching `GemmBf16Fn`'s C ABI,
    // and `exec` stays alive for all calls below.
    let kernel: GemmBf16Fn = unsafe { exec.as_fn() };

    let shapes: &[(usize, usize, usize)] = &[
        (16, 16, 16),
        (32, 32, 32),
        (33, 65, 67),
        (35, 37, 520),
        (19, 37, 23),
        (1, 1, 1),
        (3, 50, 17),
        (4, 4, 0),
        (0, 16, 16),
    ];

    for &(m, n, k) in shapes {
        let mut a = Vec::<u16, _>::with_capacity_in(m * k, alloc);
        let mut a_f32 = Vec::<f32, _>::with_capacity_in(m * k, alloc);
        for idx in 0..m * k {
            let raw = f32_to_bf16_bits((f32::from(must_ok(u8::try_from(idx.wrapping_mul(37).wrapping_add(11) % 31))) - 15.0) * 0.125);
            a.push(raw);
            a_f32.push(bf16_bits_to_f32(raw));
        }
        let mut b = Vec::<u16, _>::with_capacity_in(k * n, alloc);
        let mut b_f32 = Vec::<f32, _>::with_capacity_in(k * n, alloc);
        for idx in 0..k * n {
            let raw = f32_to_bf16_bits((f32::from(must_ok(u8::try_from(idx.wrapping_mul(53).wrapping_add(7) % 29))) - 14.0) * 0.125);
            b.push(raw);
            b_f32.push(bf16_bits_to_f32(raw));
        }

        for &accum in &[false, true] {
            let mut got = Vec::<f32, _>::with_capacity_in(m * n, alloc);
            let mut expected = Vec::<f64, _>::with_capacity_in(m * n, alloc);
            for idx in 0..m * n {
                let v = (f32::from(must_ok(u8::try_from(idx.wrapping_mul(19).wrapping_add(3) % 61))) - 30.0) * 0.125;
                got.push(v);
                expected.push(f64::from(v));
            }

            let flags = if accum { SME2_GEMM_FLAG_ACCUM } else { 0 };
            // SAFETY: A, B and the disjoint writable output contain m*k, k*n and m*n elements.
            unsafe {
                kernel(
                    got.as_mut_ptr(),
                    a.as_ptr(),
                    b.as_ptr(),
                    must_ok(i64::try_from(m)),
                    must_ok(i64::try_from(n)),
                    must_ok(i64::try_from(k)),
                    flags,
                );
            }
            ref_gemm_f32(&mut expected, &a_f32, &b_f32, m, n, k, accum);

            for idx in 0..m * n {
                let diff = (f64::from(got[idx]) - expected[idx]).abs();
                let scale = expected[idx].abs().max(1.0);
                assert!(
                    diff / scale < 1e-5,
                    "SME2 bf16->f32 BFMOPA mismatch at shape=({m},{n},{k}) accum={accum} idx={idx}: got={} expected={}",
                    got[idx],
                    expected[idx],
                );
            }
        }
    }
}

type GemmF16Fn = unsafe extern "C" fn(*mut f32, *const u16, *const u16, i64, i64, i64, i64);

#[test]
fn sme2_gemm_f16_f32_executes_correctly_on_hardware() {
    if !has_macos_feature(c"hw.optional.arm.FEAT_SME2") {
        return;
    }

    let alloc = blaze_own::testing::heap().alloc();
    let exec = with alloc = alloc {
        map_kernel(emit_sme2_gemm_f16_f32(), "f16->f32 FMOPA kernel")
    };
    // SAFETY: `code` is valid AArch64 SME2 machine code matching `GemmF16Fn`'s C ABI,
    // and `exec` stays alive for all calls below.
    let kernel: GemmF16Fn = unsafe { exec.as_fn() };

    let shapes: &[(usize, usize, usize)] = &[
        (16, 16, 16),
        (32, 32, 32),
        (33, 65, 67),
        (35, 37, 520),
        (19, 37, 23),
        (1, 1, 1),
        (3, 50, 17),
        (4, 4, 0),
        (0, 16, 16),
    ];

    for &(m, n, k) in shapes {
        let mut a = Vec::<u16, _>::with_capacity_in(m * k, alloc);
        let mut a_f32 = Vec::<f32, _>::with_capacity_in(m * k, alloc);
        for idx in 0..m * k {
            let raw = f32_to_f16_bits((f32::from(must_ok(u8::try_from(idx.wrapping_mul(37).wrapping_add(11) % 31))) - 15.0) * 0.125);
            a.push(raw);
            a_f32.push(f16_bits_to_f32(raw));
        }
        let mut b = Vec::<u16, _>::with_capacity_in(k * n, alloc);
        let mut b_f32 = Vec::<f32, _>::with_capacity_in(k * n, alloc);
        for idx in 0..k * n {
            let raw = f32_to_f16_bits((f32::from(must_ok(u8::try_from(idx.wrapping_mul(53).wrapping_add(7) % 29))) - 14.0) * 0.125);
            b.push(raw);
            b_f32.push(f16_bits_to_f32(raw));
        }

        for &accum in &[false, true] {
            let mut got = Vec::<f32, _>::with_capacity_in(m * n, alloc);
            let mut expected = Vec::<f64, _>::with_capacity_in(m * n, alloc);
            for idx in 0..m * n {
                let v = (f32::from(must_ok(u8::try_from(idx.wrapping_mul(19).wrapping_add(3) % 61))) - 30.0) * 0.125;
                got.push(v);
                expected.push(f64::from(v));
            }

            let flags = if accum { SME2_GEMM_FLAG_ACCUM } else { 0 };
            // SAFETY: A, B and the disjoint writable output contain m*k, k*n and m*n elements.
            unsafe {
                kernel(
                    got.as_mut_ptr(),
                    a.as_ptr(),
                    b.as_ptr(),
                    must_ok(i64::try_from(m)),
                    must_ok(i64::try_from(n)),
                    must_ok(i64::try_from(k)),
                    flags,
                );
            }
            ref_gemm_f32(&mut expected, &a_f32, &b_f32, m, n, k, accum);

            for idx in 0..m * n {
                let diff = (f64::from(got[idx]) - expected[idx]).abs();
                let scale = expected[idx].abs().max(1.0);
                assert!(
                    diff / scale < 1e-5,
                    "SME2 f16->f32 FMOPA mismatch at shape=({m},{n},{k}) accum={accum} idx={idx}: got={} expected={}",
                    got[idx],
                    expected[idx],
                );
            }
        }
    }
}

type EpilogueFn = unsafe extern "C" fn(*mut f32, *const f32, *const f32, i64, u32);

#[test]
fn sme2_multivec_4v_epilogue_executes_correctly_on_hardware() {
    if !has_macos_feature(c"hw.optional.arm.FEAT_SME2") {
        return;
    }

    let alloc = blaze_own::testing::heap().alloc();
    for apply_relu in [false, true] {
        let exec = with alloc = alloc {
            map_kernel(emit_sme2_epilogue_f32_kernel(apply_relu), "4V epilogue kernel")
        };
        // SAFETY: `code` is valid AArch64 SME2 machine code matching `EpilogueFn`'s C ABI,
        // and `exec` stays alive for all calls below.
        let kernel: EpilogueFn = unsafe { exec.as_fn() };

        for &len in &[0usize, 1, 7, 16, 63, 64, 65, 257] {
            let mut src = Vec::<f32, _>::with_capacity_in(len, alloc);
            let mut bias = Vec::<f32, _>::with_capacity_in(len, alloc);
            let mut got = Vec::<f32, _>::with_capacity_in(len, alloc);
            for i in 0..len {
                src.push((f32::from(must_ok(u8::try_from(i % 19))) - 9.0) * 0.25);
                bias.push((f32::from(must_ok(u8::try_from(i % 11))) - 5.0) * 0.125);
                got.push(-999.0);
            }
            let scale = 1.5f32;
            // SAFETY: All three buffers have len elements and the output is disjoint.
            unsafe { kernel(got.as_mut_ptr(), src.as_ptr(), bias.as_ptr(), must_ok(i64::try_from(len)), scale.to_bits()); }
            for i in 0..len {
                let mut expected = src[i].mul_add(scale, bias[i]);
                if apply_relu && expected < 0.0 {
                    expected = 0.0;
                }
                assert!(
                    (got[i] - expected).abs() < 1e-6,
                    "SME2 4V epilogue mismatch at len={len} relu={apply_relu} idx={i}: got={} expected={}",
                    got[i],
                    expected,
                );
            }
        }
    }
}
