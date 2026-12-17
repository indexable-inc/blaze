//! Hardware CRC32 and CRC32C intrinsics:
//! - AArch64 (`FEAT_CRC32`): `llvm.aarch64.crc32{b,h,w,x}` (IEEE 802.3 polynomial `0xEDB8_8320`)
//!   and `llvm.aarch64.crc32c{b,h,w,x}` (Castagnoli polynomial `0x82F6_3B78`).
//! - x86 / x86-64 (SSE4.2): `llvm.x86.sse42.crc32.{32.8,32.16,32.32,64.64}` (Castagnoli polynomial
//!   `0x82F6_3B78`, with `64.64` taking/returning `u64` and zero-extending the 32-bit CRC).
//!
//! Built as LIR `Op::TargetIntrinsic` operations so both AArch64 and x86-64 backends emit single
//! hardware `crc32` instructions and the LIR reference evaluator executes exact polynomial semantics.
//!
//! The pinned stdarch declares them in `extern "llvm-intrinsic"` blocks:
//! - `arm_shared/neon/generated.rs`: `crc32{b,h,w}` / `crc32c{b,h,w}` as `fn(u32, u32) -> u32`;
//! - `aarch64/neon/generated.rs`: `crc32x` / `crc32cx` as `fn(u32, u64) -> u32`;
//! - `x86/sse42.rs`: `crc32_32_{8,16,32}` as `fn(u32, u8|u16|u32) -> u32`;
//! - `x86_64/sse42.rs`: `crc32_64_64` as `fn(u64, u64) -> u64`.

use core::alloc::Allocator;

use blaze_lir::builder::{Param, Variadic};
use blaze_lir::func::Conv;
use blaze_lir::builder::Sink;
use blaze_lir::{Builder, Ty, Value};

/// A hardware CRC32 or CRC32C intrinsic (AArch64 `FEAT_CRC32` or x86 SSE4.2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Crc32Fn {
    Crc32b,
    Crc32h,
    Crc32w,
    Crc32x,
    Crc32cb,
    Crc32ch,
    Crc32cw,
    Crc32cx,
    X86Crc32_32_8,
    X86Crc32_32_16,
    X86Crc32_32_32,
    X86Crc32_64_64,
}

impl Crc32Fn {
    /// The LLVM link name declared by stdarch.
    pub const fn link_name(self) -> &'static str {
        match self {
            Self::Crc32b => "llvm.aarch64.crc32b",
            Self::Crc32h => "llvm.aarch64.crc32h",
            Self::Crc32w => "llvm.aarch64.crc32w",
            Self::Crc32x => "llvm.aarch64.crc32x",
            Self::Crc32cb => "llvm.aarch64.crc32cb",
            Self::Crc32ch => "llvm.aarch64.crc32ch",
            Self::Crc32cw => "llvm.aarch64.crc32cw",
            Self::Crc32cx => "llvm.aarch64.crc32cx",
            Self::X86Crc32_32_8 => "llvm.x86.sse42.crc32.32.8",
            Self::X86Crc32_32_16 => "llvm.x86.sse42.crc32.32.16",
            Self::X86Crc32_32_32 => "llvm.x86.sse42.crc32.32.32",
            Self::X86Crc32_64_64 => "llvm.x86.sse42.crc32.64.64",
        }
    }

    /// Expected LIR scalar type of the first (`crc` accumulator) operand and the return value.
    pub const fn crc_ty(self) -> Ty {
        match self {
            Self::X86Crc32_64_64 => Ty::I64,
            Self::Crc32b
            | Self::Crc32h
            | Self::Crc32w
            | Self::Crc32x
            | Self::Crc32cb
            | Self::Crc32ch
            | Self::Crc32cw
            | Self::Crc32cx
            | Self::X86Crc32_32_8
            | Self::X86Crc32_32_16
            | Self::X86Crc32_32_32 => Ty::I32,
        }
    }

    /// Expected LIR scalar type of the second (`data`) operand.
    pub const fn data_ty(self) -> Ty {
        match self {
            Self::Crc32x | Self::Crc32cx | Self::X86Crc32_64_64 => Ty::I64,
            Self::X86Crc32_32_8 => Ty::I8,
            Self::X86Crc32_32_16 => Ty::I16,
            Self::Crc32b | Self::Crc32h | Self::Crc32w | Self::Crc32cb | Self::Crc32ch | Self::Crc32cw | Self::X86Crc32_32_32 => Ty::I32,
        }
    }
}

/// Parses an AArch64 or x86 SSE4.2 CRC32 / CRC32C LLVM intrinsic link name.
pub fn named(link_name: &str) -> Option<Crc32Fn> {
    Some(match link_name {
        "llvm.aarch64.crc32b" => Crc32Fn::Crc32b,
        "llvm.aarch64.crc32h" => Crc32Fn::Crc32h,
        "llvm.aarch64.crc32w" => Crc32Fn::Crc32w,
        "llvm.aarch64.crc32x" => Crc32Fn::Crc32x,
        "llvm.aarch64.crc32cb" => Crc32Fn::Crc32cb,
        "llvm.aarch64.crc32ch" => Crc32Fn::Crc32ch,
        "llvm.aarch64.crc32cw" => Crc32Fn::Crc32cw,
        "llvm.aarch64.crc32cx" => Crc32Fn::Crc32cx,
        "llvm.x86.sse42.crc32.32.8" => Crc32Fn::X86Crc32_32_8,
        "llvm.x86.sse42.crc32.32.16" => Crc32Fn::X86Crc32_32_16,
        "llvm.x86.sse42.crc32.32.32" => Crc32Fn::X86Crc32_32_32,
        "llvm.x86.sse42.crc32.64.64" => Crc32Fn::X86Crc32_64_64,
        _ => return None,
    })
}

/// Builds the CRC32/CRC32C update over `crc: f.crc_ty()` and `data: f.data_ty()`, returning
/// `f.crc_ty()` as a native `Op::TargetIntrinsic` lowered directly to hardware `crc32`.
pub fn build<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>, f: Crc32Fn, crc: Value, data: Value) -> Value {
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(f.crc_ty()), Param::of(f.data_ty())], &[Param::of(f.crc_ty())]);
    let id = b.intrinsic(f.link_name(), sig);
    b.target_intrinsic(id, &[crc, data])
}

#[cfg(test)]
mod tests {
    use blaze_lir::builder::{Param, Variadic};
    use blaze_own::testing::TestHeap;
    use blaze_lir::eval::{Outcome, Val, run_in};
    use blaze_lir::func::{BlockKind, Conv, Func};
    use blaze_lir::{Builder, Full, Ty};

    use super::{Crc32Fn, build, named};
    use crate::intrinsics::target::{Target, named as target_named};

    const POLY_IEEE: u32 = 0xEDB8_8320;
    const POLY_CASTAGNOLI: u32 = 0x82F6_3B78;

    fn ref_crc(mut crc: u32, data: u64, bits: u32, poly: u32) -> u32 {
        let mut d = data;
        for _ in 0..bits {
            let bit = (u64::from(crc) ^ d) & 1;
            crc >>= 1;
            if bit != 0 {
                crc ^= poly;
            }
            d >>= 1;
        }
        crc
    }

    fn run_lir(f: Crc32Fn, crc: u64, data: u64) -> u64 {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(f.crc_ty())]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let crc_bits = if f.crc_ty() == Ty::I64 { crc } else { crc & u64::from(u32::MAX) };
        let data_bits = match f.data_ty() {
            Ty::I8 => data & u64::from(u8::MAX),
            Ty::I16 => data & u64::from(u16::MAX),
            Ty::I32 => data & u64::from(u32::MAX),
            _ => data,
        };
        let v_crc = b.iconst(f.crc_ty(), u128::from(crc_bits));
        let v_data = b.iconst(f.data_ty(), u128::from(data_bits));
        let res = build(&mut b, f, v_crc, v_data);
        b.ret(&[res]);
        let func: Func<TestHeap> = match b.finish_checked() {
            Ok(value) => value,
            Err(err) => panic!("{}: {err:?}", "valid CRC32 LIR"),
        };
        let outcome = match run_in(func.view(), &[], 1_000_000, TestHeap) {
            Ok(outcome) => outcome,
            Err(err) => panic!("{}: {err:?}", "LIR eval"),
        };
        match outcome {
            Outcome::Returned(v) => match v.first() {
                Some(Val::Int(x)) => match u64::try_from(*x) {
                    Ok(value) => value,
                    Err(err) => panic!("{}: {err:?}", "u64 bits"),
                },
                other => panic!("expected Int, got {other:?}"),
            },
            other => panic!("did not return: {other:?}"),
        }
    }

    #[test]
    fn crc32_and_crc32c_match_reference_and_hardware() {
        let cases = [
            (Crc32Fn::Crc32b, "llvm.aarch64.crc32b", 8, POLY_IEEE),
            (Crc32Fn::Crc32h, "llvm.aarch64.crc32h", 16, POLY_IEEE),
            (Crc32Fn::Crc32w, "llvm.aarch64.crc32w", 32, POLY_IEEE),
            (Crc32Fn::Crc32x, "llvm.aarch64.crc32x", 64, POLY_IEEE),
            (Crc32Fn::Crc32cb, "llvm.aarch64.crc32cb", 8, POLY_CASTAGNOLI),
            (Crc32Fn::Crc32ch, "llvm.aarch64.crc32ch", 16, POLY_CASTAGNOLI),
            (Crc32Fn::Crc32cw, "llvm.aarch64.crc32cw", 32, POLY_CASTAGNOLI),
            (Crc32Fn::Crc32cx, "llvm.aarch64.crc32cx", 64, POLY_CASTAGNOLI),
            (Crc32Fn::X86Crc32_32_8, "llvm.x86.sse42.crc32.32.8", 8, POLY_CASTAGNOLI),
            (Crc32Fn::X86Crc32_32_16, "llvm.x86.sse42.crc32.32.16", 16, POLY_CASTAGNOLI),
            (Crc32Fn::X86Crc32_32_32, "llvm.x86.sse42.crc32.32.32", 32, POLY_CASTAGNOLI),
            (Crc32Fn::X86Crc32_64_64, "llvm.x86.sse42.crc32.64.64", 64, POLY_CASTAGNOLI),
        ];
        for (f, name, bits, poly) in cases {
            assert_eq!(named(name), Some(f));
            assert_eq!(target_named(name), Ok(Target::Crc32(f)));
            assert_eq!(Target::Crc32(f).link_name(), name);
            for (crc, data) in [(0u64, 0u64), (0x1234_5678_ffff_ffff, 0x0123_4567_89ab_cdef), (0xabcd_0000_dead_beef, 0xfedc_ba98_7654_3210)] {
                let got = run_lir(f, crc, data);
                let Ok(crc32) = u32::try_from(crc & u64::from(u32::MAX)) else {
                    panic!("low CRC word");
                };
                let want = u64::from(ref_crc(crc32, data, bits, poly));
                assert_eq!(got, want, "{name}({crc:#x}, {data:#x})");
                #[cfg(all(target_arch = "aarch64", target_feature = "crc"))]
                #[expect(unsafe_code, reason = "compare with hardware CRC intrinsics on CRC-enabled AArch64")]
                unsafe {
                    let Ok(byte) = u8::try_from(data & u64::from(u8::MAX)) else {
                        panic!("low byte");
                    };
                    let Ok(half) = u16::try_from(data & u64::from(u16::MAX)) else {
                        panic!("low halfword");
                    };
                    let Ok(word) = u32::try_from(data & u64::from(u32::MAX)) else {
                        panic!("low word");
                    };
                    let hw = match f {
                        Crc32Fn::Crc32b => u64::from(core::arch::aarch64::__crc32b(crc32, byte)),
                        Crc32Fn::Crc32h => u64::from(core::arch::aarch64::__crc32h(crc32, half)),
                        Crc32Fn::Crc32w => u64::from(core::arch::aarch64::__crc32w(crc32, word)),
                        Crc32Fn::Crc32x => u64::from(core::arch::aarch64::__crc32d(crc32, data)),
                        Crc32Fn::Crc32cb | Crc32Fn::X86Crc32_32_8 => u64::from(core::arch::aarch64::__crc32cb(crc32, byte)),
                        Crc32Fn::Crc32ch | Crc32Fn::X86Crc32_32_16 => u64::from(core::arch::aarch64::__crc32ch(crc32, half)),
                        Crc32Fn::Crc32cw | Crc32Fn::X86Crc32_32_32 => u64::from(core::arch::aarch64::__crc32cw(crc32, word)),
                        Crc32Fn::Crc32cx | Crc32Fn::X86Crc32_64_64 => u64::from(core::arch::aarch64::__crc32cd(crc32, data)),
                    };
                    assert_eq!(got, hw, "hw mismatch {name}({crc:#x}, {data:#x})");
                }
            }
        }
    }
}
