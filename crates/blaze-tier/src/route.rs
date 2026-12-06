//! Which tier compiles an instance first (INTRINSICS.md 3.3, P8), by what the instance holds.
//!
//! - A GPU / bare-device target (`Arch::Nvptx64`, `Arch::Amdgpu`, `Os::Device`), a target
//!   intrinsic, an `asm!` block (`Op::TargetIntrinsic`, `Op::Asm`, `Op::AsmBr`), or a target
//!   feature beyond the machine's supported set (base features plus enabled [`Machine::features`]
//!   bits): `Optimized`.
//! - Otherwise a dependency's instance: `Reference` (D100.12: shared instances never pass through
//!   `Fast`; an `Optimizer` record of it from the shared cache is a lookup made before any tier
//!   runs, not this route's choice).
//! - Otherwise: `Fast` (`FastTier` / `Optimizer::fast()` zero-midend cold JIT codegen).
//!
//! The `features` column is LLVM's `"target-features"` form (`+avx2,+fma`, blaze-lir func.rs).
//! A function's set is within `machine` when every entry is `+<name>` with `<name>` among either
//! the LLVM names [`base`] turns on or the hardware feature bits enabled in `machine.features`.
//! Anything else (an unsupported feature, a `-` entry turning a base feature off, or a malformed
//! entry) is beyond `machine`.

use blaze_lir::{Op, View};

use crate::{Arch, Machine, Os, TierName, features::base};

/// The tier that compiles `func` first on `machine`; `dependency` when the instance is of a
/// dependency (or shared) rather than of the workspace.
///
/// Cold JIT pipeline on AArch64 and x86-64: `Fast` (`FastTier` / `Optimizer::fast()`, zero-midend
/// RPO single-pass codegen) -> [`optimizing_tier`] (`TierName::Optimizer`, PGO-hot tier-up and
/// AOT export).
pub fn first_tier(func: View<'_>, machine: Machine, dependency: bool) -> TierName {
    if machine.arch.is_gpu() || machine.os == Os::Device {
        return TierName::Optimized;
    }
    let target_intrinsic = Op::TargetIntrinsic as u8;
    let asm = Op::Asm as u8;
    let asm_br = Op::AsmBr as u8;
    if func.ops.iter().any(|&op| op == target_intrinsic || op == asm || op == asm_br) {
        return TierName::Optimized;
    }
    if !within_machine(func.features, machine) {
        return TierName::Optimized;
    }
    if dependency { TierName::Reference } else { TierName::Fast }
}

/// The default optimizing tier for tier-up (from `Fast`) and release/export builds on `machine`.
///
/// Routes through Blaze's native non-LLVM [`TierName::Optimizer`] tier by default on both AArch64
/// and x86-64 (including features enabled in `machine.features`), reserving [`TierName::Optimized`]
/// for raw `asm!`, target intrinsics, features unsupported by `machine`, or GPU/device targets
/// (`Nvptx64`/`Amdgpu`/`Os::Device`).
pub fn optimizing_tier(func: View<'_>, machine: Machine) -> TierName {
    if machine.arch.is_gpu() || machine.os == Os::Device {
        return TierName::Optimized;
    }
    let target_intrinsic = Op::TargetIntrinsic as u8;
    let asm = Op::Asm as u8;
    let asm_br = Op::AsmBr as u8;
    if func.ops.iter().any(|&op| op == target_intrinsic || op == asm || op == asm_br) {
        return TierName::Optimized;
    }
    if !within_machine(func.features, machine) {
        return TierName::Optimized;
    }
    match machine.arch {
        Arch::Arm64 | Arch::X86_64 => TierName::Optimizer,
        Arch::Nvptx64 | Arch::Amdgpu => TierName::Optimized,
    }
}

/// Whether the LLVM feature string `features` turns on only what `machine`'s base set and
/// explicitly enabled [`Machine::features`] bits provide.
fn within_machine(features: &[u8], machine: Machine) -> bool {
    if features.is_empty() {
        return true;
    }
    let base = base(machine.arch, machine.os);
    features.split(|&b| b == b',').all(|entry| match entry.split_first() {
        Some((b'+', name)) => {
            base.llvm_names().any(|it| it.as_bytes() == name) || machine_enables_llvm(machine, name)
        }
        _ => false,
    })
}

/// Whether `machine.features` explicitly enables the LLVM target feature `name` for `machine.arch`.
fn machine_enables_llvm(machine: Machine, name: &[u8]) -> bool {
    let f = machine.features;
    match machine.arch {
        Arch::Arm64 => match name {
            b"lse" => f & Machine::LSE != 0,
            b"dotprod" => f & Machine::DOTPROD != 0,
            b"cssc" => f & Machine::CSSC != 0,
            b"sha3" => f & Machine::SHA3 != 0,
            b"crc" => f & Machine::CRC32 != 0,
            b"i8mm" => f & Machine::I8MM != 0,
            b"aes" => f & Machine::AES != 0,
            b"sha2" => f & Machine::SHA2 != 0,
            b"sme" => f & (Machine::SME | Machine::SME2) != 0,
            b"sme2" => f & Machine::SME2 != 0,
            _ => false,
        },
        Arch::X86_64 => match name {
            b"bmi2" => f & Machine::BMI2 != 0,
            b"fma" => f & Machine::FMA != 0,
            b"avx2" | b"avx" | b"sse4.2" | b"sse4.1" | b"ssse3" | b"sse3" | b"crc32" => {
                f & (Machine::AVX2 | Machine::AVX512) != 0
            }
            b"avx512f" | b"avx512bw" | b"avx512dq" | b"avx512vl" | b"avx512cd" => {
                f & Machine::AVX512 != 0
            }
            b"aes" => f & Machine::AES != 0,
            b"sha" => f & Machine::SHA2 != 0,
            _ => false,
        },
        Arch::Nvptx64 | Arch::Amdgpu => false,
    }
}

#[cfg(test)]
mod tests {
    use blaze_lir::{Func, Head, Op};
    use blaze_own::Alloc;

    use super::{first_tier, optimizing_tier};
    use crate::{Arch, Machine, Os, TierName};

    fn dummy_func(ops: &[Op], features: &str) -> Func<Alloc<'static>> {
        let mut func = Func::new_in(Head::default(), Alloc::global());
        for &op in ops {
            func.ops.push(op as u8);
        }
        func.features.extend_from_slice(features.as_bytes());
        func
    }

    #[test]
    fn cold_jit_routes_cpu_functions_to_fast_and_hot_to_optimizer() {
        let plain = dummy_func(&[Op::Param, Op::Add, Op::Return], "");
        let arm64_mac = Machine { arch: Arch::Arm64, os: Os::MacOs, features: Machine::LSE };
        let arm64_linux = Machine { arch: Arch::Arm64, os: Os::Linux, features: Machine::LSE };
        let x64_linux = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::X64_LEVEL };

        for machine in [arm64_mac, arm64_linux, x64_linux] {
            assert_eq!(first_tier(plain.view(), machine, false), TierName::Fast);
            assert_eq!(first_tier(plain.view(), machine, true), TierName::Reference);
            assert_eq!(optimizing_tier(plain.view(), machine), TierName::Optimizer);
        }
    }

    #[test]
    fn machine_enabled_features_route_to_fast_and_optimizer_not_unbuilt_optimized() {
        let arm64_linux_lse = Machine { arch: Arch::Arm64, os: Os::Linux, features: Machine::LSE };
        let lse_fn = dummy_func(&[], "+lse");
        assert_eq!(first_tier(lse_fn.view(), arm64_linux_lse, false), TierName::Fast);
        assert_eq!(optimizing_tier(lse_fn.view(), arm64_linux_lse), TierName::Optimizer);

        let x64_v3 = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::X64_LEVEL };
        let avx2_fn = dummy_func(&[], "+avx2,+fma");
        assert_eq!(first_tier(avx2_fn.view(), x64_v3, false), TierName::Fast);
        assert_eq!(optimizing_tier(avx2_fn.view(), x64_v3), TierName::Optimizer);

        // Unenabled feature (`+avx512f` without `Machine::AVX512`) or disabled base feature (`-lse`)
        // still routes away from Fast/Optimizer.
        let avx512_fn = dummy_func(&[], "+avx512f");
        assert_eq!(first_tier(avx512_fn.view(), x64_v3, false), TierName::Optimized);
        let no_lse_fn = dummy_func(&[], "-lse");
        assert_eq!(first_tier(no_lse_fn.view(), arm64_linux_lse, false), TierName::Optimized);

        // GPU and bare-device targets route to Optimized.
        for dev in [
            Machine { arch: Arch::Nvptx64, os: Os::Device, features: 0 },
            Machine { arch: Arch::Amdgpu, os: Os::Device, features: 0 },
            Machine { arch: Arch::Arm64, os: Os::Device, features: 0 },
        ] {
            assert_eq!(first_tier(lse_fn.view(), dev, false), TierName::Optimized);
            assert_eq!(optimizing_tier(lse_fn.view(), dev), TierName::Optimized);
        }
    }
}
