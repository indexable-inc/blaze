//! Direct Native Apple Silicon AArch64 Emitter (0-Overhead Linear-Scan + AAPCS64 + SFI `uxtw`).
//!
//! Emits native 32-bit AArch64 machine words directly into a flat `std.ArrayListUnmanaged(u32)`
//! with zero LLVM, zero C, and zero external linker. Supports:
//! - Full AAPCS64 prologue/epilogue (`stp`/`ldp x29, x30`, callee-saved frame)
//! - Direct `BL` multi-function calls & recursion (`x0..x7`)
//! - Sound parallel-move & critical-edge SSA phi lowering
//! - `stack_alloc`, `load8/32/64`, `store8/32/64`, `gep`, `str_ptr` (`ADRP + ADD`)
//! - Fast inline `memchr` byte-scan loop
//! - Raw Darwin `SVC #0x80` syscalls
//! - `SfiAArch64_v1` 4 GiB `uxtw` mode (`[x26, w_idx, uxtw]` + `x27` fuel guard + `BTI c`)

const types = @import("aarch64/types.zig");
/// Vectors of 16 bytes are values here: `v128`, `load128` and `store128`.
pub const VECTOR_VALUES = true;
pub const CodegenMode = types.CodegenMode;
pub const CodegenError = types.CodegenError;
pub const CpuFeatures = types.CpuFeatures;
pub const Cond = types.Cond;
pub const FP = types.FP;
pub const LR = types.LR;
pub const SP = types.SP;
pub const XZR = types.XZR;
pub const SFI_HOSTCALL_REG = types.SFI_HOSTCALL_REG;
pub const SFI_LEN_REG = types.SFI_LEN_REG;
pub const SFI_MASK_REG = types.SFI_MASK_REG;
pub const SFI_BASE_REG = types.SFI_BASE_REG;
pub const SFI_FUEL_REG = types.SFI_FUEL_REG;
pub const GlobalPatch = types.GlobalPatch;
pub const ExternPatch = types.ExternPatch;
pub const CompiledModule = types.CompiledModule;
pub const enc = @import("aarch64/enc.zig");
pub const compileModule = @import("aarch64/module.zig").compileModule;
test {
    _ = @import("aarch64/tests.zig");
}

/// Cross-encode even when the host cannot execute an ARM image. A Linux
/// ARM host can also run images whose guest calls have Linux equivalents.
pub fn compileForTest(a: @import("std").mem.Allocator, module: *const @import("../ir/ssa/mod.zig").Module) !CompiledModule {
    const host = @import("builtin");
    const mode: CodegenMode = if (host.os.tag == .linux and host.cpu.arch == .aarch64) .linux else .native;
    return compileModule(a, module, mode, .native()) catch |err| switch (err) {
        error.UnsupportedDarwinSyscall => return error.SkipZigTest,
        else => return err,
    };
}
