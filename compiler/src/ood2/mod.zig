//! Out-of-Distribution Wave 2 (OOD-2) hardware-floor, IPRA, SIMD-lexer, SFI, and incremental execution modules.
//!
//! Canonical entry point for consuming OOD-2 subsystems from `main.zig`, `ir/`,
//! and `codegen/` in downstream integration waves.

// OOD-5: 512-bit SME2 streaming-SVE / ZT0-LUTI4 JIT kernels & zero-copy Metal GPU compute
pub const sme2_512bit = @import("sme2_512bit.zig");
pub const metal_zerocopy = @import("metal_zerocopy.zig");

// OOD-6: Zero-ABI whole-program IPRA & zero-cycle NOP-patched ARM64 MAP_JIT guards
pub const zero_abi_ipra = @import("zero_abi_ipra.zig");
pub const nop_patch_guards = @import("nop_patch_guards.zig");

// OOD-7: 64-byte NEON PMULL bit-parallel lexer & 4 GiB in-daemon SFI runner
pub const pmull_lexer = @import("pmull_lexer.zig");
pub const in_daemon_sfi = @import("in_daemon_sfi.zig");

// OOD-8: Transitive-ValId Merkle incremental execution engine & BLAKE3 mmap memo cache
pub const incremental_exec = @import("incremental_exec.zig");

test "ood2/mod.zig exports all OOD-2 modules" {
    const std = @import("std");
    inline for (.{
        sme2_512bit,
        metal_zerocopy,
        zero_abi_ipra,
        nop_patch_guards,
        pmull_lexer,
        in_daemon_sfi,
        incremental_exec,
    }) |m| {
        comptime std.debug.assert(@typeInfo(m) == .@"struct");
    }
}
