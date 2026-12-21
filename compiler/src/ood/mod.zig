//! Out-of-Distribution (OOD) compiler, JIT, hardware-floor, and superoptimizer modules.
//!
//! Canonical entry point for consuming OOD subsystems from `main.zig`, `ir/opt.zig`,
//! and `codegen/` in downstream integration waves.

// Existing OOD foundation modules
pub const binary_ast = @import("binary_ast.zig");
pub const inproc_sfi_exec = @import("inproc_sfi_exec.zig");
pub const lazy_trampoline = @import("lazy_trampoline.zig");
pub const pgo_devirt = @import("pgo_devirt.zig");
pub const pgo_tier_up = @import("pgo_tier_up.zig");
pub const speculative_daemon = @import("speculative_daemon.zig");

// OOD-1: 4-byte stub lazy speculative 17-core ARM64 JIT engine
pub const lazy_speculative = @import("lazy_speculative.zig");

// OOD-2: 8B/inst compact SSA graph store & Futamura ARM64 regex JIT
pub const ssa_graph_store = @import("ssa_graph_store.zig");
pub const futamura_jit = @import("futamura_jit.zig");

// OOD-3: Hardware-floor LDNP Q streaming, CSEL branchless, SME2 probe, Ptr32 PGO SoA
pub const ldnp_branchless_sme2 = @import("ldnp_branchless_sme2.zig");
pub const ptr32_soa = @import("ptr32_soa.zig");

// OOD-4: E-graph equality saturation superoptimizer & ValId mmap cache
pub const egraph_superopt = @import("egraph_superopt.zig");
pub const val_superopt_cache = @import("val_superopt_cache.zig");

test "ood/mod.zig exports all OOD modules" {
    const std = @import("std");
    inline for (.{
        binary_ast,
        inproc_sfi_exec,
        lazy_trampoline,
        pgo_devirt,
        pgo_tier_up,
        speculative_daemon,
        lazy_speculative,
        ssa_graph_store,
        futamura_jit,
        ldnp_branchless_sme2,
        ptr32_soa,
        egraph_superopt,
        val_superopt_cache,
    }) |m| {
        comptime std.debug.assert(@typeInfo(m) == .@"struct");
    }
}
