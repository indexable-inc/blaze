//! Compiler, JIT and hardware acceleration.
pub const metal_prefix_parse = @import("metal_prefix_parse.zig");
pub const sme2_512bit = @import("sme2_512bit.zig");
pub const metal_zerocopy = @import("metal_zerocopy.zig");
pub const zero_abi_ipra = @import("zero_abi_ipra.zig");
pub const nop_patch_guards = @import("nop_patch_guards.zig");
pub const pmull_lexer = @import("pmull_lexer.zig");
pub const in_daemon_sfi = @import("in_daemon_sfi.zig");
pub const incremental_exec = @import("incremental_exec.zig");
pub const binary_ast = @import("binary_ast.zig");
pub const inproc_sfi_exec = @import("inproc_sfi_exec.zig");
pub const sfi_test_runner = @import("sfi_test_runner.zig");
pub const lazy_trampoline = @import("lazy_trampoline.zig");
pub const pgo_devirt = @import("pgo_devirt.zig");
pub const pgo_tier_up = @import("pgo_tier_up.zig");
pub const speculative_daemon = @import("speculative_daemon.zig");
pub const lazy_speculative = @import("lazy_speculative.zig");
pub const ssa_graph_store = @import("ssa_graph_store.zig");
pub const futamura_jit = @import("futamura_jit.zig");
pub const ldnp_branchless_sme2 = @import("ldnp_branchless_sme2.zig");
pub const ptr32_soa = @import("ptr32_soa.zig");
pub const egraph_superopt = @import("egraph_superopt.zig");
pub const val_superopt_cache = @import("val_superopt_cache.zig");

test "accel exports all acceleration modules" {
    const std = @import("std");
    inline for (.{
        binary_ast,
        inproc_sfi_exec,
        sfi_test_runner,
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
        sme2_512bit,
        metal_zerocopy,
        metal_prefix_parse,
        zero_abi_ipra,
        nop_patch_guards,
        pmull_lexer,
        in_daemon_sfi,
        incremental_exec,
    }) |m| {
        comptime std.debug.assert(@typeInfo(m) == .@"struct");
    }
}
