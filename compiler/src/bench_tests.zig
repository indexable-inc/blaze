//! Hardware microbenchmarks and load-sensitive performance thresholds.
comptime {
    _ = @import("accel/accel_tests.zig");
    _ = @import("accel/pgo_tier_up_tests.zig");
    _ = @import("accel/lazy_speculative.zig");
    _ = @import("accel/ssa_futamura_tests.zig");
    _ = @import("accel/hw_floor_tests.zig");
    _ = @import("accel/egraph_superopt_tests.zig");
    _ = @import("valid_store.zig");
    _ = @import("codegen/neon_kernels.zig");
    _ = @import("accel/mod.zig");
    _ = @import("accel/sme2_metal_tests.zig");
    _ = @import("accel/ipra_nop_tests.zig");
    _ = @import("accel/pmull_sfi_tests.zig");
    _ = @import("accel/incremental_exec_tests.zig");
}

test "store benchmark warm extent lookup" {
    try @import("store/store_tests/cache.zig").checkExtents(true);
}
