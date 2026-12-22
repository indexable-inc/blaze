//! Hardware microbenchmarks and load-sensitive performance thresholds.
comptime {
    _ = @import("accel/futamura_tests.zig");
    _ = @import("accel/sme2_tests.zig");
    _ = @import("accel/pmull_sfi_tests.zig");
    _ = @import("codegen/neon_kernels.zig");
}

test "store benchmark warm extent lookup" {
    try @import("store/store_tests/cache.zig").checkExtents(true);
}
