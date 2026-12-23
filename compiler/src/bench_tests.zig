//! Hardware microbenchmarks and load-sensitive performance thresholds.
comptime {
    _ = @import("accel/m5_alien.zig");
    _ = @import("accel/sme.zig");
    _ = @import("codegen/sfi/pmull_sfi_tests.zig");
    _ = @import("codegen/neon_kernels.zig");
}

test "store benchmark warm extent lookup" {
    try @import("store/store_tests/cache.zig").checkExtents(true);
}
