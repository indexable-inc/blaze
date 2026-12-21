//! Hardware microbenchmarks and load-sensitive performance thresholds.
comptime {
    _ = @import("ood/ood_tests.zig");
    _ = @import("ood/pgo_tier_up_tests.zig");
    _ = @import("ood/lazy_speculative.zig");
    _ = @import("ood/ssa_futamura_tests.zig");
    _ = @import("ood/hw_floor_tests.zig");
    _ = @import("ood/egraph_superopt_tests.zig");
    _ = @import("valid_store.zig");
    _ = @import("codegen/neon_kernels.zig");
    _ = @import("ood2/mod.zig");
    _ = @import("ood2/sme2_metal_tests.zig");
    _ = @import("ood2/ipra_nop_tests.zig");
    _ = @import("ood2/pmull_sfi_tests.zig");
    _ = @import("ood2/incremental_exec_tests.zig");
}
