//! Each suite shares one module so Zig discovers transitive tests once.
comptime {
    _ = @import("front_tests.zig");
    _ = @import("climb_tests.zig");
    _ = @import("report/report_tests.zig");
    _ = @import("backend_tests.zig");
    _ = @import("e2e_tests.zig");
    _ = @import("store/store_tests.zig");
    _ = @import("store/gh_fetch.zig");
    _ = @import("tier0/tier0_tests.zig");
    _ = @import("fast/fast_tests.zig");
    _ = @import("ood/ood_tests.zig");
    _ = @import("ood/pgo_tier_up_tests.zig");
    _ = @import("ood/lazy_speculative.zig");
    _ = @import("ood/ssa_futamura_tests.zig");
    _ = @import("ood/hw_floor_tests.zig");
    _ = @import("ood/egraph_superopt_tests.zig");
    _ = @import("x86_64_tests.zig");
    _ = @import("ir/ixtv1.zig");
    _ = @import("main.zig");
    _ = @import("ir/ixtb.zig");
    _ = @import("valid_store.zig");
    _ = @import("codegen/neon_kernels.zig");
    _ = @import("ood2/mod.zig");
    _ = @import("ood2/sme2_metal_tests.zig");
    _ = @import("ood2/ipra_nop_tests.zig");
    _ = @import("ood2/pmull_sfi_tests.zig");
    _ = @import("ood2/incremental_exec_tests.zig");
    _ = @import("codegen/pe_coff_tests.zig");
    _ = @import("lang/lang_tests.zig");
    _ = @import("cli_ood_wire.zig");
}
