//! Each suite shares one module so Zig discovers transitive tests once.
comptime {
    _ = @import("sema/lower.zig");
    _ = @import("sema/check/run.zig");
    _ = @import("front_tests.zig");
    _ = @import("climb/tests.zig");
    _ = @import("report/report_tests.zig");
    _ = @import("backend_tests.zig");
    _ = @import("e2e_tests.zig");
    _ = @import("store/store_tests.zig");
    _ = @import("store/compact_index.zig");
    _ = @import("store/cert_store.zig");
    _ = @import("store/gh_fetch.zig");
    _ = @import("tier0/tier0_tests.zig");
    _ = @import("fast/fast_tests.zig");
    _ = @import("x86_64_tests.zig");
    _ = @import("ir/verify_packet.zig");
    _ = @import("main.zig");
    _ = @import("store/bundle.zig");
    _ = @import("cli/deploy_cmd.zig");
    _ = @import("ir/verify_bundle.zig");
    _ = @import("codegen/pe_coff_tests.zig");
    _ = @import("lang/lang_tests.zig");
    _ = @import("cli/accel_wire.zig");
    _ = @import("cli/fix.zig");
    _ = @import("cli/repl_cmd.zig");
    _ = @import("know/mod.zig");
}
