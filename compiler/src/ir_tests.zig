//! The tests of the optimizer, apart from all that uses it. `lists.zig` writes this list.
comptime {
    _ = @import("ir/opt.zig");
    _ = @import("ir/opt/autovec.zig");
    _ = @import("ir/opt/call_graph.zig");
    _ = @import("ir/opt/dse.zig");
    _ = @import("ir/opt/facts.zig");
    _ = @import("ir/opt/fast_math.zig");
    _ = @import("ir/opt/flow.zig");
    _ = @import("ir/opt/inliner.zig");
    _ = @import("ir/opt/licm.zig");
    _ = @import("ir/opt/loops.zig");
    _ = @import("ir/opt/mem2reg.zig");
    _ = @import("ir/opt/periodic.zig");
    _ = @import("ir/opt/peval.zig");
    _ = @import("ir/opt/profile.zig");
    _ = @import("ir/opt/reductions.zig");
    _ = @import("ir/opt/rewrite.zig");
    _ = @import("ir/opt/rules.zig");
    _ = @import("ir/opt/scalar.zig");
    _ = @import("ir/opt/scev.zig");
    _ = @import("ir/opt/sink.zig");
    _ = @import("ir/opt/specialize.zig");
    _ = @import("ir/opt/sroa.zig");
    _ = @import("ir/opt/tests.zig");
    _ = @import("ir/opt/tests/control_flow.zig");
    _ = @import("ir/opt/tests/flow.zig");
    _ = @import("ir/opt/tests/memory.zig");
    _ = @import("ir/opt/tests/random.zig");
    _ = @import("ir/ssa/jobs.zig");
    _ = @import("ir/ssa/order.zig");
    _ = @import("ir/ssa/placement.zig");
    _ = @import("ir/ssa/random.zig");
    _ = @import("ir/ssa/remap.zig");
    _ = @import("ir/ssa/validate.zig");
}
