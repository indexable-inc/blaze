//! Tests that need several parts, or a part above the one they are about. A test that needs its own part alone is beside it.
test {
    _ = @import("body/associated.zig");
    _ = @import("body/builtin.zig");
    _ = @import("body/calls.zig");
    _ = @import("body/integers.zig");
    _ = @import("body/opaque.zig");
    _ = @import("body/operator.zig");
    _ = @import("body/pattern.zig");
    _ = @import("body/source.zig");
    _ = @import("comptime.zig");
    _ = @import("convention.zig");
    _ = @import("effects.zig");
    _ = @import("flow.zig");
    _ = @import("flow/adjust.zig");
    _ = @import("flow/drops.zig");
    _ = @import("flow/facts.zig");
    _ = @import("flow/format.zig");
    _ = @import("flow/future.zig");
    _ = @import("flow/glue.zig");
    _ = @import("flow/pattern.zig");
    _ = @import("flow/unions.zig");
    _ = @import("host/source.zig");
    _ = @import("items/source.zig");
    _ = @import("items/written.zig");
    _ = @import("linear.zig");
    _ = @import("mono.zig");
    _ = @import("programs.zig");
    _ = @import("safe.zig");
    _ = @import("solve.zig");
    _ = @import("syntax/printer.zig");
    _ = @import("types/outlives.zig");
    _ = @import("types/solve_builtin.zig");
    _ = @import("types/solve_constant.zig");
    _ = @import("types/solve_root.zig");
    _ = @import("unions.zig");
    _ = @import("witness.zig");
}
