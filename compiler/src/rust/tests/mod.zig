//! Tests that need several parts, or a part above the one they are about. A test that needs its own part alone is beside it.
test {
    _ = @import("comptime.zig");
    _ = @import("effects.zig");
    _ = @import("flow.zig");
    _ = @import("linear.zig");
    _ = @import("mono.zig");
    _ = @import("programs.zig");
    _ = @import("safe.zig");
    _ = @import("solve.zig");
    _ = @import("unions.zig");
    _ = @import("witness.zig");
}
