pub const match = @import("match.zig");
pub const solve = @import("solve/root.zig");
pub const fold = @import("fold.zig");
pub const infer = @import("infer.zig");
pub const relate = @import("relate.zig");
pub const select = @import("select.zig");
pub const show = @import("show.zig");
pub const digest = @import("digest.zig");

test {
    _ = solve;
    _ = fold;
    _ = infer;
    _ = relate;
    _ = select;
    _ = show;
}
