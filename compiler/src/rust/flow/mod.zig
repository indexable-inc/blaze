const std = @import("std");
const hir = @import("../body/hir.zig");
const typed = @import("../body/typed.zig");
const ty = @import("../types/ty.zig");
const ids = @import("../ids.zig");
const g = @import("graph.zig");
pub const build = @import("build/mod.zig").build;
pub const validate = @import("validate.zig").validate;
pub const Fault = @import("fault.zig").Fault;
pub const Result = union(enum) { body: g.Body, fault: Fault };

pub fn run(a: std.mem.Allocator, ts: ty.Types, h: *const hir.Body, t: *const typed.Typed, output: ty.Ty, edition: ids.Edition, overflow: bool) !Result {
    const b = try build(a, ts, h, t, output, edition, overflow);
    try validate(&b);
    if (try @import("check/init.zig").check(a, &b)) |f| return .{ .fault = f };
    if (try @import("check/borrow.zig").check(a, &b)) |f| return .{ .fault = f };
    const body = try @import("drops/mod.zig").elaborate(a, ts, &b);
    try validate(&body);
    return .{ .body = body };
}
test {
    _ = @import("test.zig");
}
