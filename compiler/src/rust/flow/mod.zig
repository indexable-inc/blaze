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
    return lower(a, ts, &b);
}
pub fn runWithItems(a: std.mem.Allocator, ts: ty.Types, q: anytype, h: *const hir.Body, t: *const typed.Typed, output: ty.Ty, edition: ids.Edition, overflow: bool) !Result {
    const facts = try @import("build/facts.zig").collect(a, ts, q, t, output);
    const b = try @import("build/mod.zig").withFacts(a, ts, h, t, output, edition, overflow, facts);
    return lower(a, ts, &b);
}
pub fn lower(a: std.mem.Allocator, ts: ty.Types, b: *const g.Body) !Result {
    try validate(b);
    if (try @import("check/init.zig").check(a, b)) |f| return .{ .fault = f };
    for (b.statements, b.statement_origins) |st, o| {
        if (st != .assign or st.assign.place.path.len == 0) continue;
        const p = st.assign.place;
        var t = b.locals[@backingInt(p.local)].ty;
        for (b.projection(p)) |step| switch (step) {
            .deref => switch (ts.get(t)) {
                inline .ref, .ptr => |v| {
                    if (v.mutability == .not) return .{ .fault = .{ .origin = o, .code = .readonly } };
                    t = v.ty;
                },
                else => return error.GapDerefWrite,
            },
            .field => |f| t = f.ty,
            .index => switch (ts.get(t)) {
                inline .array, .slice => |v| t = v.elem,
                else => return error.GapIndexWrite,
            },
            .constant_index, .subslice, .downcast => return error.GapProjectedWrite,
        };
    }
    if (try @import("check/borrow.zig").check(a, b)) |f| return .{ .fault = f };
    const body = try @import("drops/mod.zig").elaborate(a, ts, b);
    try validate(&body);
    return .{ .body = body };
}
test {
    _ = @import("test.zig");
}
