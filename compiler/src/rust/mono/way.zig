//! Which instance a message is about, and one chain of calls from the start of the program to it. A generic function
//! fails for some of its types only, so its name and place alone do not say what to repair.
const std = @import("std");
const ty = @import("../types/ty.zig");
const Def = @import("../ids.zig").Def;
const label = @import("effects/mod.zig").label;
const typeName = @import("intrinsics.zig").typeName;

pub const Way = struct {
    /// The function with its arguments.
    instance: []const u8 = "",
    /// Who called it first, who called that one, and so on.
    callers: []const Caller = &.{},

    pub const Caller = struct { name: []const u8, def: Def };
};

/// For job `i`.
pub fn of(queue: anytype, i: usize) !Way {
    const jobs = queue.jobs.items;
    var callers: std.ArrayList(Way.Caller) = .empty;
    var at = i;
    while (jobs[at].parent != at) {
        at = jobs[at].parent;
        const key = jobs[at].key;
        try callers.append(queue.a, .{ .name = try name(queue, key), .def = queue.ts.get(key).fn_def.def });
    }
    return .{ .instance = try queue.a.dupe(u8, try typeName(queue, jobs[i].key)), .callers = callers.items };
}

fn name(queue: anytype, key: ty.Ty) ![]const u8 {
    const f = queue.ts.get(key).fn_def;
    // A drop is told by what it drops.
    if (!f.def.isMade() and queue.q.langOf(f.def) == .drop_glue) {
        for (queue.ts.items(f.args)) |x| {
            if (x.sort == .ty) {
                return std.fmt.allocPrint(queue.a, "<drop of {s}>", .{try typeName(queue, x.term())});
            }
        }
    }
    return label(queue, f.def);
}
