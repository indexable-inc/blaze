//! Whether the value of a constant or static that names no parameter can be made at all. rustc evaluates each of
//! them, used or not.
const std = @import("std");
const mono = @import("mod.zig");
const DB = @import("../items/mod.zig").CrateDatabase;
const query = @import("../types/query.zig");
const Error = query.Error;
const State = @import("../state.zig").State;
const Def = @import("../ids.zig").Def;
const T = @import("../types/ty.zig").Term;
const refusals = @import("refusals.zig");
const discriminants = @import("../items/discriminants.zig");
const Prim = @import("../types/ty.zig").Prim;

pub fn judge(q: *DB.Worker, d: Def) Error!void {
    const kind = q.kind(d);
    const generic = kind != .enum_ and (try q.generics(d)).count() != 0;
    if (generic and kind != .anon_const) return;
    const queue = mono.Queue.evaluator(q) catch return error.OutOfMemory;
    switch (kind) {
        .enum_ => return discriminants.count(q, d, try q.adt(d), Evaluated{ .q = q, .queue = queue }),
        .anon_const => {
            if (!generic) {
                _ = try answered(q, queue, d);
                return;
            }
            // Parameters are in scope, and most such constants name none.
            switch (try @import("../types/solve/constant.zig").written(q, d)) {
                .value, .open => {},
                .cycle => return q.fail(d, "E0391 ConstantCycle"),
                .fault => |f| return q.repeat(d, f),
            }
            return;
        },
        else => {},
    }
    const failure = (try queue.trial(d)) orelse return;
    const err = failure.err;
    if (err == error.OutOfMemory) return error.OutOfMemory;
    if (kind == .static and err == error.ConstantCycle and q.kind(failure.at) == .static) {
        if (failure.at == d) return q.fail(d, "E0080 a static reads itself");
        // Each static of a cycle finds the one before it. The first of them tells.
        if (d.raw() < failure.at.raw()) return q.fail(d, "E0391 ConstantCycle");
        // A move can change which static comes first. Recheck even the members that report nothing.
        if (q.reads) |r| r.touch(.faulty);
        return;
    }
    // Standalone constants get their own diagnostic. Associated constants are judged only at use.
    var at = failure.at;
    if (at != d and
        at != Def.none and
        (q.kind(at) == .const_ or q.kind(at) == .static) and
        (try q.generics(at)).count() == 0)
    {
        return;
    }
    if (at == d or at == Def.none) {
        if (failure.query) |f| at = f.def;
    }
    while (at != Def.none and q.kind(at) == .anon_const) at = q.parent(at) orelse Def.none;
    const reason = if (failure.query) |f| q.text(f.reason) else try refusals.words(q.a, err, failure.words);
    const state: State = if (failure.query) |f| f.state else if (refusals.program(err) == null) .gap else .wrong;
    if (at != Def.none and at != d and q.name(at) != .empty)
        return q.report(
            d,
            state,
            try std.fmt.allocPrint(q.a, "{s} while evaluating `{s}`", .{ reason, q.text(q.name(at)) }),
        );
    return q.report(d, state, reason);
}

fn answered(q: *DB.Worker, queue: *mono.Queue, d: Def) Error!T {
    return switch (try queue.constant(d, .no_args, null)) {
        .value => |t| t,
        .open => q.gap(d, "GapOpenInstance"),
        .cycle => q.fail(d, "E0391 ConstantCycle"),
        .fault => |f| q.repeat(d, f),
    };
}

/// The numbers of an enum's variants, for `discriminants.count`.
const Evaluated = struct {
    q: *DB.Worker,
    queue: *mono.Queue,

    pub fn value(x: Evaluated, v: query.Adt.Variant, _: Prim) Error!?T {
        return try answered(x.q, x.queue, v.discriminant.explicit);
    }
};
