//! Whether the value of a constant or static that names no parameter can be made at all. rustc evaluates each of
//! them, used or not.
const std = @import("std");
const mono = @import("mod.zig");
const DB = @import("../items/mod.zig").CrateDatabase;
const Error = @import("../types/query.zig").Error;
const State = @import("../state.zig").State;
const Def = @import("../ids.zig").Def;
const T = @import("../types/ty.zig").Term;
const refusals = @import("refusals.zig");
const math = std.math;

pub fn judge(q: *DB.Worker, d: Def) Error!void {
    const kind = q.kind(d);
    const generic = kind != .enum_ and (try q.generics(d)).count() != 0;
    if (generic and kind != .anon_const) return;
    const queue = mono.Queue.evaluator(q) catch return error.OutOfMemory;
    switch (kind) {
        .enum_ => return numbers(q, queue, d),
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

/// The numbers of the variants: each has one that fits, and no two have the same.
fn numbers(q: *DB.Worker, queue: *mono.Queue, d: Def) Error!void {
    const def = try q.adt(d);
    const repr = def.repr.int orelse .isize;
    const highest: i128 = switch (q.types.fixed(repr)) {
        .i8 => math.maxInt(i8),
        .u8 => math.maxInt(u8),
        .i16 => math.maxInt(i16),
        .u16 => math.maxInt(u16),
        .i32 => math.maxInt(i32),
        .u32 => math.maxInt(u32),
        .i64 => math.maxInt(i64),
        .u64 => math.maxInt(u64),
        else => math.maxInt(i128) - 1,
    };
    const seen = try q.a.alloc(i128, def.variants.len);
    defer q.a.free(seen);
    var next: i128 = 0;
    for (def.variants, seen) |variant, *out| {
        if (variant.discriminant == .explicit) {
            const value = try answered(q, queue, variant.discriminant.explicit);
            if (q.types.tag(value) != .ct_int) return q.gap(variant.discriminant.explicit, "GapExplicitDiscriminant");
            next = @import("../layout/query.zig").signedInteger(q.types, q.types.get(value).ct_int) catch |err|
                return q.failed(variant.discriminant.explicit, err);
        } else if (next > highest) return q.fail(variant.def, "E0370");
        out.* = next;
        next += 1;
    }
    std.mem.sort(i128, seen, {}, std.sort.asc(i128));
    for (seen[0..seen.len -| 1], seen[@min(1, seen.len)..]) |x, y| if (x == y) return q.fail(d, "E0081");
}
