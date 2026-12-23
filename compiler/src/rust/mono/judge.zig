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

pub fn judge(q: *DB.Worker, d: Def) Error!void {
    const kind = q.kind(d);
    const generic = kind != .enum_ and (try q.generics(d)).count() != 0;
    if (generic and kind != .anon_const) return;
    const queue = mono.Queue.evaluator(q) catch return error.OutOfMemory;
    // As for any constant: the evaluator of this thread keeps what it read before.
    if (q.reads) |r| r.open();
    defer if (q.reads) |r| r.touch(r.pooled());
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
    if (q.behind(err)) |f| return q.repeat(d, .{ .state = f.state, .reason = f.reason });
    if (kind == .static and err == error.ConstantCycle and q.kind(failure.at) == .static) {
        if (failure.at == d) return q.fail(d, "E0080 a static reads itself");
        // Each static of a cycle finds the one before it. The first of them tells.
        return if (d.raw() < failure.at.raw()) q.fail(d, "E0391 ConstantCycle");
    }
    // That one is judged itself.
    if (failure.at != d and failure.at != Def.none) switch (q.kind(failure.at)) {
        .const_, .static => if ((try q.generics(failure.at)).count() == 0) return,
        else => {},
    };
    const text = try refusals.words(q.a, err, failure.words);
    // A fault of the evaluator is a gap: it says nothing about the program.
    return q.report(d, if (refusals.program(err) == null) .gap else .wrong, text);
}

fn answered(q: *DB.Worker, queue: *mono.Queue, d: Def) Error!T {
    return switch (try queue.constant(d, .no_args)) {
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
    const highest: i128 = switch (repr) {
        .i8 => std.math.maxInt(i8),
        .u8 => std.math.maxInt(u8),
        .i16 => std.math.maxInt(i16),
        .u16 => std.math.maxInt(u16),
        .i32 => std.math.maxInt(i32),
        .u32 => std.math.maxInt(u32),
        .i64, .isize => std.math.maxInt(i64),
        .u64, .usize => std.math.maxInt(u64),
        else => std.math.maxInt(i128) - 1,
    };
    const seen = try q.a.alloc(i128, def.variants.len);
    defer q.a.free(seen);
    var next: i128 = 0;
    for (def.variants, seen) |variant, *out| {
        if (variant.discriminant == .explicit) {
            const value = try answered(q, queue, variant.discriminant.explicit);
            if (q.types.tag(value) != .ct_int) return q.gap(variant.discriminant.explicit, "GapExplicitDiscriminant");
            next = @import("../layout/query.zig").signedInteger(q.types.get(value).ct_int) catch |err| return q.failed(variant.discriminant.explicit, err);
        } else if (next > highest) return q.fail(variant.def, "E0370");
        out.* = next;
        next += 1;
    }
    std.mem.sort(i128, seen, {}, std.sort.asc(i128));
    for (seen[0..seen.len -| 1], seen[@min(1, seen.len)..]) |x, y| if (x == y) return q.fail(d, "E0081");
}
