//! A pointer to `S<[u8; 4]>` converts to one to `S<[u8]>`, so both keep the last field last. Only the
//! declaration can say so: `S<[u8; 4]>` alone looks like any other struct.
const std = @import("std");
const query = @import("../types/query.zig");
const types = @import("../types/mod.zig");
const ty = @import("../types/ty.zig");
const Def = @import("../ids.zig").Def;
const propagate = @import("coherence.zig").propagate;

/// Whether some arguments leave the last field of this struct without a known size.
pub fn unsizedTail(q: anytype, d: Def) query.Error!bool {
    return open(q, d) catch |err| return propagate(q, d, err);
}

fn open(q: anytype, d: Def) anyerror!bool {
    const def = try q.adt(d);
    if (def.kind != .struct_ or def.variants.len != 1) return false;
    const fields = def.variants[0].fields;
    if (fields.len == 0) return false;
    const last = try q.typeOf(fields[fields.len - 1]);
    switch (q.types.tag(last)) {
        .prim => return last == ty.Ty.prim(.str),
        .ref, .ptr, .array, .fn_ptr, .fn_def, .closure, .coroutine, .coroutine_closure, .arbitrary_int => return false,
        else => {},
    }
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    const a = arena.allocator();
    var local: ty.Types.Local = undefined;
    try local.init(a);
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    var table: types.infer.Table = .init(a, ts, d.owner());
    table.erased = true;
    var memo: types.solve.Cache = .{};
    const facts = try q.predicates(d);
    const env = try a.alloc(ty.Arg, facts.len);
    for (env, facts) |*arg, fact| arg.* = .of(.ty, try types.fold.eraseFree(ts, fact));
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, &memo, try ts.list(env));
    const sized = q.lang(.sized) orelse return error.MissingSized;
    return switch ((try solver.require(sized, try types.fold.eraseFree(ts, last))).status) {
        .yes => false,
        .no => true,
        .ambiguous, .overflow => error.GapTailSize,
    };
}
