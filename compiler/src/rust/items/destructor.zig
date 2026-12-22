//! A destructor runs for every value of its type, so a `Drop` impl covers the
//! whole type: E0120 (not a type of this crate), E0366 (some arguments only),
//! E0367 (asks for more than the type does).
const std = @import("std");
const query = @import("../types/query.zig");
const types = @import("../types/mod.zig");
const ty = @import("../types/ty.zig");
const Def = @import("../ids.zig").Def;
const propagate = @import("coherence.zig").propagate;

pub fn check(q: anytype, d: Def, i: *const query.Impl) query.Error!void {
    const code = refusal(q, d, i) catch |err| return propagate(q, d, err);
    if (code) |text| return q.fail(d, text);
}

fn refusal(q: anytype, d: Def, i: *const query.Impl) anyerror!?[]const u8 {
    if (q.types.tag(i.self) != .adt) return "E0120";
    const self = q.types.get(i.self).adt;
    if (self.def.crate != d.crate) return "E0120";
    const facts = try q.predicates(d);
    const written = q.types.items(self.args);
    if (written.len == 0 and facts.len == 0) return null;

    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    const a = arena.allocator();
    // The impl's parameters renamed to those of the type.
    const own = q.types.items(try q.identity(d));
    const names = try a.dupe(ty.Arg, own);
    const taken = try a.alloc(bool, own.len);
    @memset(taken, false);
    for (written, q.types.items(try q.identity(self.def))) |arg, name| {
        const at = for (own, 0..) |p, n| {
            if (p == arg) break n;
        } else return "E0366";
        if (taken[at]) return "E0366";
        taken[at] = true;
        names[at] = name;
    }
    if (facts.len == 0) return null;

    var local: ty.Types.Local = undefined;
    try local.init(a);
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    const args = try q.types.list(names);
    var table: types.infer.Table = .init(a, ts, d.owner());
    table.erased = true;
    var memo: types.solve.Cache = .{};
    const given = try q.predicates(self.def);
    const env = try a.alloc(ty.Arg, given.len);
    for (env, given) |*arg, fact| arg.* = .of(.ty, try types.fold.eraseFree(ts, fact));
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, &memo, try ts.list(env));
    for (facts) |fact| {
        if (@import("../types/outlives.zig").is(q.types, fact)) {
            const r = try @import("outlives.zig").follows(q, self.def, fact, args) orelse continue;
            if (r.state == .wrong) return "E0367";
            return error.GapDropOutlives;
        }
        var goal = ts.get(try types.fold.substEraseFree(ts, fact, args));
        // `[const]` is asked of a caller. The type has to say only that the trait holds.
        if (goal == .is_trait and goal.is_trait.constness == .maybe) goal.is_trait.constness = .not;
        switch ((try solver.prove(try ts.make(goal))).status) {
            .yes => {},
            .no => return "E0367",
            .ambiguous, .overflow => return error.GapDropBound,
        }
    }
    return null;
}
