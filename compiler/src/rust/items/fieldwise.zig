//! Impls that promise something of every field. E0204: a value is copied bit by bit, so each is `Copy`, and one that
//! is a constant parameter is compared field by field, so each can be one.
//! E0184: and none may have a destructor.
//! E0367: a destructor that runs while compiling ends the fields there too, so each is `[const] Destruct`.
const std = @import("std");
const query = @import("../types/query.zig");
const types = @import("../types/mod.zig");
const ty = @import("../types/ty.zig");
const Def = @import("../ids.zig").Def;
const propagate = @import("coherence.zig").propagate;

const Item = enum { copy, drop, const_param_ty };

pub fn check(q: anytype, d: Def, i: *const query.Impl, comptime item: Item) query.Error!void {
    const need: Def = switch (item) {
        .copy, .const_param_ty => i.trait.?.def,
        .drop => if (i.trait.?.constness == .not) return else q.lang(.destruct) orelse return,
    };
    const fault = judge(q, d, i, need, item) catch |err| return propagate(q, d, err);
    if (fault) |f| return q.fail(f.at, f.code);
}

const Fault = struct { at: Def, code: []const u8 };

fn judge(q: anytype, d: Def, i: *const query.Impl, need: Def, item: Item) anyerror!?Fault {
    const constness: ty.Constness = if (item == .drop) .maybe else .not;
    const code = if (item == .drop) "E0367" else "E0204";
    if (q.types.tag(i.self) != .adt) return null;
    const self = q.types.get(i.self).adt;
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
    // The library's own impls need the feature too.
    const whole = q.langOf(need) == .const_param_ty and !try q.enables(d, "unsized_const_params");
    for ((try q.adt(self.def)).variants) |variant| {
        for (variant.fields) |f| {
            const t = try types.fold.substEraseFree(ts, try q.typeOf(f), self.args);
            if (whole and @import("wf.zig").unsizes(ts, t)) return .{ .at = f, .code = code };
            const goal = try ts.make(.{ .is_trait = .{
                .regions = 0,
                .trait = need,
                .args = try ts.list(&.{.of(.ty, t)}),
                .polarity = .positive,
                .constness = constness,
            } });
            table.owed.clearRetainingCapacity();
            switch ((try solver.prove(goal)).status) {
                // `impl Copy for F<'static>` is there for one lifetime. No impl gives `Destruct`.
                .yes => if (item != .drop) for (table.owed.items) |o| if (!o.open) {
                    const full = try types.fold.subst(q.types, try q.typeOf(f), self.args);
                    const lasts = try q.types.traitGoal(need, try q.types.list(&.{.of(.ty, full)}));
                    if (try @import("methods.zig").lasting(q, d, d, &.{lasts}) != null) {
                        return .{ .at = f, .code = code };
                    }
                    break;
                },
                .no => return .{ .at = f, .code = code },
                .ambiguous, .overflow => return error.GapFieldwiseImpl,
            }
        }
    }
    // A copy of a value with a destructor would run it twice.
    const drop = if (item == .copy) q.lang(.drop) orelse return null else return null;
    const args = try ts.list(&.{.of(.ty, try types.fold.eraseFree(ts, i.self))});
    return if (try solver.selectImpl(drop, args) != null) .{ .at = d, .code = "E0184" } else null;
}
