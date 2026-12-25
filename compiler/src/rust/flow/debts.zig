//! What the type checker left for flow to check, matched against what the constraints checked.
//! Both sides are erased. They can differ in which projections already have their values.
const std = @import("std");
const types = @import("../types/mod.zig");
const query = @import("../types/query.zig");
const outlives = @import("../types/outlives.zig");
const constrain = @import("check/constrain.zig");
const facts = @import("build/facts.zig");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const Debt = constrain.Debt;
const Paid = constrain.Paid;

pub fn Debts(comptime Q: type) type {
    return struct {
        a: std.mem.Allocator,
        ts: ty.Types,
        q: Q,
        cache: *types.solve.Cache,
        paid: *const Paid,
        /// Not an instance, whose generic body already answered for what its projections rest on.
        generic: bool,
        owner: ids.Def,
        env: ?ty.List = null,
        /// `paid` with every projection replaced by its value. Built when a debt first needs it.
        valued: ?Paid = null,
        seen: Paid = .empty,
        const S = @This();

        pub fn settled(s: *S, debt: Debt) anyerror!bool {
            if (s.paid.contains(debt)) return true;
            // No lifetime of the body is in it, so the types already said all.
            if (debt.need == .goal) {
                const f = s.ts.flags(debt.need.goal);
                if (!f.has_param and !f.has_alias and !f.has_infer and !outlives.mentions(s.ts, debt.need.goal)) {
                    return true;
                }
            }
            // One that is met again rests on itself; the first meeting answers for it.
            if ((try s.seen.getOrPut(s.a, debt)).found_existing) return true;
            var table = types.infer.Table.init(s.a, s.ts, s.owner.owner());
            const value = try s.normalize(&table, debt) orelse return false;
            // What the values rest on is ignored by the solver, so it is owed too.
            if (s.generic) {
                for (table.owed.items) |x| {
                    const inner: Debt = if (x.need == .goal)
                        .{
                            .def = .none,
                            .need = .{ .goal = try outlives.key(s.ts, try table.resolve(x.need.goal)) },
                            .args = .no_args,
                        }
                    else
                        .{
                            .def = x.def,
                            .need = x.need,
                            .args = try query.front(
                                s.q,
                                s.ts,
                                x.def,
                                try types.fold.erase(s.ts, try table.resolve(x.args)),
                            ),
                        };
                    if (!try s.settled(inner)) return false;
                }
            }
            if (s.paid.contains(value)) return true;
            if (s.valued == null) {
                s.valued = .empty;
                var it = s.paid.keyIterator();
                while (it.next()) |x| {
                    var fresh = types.infer.Table.init(s.a, s.ts, s.owner.owner());
                    if (try s.normalize(&fresh, x.*)) |v| try s.valued.?.put(s.a, v, {});
                }
            }
            return s.valued.?.contains(value);
        }

        fn normalize(s: *S, table: *types.infer.Table, debt: Debt) !?Debt {
            if (s.env == null) {
                var ignored: facts.Facts = .{};
                s.env = if (s.generic) try facts.copyBounds(&ignored, s.a, s.ts, s.q, s.owner) else .no_args;
            }
            table.erased = true;
            var solver = types.solve.Solver(Q).init(s.q, table, s.cache, s.env.?);
            var out = debt;
            const r = try solver.normalize(if (out.need == .goal) &out.need.goal else &out.args);
            return if (r.status == .yes) out else null;
        }
    };
}
