//! An associated type can be seen by all who see its trait and the types that the impl is for, so its value and its
//! clauses name nothing that is more private (E0446). In every other place that is a lint.
const std = @import("std");
const query = @import("../types/query.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const IdMap = @import("../map.zig").Map;
const Visibility = @import("../names/defs.zig").Visibility;
const Def = @import("../ids.zig").Def;
const Term = ty.Term;

pub fn check(q: anytype, d: Def) !void {
    var w: Walk(@TypeOf(q)) = .{ .q = q, .local = d };
    defer for (&w.seen) |*seen| seen.deinit(q.types.allocator());
    const owned = switch (q.kind(d)) {
        .impl => owned: {
            const imp = try q.impl(d);
            const tr = imp.trait orelse return;
            for (imp.items) |item| {
                if (q.kind(item) == .assoc_type) break;
            } else return;
            w.narrow = true;
            try w.name(tr.def);
            _ = try w.visit(tr.args);
            w.narrow = false;
            w.seen[0].clearRetainingCapacity();
            break :owned imp.items;
        },
        .trait => owned: {
            w.least = q.column(d, .vis);
            break :owned (try q.trait(d)).items;
        },
        else => return,
    };
    for (owned) |item| {
        switch (q.kind(item)) {
            .assoc_type => {
                for (try q.predicates(item)) |p| _ = try w.visit(p);
                if (q.node(item).item_type.ty != .none) _ = try w.visit(try q.typeOf(item));
            },
            // `-> impl Tr` in a trait is an associated type without a name.
            .assoc_fn => if (q.kind(d) == .trait) {
                w.opaques = true;
                defer w.opaques = false;
                const tys = q.types.items(q.types.get((try q.signature(item)).sig).sig.tys);
                _ = try w.visit(tys[tys.len - 1].term());
            },
            else => {},
        }
        if (w.leaked) return q.fail(item, "E0446");
    }
}

fn Walk(comptime Q: type) type {
    return struct {
        const W = @This();
        q: Q,
        local: Def,
        /// What sees the associated type.
        least: Visibility = .public,
        /// Lowers `least` to what the walk finds, in place of comparing with it.
        narrow: bool = false,
        /// Only what bounds an opaque type counts.
        opaques: bool = false,
        leaked: bool = false,
        depth: u32 = 0,
        /// By `opaques`: a type can stand both inside of such bounds and outside.
        seen: [2]IdMap(Term, void) = @splat(.empty),

        fn wider(w: *W, a: Visibility, b: Visibility) !bool {
            return switch (a) {
                .public => true,
                .restricted => |module| switch (b) {
                    .public => false,
                    .restricted => |other| {
                        var at = other;
                        for (0..256) |_| {
                            if (at == module) return true;
                            at = w.q.parent(at) orelse return false;
                        }
                        return error.VisibilityDepth;
                    },
                },
            };
        }

        fn name(w: *W, d: Def) !void {
            if (w.opaques or d.crate != w.local.crate) return;
            const vis = w.q.column(d, .vis);
            if (try w.wider(vis, w.least)) return;
            if (w.narrow) w.least = vis else w.leaked = true;
        }

        pub fn visit(w: *W, t: Term) anyerror!Term {
            const ts = w.q.types;
            if (w.leaked or (try w.seen[@intFromBool(w.opaques)].getOrPut(ts.allocator(), t)).found_existing) return t;
            if (w.depth == ty.nesting_limit) return error.FoldOverflow;
            w.depth += 1;
            defer w.depth -= 1;
            switch (ts.get(t)) {
                inline .adt, .foreign, .fn_def => |x| try w.name(x.def),
                inline .each_field, .is_trait, .exists_trait, .exists_auto => |x| try w.name(x.trait),
                .alias => |x| switch (x.kind) {
                    .opaque_ => {
                        const saved = w.opaques;
                        defer w.opaques = saved;
                        w.opaques = false;
                        for (try w.q.itemBounds(x.def)) |p| _ = try w.visit(p);
                    },
                    // The types that an impl is for say nothing with the arguments of a projection.
                    .projection => if (w.narrow) return t else try w.name(w.q.parent(x.def) orelse return error.MissingProjectionParent),
                    .inherent, .free => {},
                },
                // Nobody sees the expression of a constant.
                .ct_unevaluated => return t,
                else => {},
            }
            return fold.mapChildren(ts, t, w);
        }
    };
}
