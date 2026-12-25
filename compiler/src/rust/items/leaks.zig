//! An associated type can be seen by all who see its trait and the types that the impl is for, so its value and its
//! clauses name nothing that is more private (E0446). A broader function declaration may be linted,
//! but using its signature outside the visibility of a named type is an error.
const std = @import("std");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const IdMap = @import("../map.zig").Map;
const Visibility = @import("../names/defs.zig").Visibility;
const Def = @import("../ids.zig").Def;
const Term = ty.Term;

/// Share the visited terms for one body. A signature can appear at many call sites.
pub fn atUse(scratch: std.mem.Allocator, q: anytype, from: Def) Walk(@TypeOf(q)) {
    return .{ .q = q, .local = from, .scratch = scratch, .use_site = true, .least = .{ .restricted = from } };
}

pub fn check(q: anytype, d: Def) !void {
    var w: Walk(@TypeOf(q)) = .{ .q = q, .local = d, .scratch = q.types.allocator() };
    defer w.deinit();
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
        if (w.leaked != null) return q.fail(item, "E0446");
    }
}

fn Walk(comptime Q: type) type {
    return struct {
        const W = @This();
        q: Q,
        local: Def,
        scratch: std.mem.Allocator,
        use_site: bool = false,
        /// What sees the associated type.
        least: Visibility = .public,
        /// Lowers `least` to what the walk finds, in place of comparing with it.
        narrow: bool = false,
        /// Only what bounds an opaque type counts.
        opaques: bool = false,
        leaked: ?Def = null,
        depth: u32 = 0,
        /// By `opaques`: a type can stand both inside of such bounds and outside.
        seen: [2]IdMap(Term, void) = @splat(.empty),

        pub fn deinit(w: *W) void {
            for (&w.seen) |*seen| seen.deinit(w.scratch);
        }

        /// The function's name may be visible by re-export. Its input and output
        /// types must themselves be accessible, even before the function is called.
        pub fn signature(w: *W, d: Def) !?Def {
            std.debug.assert(w.use_site);
            switch (w.q.kind(d)) {
                .fn_, .assoc_fn, .constructor => _ = try w.visit((try w.q.signature(d)).sig),
                else => return null,
            }
            return w.leaked;
        }

        fn wider(w: *W, a: Visibility, b: Visibility) !bool {
            return switch (a) {
                .public => true,
                .restricted => |module| switch (b) {
                    .public => false,
                    .restricted => |other| @import("../names/defs.zig").within(w.q, module, other),
                },
            };
        }

        fn name(w: *W, d: Def) !void {
            if (w.opaques or (!w.use_site and d.crate != w.local.crate)) return;
            const vis = w.q.column(d, .vis);
            if (try w.wider(vis, w.least)) return;
            if (w.narrow) w.least = vis else w.leaked = d;
        }

        pub fn visit(w: *W, t: Term) anyerror!Term {
            const ts = w.q.types;
            if (w.leaked != null or (try w.seen[@intFromBool(w.opaques)].getOrPut(w.scratch, t)).found_existing) {
                return t;
            }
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
                    .projection => if (w.narrow)
                        return t
                    else
                        try w.name(w.q.parent(x.def) orelse return error.MissingProjectionParent),
                    .free => if (w.use_site) {
                        _ = try w.visit(try w.q.typeOf(x.def));
                    },
                    .inherent => {},
                },
                // Nobody sees the expression of a constant.
                .ct_unevaluated => return t,
                else => {},
            }
            return fold.mapChildren(ts, t, w);
        }
    };
}
