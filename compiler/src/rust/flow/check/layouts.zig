//! What the layout of a type refuses in a body that is generic: a reference that may be unaligned, and a `transmute`
//! whose two types may differ in size. Both rules are rustc's (`rustc_const_eval/src/util/alignment.rs` and `rustc_hir_typeck/src/intrinsicck.rs`),
//! so a layout that depends on a parameter refuses.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const types = @import("../../types/mod.zig");
const layout = @import("../../layout/mod.zig");
const recursion = @import("../../recursion.zig");
const g = @import("../graph.zig");
const intrinsic = @import("../../items/data.zig").intrinsic;
const Fault = @import("../fault.zig").Fault;
const T = ty.Term;
const ids = @import("../../ids.zig");

/// Record only facts that survive the local type arena. Failure of this
/// optional query must leave the original diagnostic intact.
pub fn copySize(a: std.mem.Allocator, ts: ty.Types, q: anytype, cache: *types.solve.Cache, owner: ids.Def, t: T) !?u64 {
    const tr = q.lang(.clone) orelse return null;
    const l = try Layouts(@TypeOf(q)).of(a, ts, q, cache, owner);
    if ((try l.solver.require(tr, t)).status != .yes) return null;
    return (try l.get(t) orelse return null).size;
}

pub fn check(a: std.mem.Allocator, ts: ty.Types, q: anytype, cache: *types.solve.Cache, b: *const g.Body) !?Fault {
    // Few bodies ask, and what answers them costs a look at every bound.
    var asked: ?*Layouts(@TypeOf(q)) = null;
    for (b.statements, b.statement_origins) |st, o| {
        if (st != .assign or st.assign.value != .ref) continue;
        const r = st.assign.value.ref;
        if (r.kind == .fake or r.place.path.len == 0) continue;
        const pack = try packing(ts, q, b, r.place) orelse continue;
        const l = asked orelse try Layouts(@TypeOf(q)).of(a, ts, q, cache, b.owner);
        asked = l;
        if (!try l.fits(try g.placeType(ts, b.locals, b.projections, r.place), pack)) {
            return .{ .code = .unaligned, .origin = o };
        }
    }
    for (b.blocks) |block| {
        const callee = switch (block.terminator) {
            inline .call, .tail_call => |x| x.callee,
            else => continue,
        };
        if (callee != .constant or ts.tag(callee.constant.ty) != .fn_def) continue;
        const f = ts.get(callee.constant.ty).fn_def;
        if (!intrinsic(q, f.def, "transmute")) continue;
        const args = ts.items(f.args);
        if (args.len != 2) return error.InvalidTransmute;
        const l = asked orelse try Layouts(@TypeOf(q)).of(a, ts, q, cache, b.owner);
        asked = l;
        if (!try l.same(args[0].term(), args[1].term())) return .{ .code = .sizes_differ, .origin = block.origin };
    }
    return null;
}

/// The least alignment that a type around the place promises for its fields, if one is packed.
fn packing(ts: ty.Types, q: anytype, b: *const g.Body, p: g.Place) !?u32 {
    var t = b.locals[@backingInt(p.local)].ty;
    var least: ?u32 = null;
    for (b.projection(p)) |step| {
        if (step == .deref) least = null else if (step == .field and ts.tag(t) == .adt) {
            if ((try q.adt(ts.field(t, .adt, .def))).repr.pack) |n| least = @min(least orelse n, n);
        }
        t = try g.stepType(ts, t, step);
    }
    return least;
}

fn Layouts(comptime Q: type) type {
    return struct {
        const S = @This();
        ts: ty.Types,
        q: Q,
        table: types.infer.Table,
        solver: types.solve.Solver(Q),
        of_type: layout.Cache(Q),

        fn of(a: std.mem.Allocator, global: ty.Types, q: Q, cache: *types.solve.Cache, owner: ids.Def) !*S {
            var ts = global;
            if (ts.local == null) {
                ts.local = try a.create(ty.Types.Local);
                try ts.local.?.init(a);
            }
            const s = try a.create(S);
            s.ts = ts;
            s.q = q;
            s.table = .init(a, ts, owner.owner());
            s.table.erased = true;
            var ignored: @import("../build/facts.zig").Facts = .{};
            s.solver = .init(
                q,
                &s.table,
                cache,
                try @import("../build/facts.zig").copyBounds(&ignored, a, ts, q, owner),
            );
            s.of_type = .{
                .arena = a,
                .types = ts,
                .items = q,
                .normalizer = .{ .context = s, .run = normal, .sized = sized },
            };
            return s;
        }

        fn normal(context: *anyopaque, t: T) anyerror!T {
            const s: *S = @ptrCast(@alignCast(context));
            var out = t;
            return if ((try s.solver.normalize(&out)).status == .yes) out else error.GapUnnormalizedAlias;
        }

        fn sized(context: *anyopaque, t: T) anyerror!bool {
            const s: *S = @ptrCast(@alignCast(context));
            return (try s.solver.require(s.q.lang(.sized) orelse return error.MissingSized, t)).status == .yes;
        }

        /// Null when it depends on a parameter.
        fn get(s: *S, t: T) !?*const layout.Layout {
            return s.of_type.get(t) catch |err| switch (err) {
                error.GapNonMonomorphicLayout,
                error.GapUnnormalizedAlias,
                error.GapUnknownMetadata,
                error.GapArrayLength,
                => null,
                else => err,
            };
        }

        fn fits(s: *S, t: T, pack: u32) !bool {
            const found = try s.get(t) orelse return false;
            return found.alignment <= pack and switch (found.metadata) {
                .none, .length => true,
                // Only the vtable knows.
                .vtable, .foreign => false,
            };
        }

        const Size = union(enum) {
            known: u64,
            /// A pointer whose metadata is that of `tail`.
            pointer: struct { tail: T, non_null: bool },
            open,
        };

        fn same(s: *S, from: T, into: T) !bool {
            const x = try normal(s, try types.fold.forCode(s.ts, from));
            const y = try normal(s, try types.fold.forCode(s.ts, into));
            if (x == y) return true;
            const n = try s.size(x);
            const m = try s.size(y);
            return switch (n) {
                .known => |k| m == .known and m.known == k,
                .pointer => |p| m == .pointer and m.pointer.tail == p.tail,
                .open => false,
            };
        }

        fn size(s: *S, t: T) anyerror!Size {
            if (try s.get(t)) |l| return .{ .known = l.size };
            switch (s.ts.get(t)) {
                .ref => |r| return .{ .pointer = .{ .tail = try s.tail(r.ty), .non_null = true } },
                .ptr => |p| return .{ .pointer = .{ .tail = try s.tail(p.ty), .non_null = false } },
                .pattern => |p| {
                    var out = try s.size(p.ty);
                    if (out == .pointer and p.kind == .non_null) out.pointer.non_null = true;
                    return out;
                },
                .adt => |x| {
                    const def = try s.q.adt(x.def);
                    if (def.kind == .union_ or def.variants.len == 0 or def.variants.len > 2) return .open;
                    const one = try s.only(def.variants[0].fields, x.args) orelse return .open;
                    if (def.variants.len == 1) return one;
                    const two = try s.only(def.variants[1].fields, x.args) orelse return .open;
                    // `None` is the null of the pointer in `Some`.
                    const some, const none = if (one == .pointer) .{ one, two } else .{ two, one };
                    if (some != .pointer or none != .known or !some.pointer.non_null) return .open;
                    return .{ .pointer = .{ .tail = some.pointer.tail, .non_null = false } };
                },
                else => return .open,
            }
        }

        /// The size of the only field that has one. Zero when none has; null when two have, or one that is no pointer.
        fn only(s: *S, fields: []const ids.Def, args: ty.List) !?Size {
            var out: Size = .{ .known = 0 };
            for (fields) |f| {
                const n = try s.size(try s.of_type.fieldType(f, args));
                if (n == .known and n.known == 0) continue;
                if (n != .pointer or out == .pointer) return null;
                out = n;
            }
            return out;
        }

        fn tail(s: *S, pointee: T) !T {
            var t = try normal(s, pointee);
            for (0..recursion.of(s.q) + 1) |_| {
                t = switch (s.ts.get(t)) {
                    .tuple => |x| last: {
                        const parts = s.ts.items(x.elems);
                        if (parts.len == 0) return t;
                        break :last parts[parts.len - 1].term();
                    },
                    .adt => |x| last: {
                        const def = try s.q.adt(x.def);
                        if (def.kind != .struct_ or def.variants[0].fields.len == 0) return t;
                        const fields = def.variants[0].fields;
                        break :last try s.of_type.fieldType(fields[fields.len - 1], x.args);
                    },
                    else => return t,
                };
            }
            return error.FoldOverflow;
        }
    };
}
