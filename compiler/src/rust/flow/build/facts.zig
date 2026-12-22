//! Resolve each concrete nominal type once, before emitting storage edges.
const std = @import("std");
const types = @import("../../types/mod.zig");
const ty = @import("../../types/ty.zig");
const typed = @import("../../body/typed.zig");
const hir = @import("../../body/hir.zig");
const ids = @import("../../ids.zig");
pub const Behavior = enum { copy, move, drop };
pub const Variant = struct { def: ids.Def, tag: ?ty.Ty, elems: ty.List };
pub const Facts = struct {
    field_index: std.AutoHashMapUnmanaged(struct { def: ids.Def, name: ids.Symbol }, u32) = .empty,
    variants: std.AutoHashMapUnmanaged(struct { t: ty.Ty, index: u32 }, Variant) = .empty,
    behavior: std.AutoHashMapUnmanaged(ty.Ty, Behavior) = .empty,
    statics: std.AutoHashMapUnmanaged(ids.Def, ty.Mutability) = .empty,
    constants: std.AutoHashMapUnmanaged(ids.Def, void) = .empty,
    floats: std.AutoHashMapUnmanaged(ids.Symbol, []const u8) = .empty,
    closures: std.AutoHashMapUnmanaged(ids.Def, usize) = .empty,
    missing_index: bool = false,

    // A body can mention types whose storage it never owns. Leave incomplete
    // queries absent so only a use that needs their behavior reports a gap.
    fn classify(f: *Facts, solver: anytype, v: ty.Ty, depth: usize) anyerror!?Behavior {
        if (f.behavior.get(v)) |mode| return mode;
        if (depth >= 64) return null;
        const ts = solver.ts;
        const mode: Behavior = switch (ts.get(v)) {
            .prim, .fn_def, .fn_ptr, .ptr => .copy,
            .ref => |r| if (r.mutability == .mut) .move else .copy,
            .tuple => |tuple| blk: {
                var result: Behavior = .copy;
                var complete = true;
                for (ts.items(tuple.elems)) |item| {
                    const field = try f.classify(solver, item.term(), depth + 1) orelse {
                        complete = false;
                        continue;
                    };
                    if (@backingInt(field) > @backingInt(result)) result = field;
                }
                if (!complete) return null;
                break :blk result;
            },
            .array => |array| blk: {
                const elem = try f.classify(solver, array.elem, depth + 1) orelse return null;
                if (elem != .drop) break :blk elem;
                const len = ts.get(array.len);
                if (len != .ct_int) return null;
                const n = len.ct_int;
                break :blk if (n.w0 | n.w1 | n.w2 | n.w3 == 0) .move else .drop;
            },
            .adt => blk: {
                if (f.missing_index) return null;
                const flags = ts.flags(v);
                if (flags.has_param or flags.has_alias or flags.has_infer or flags.has_placeholder or flags.has_err or flags.has_unevaluated) return null;
                const copy = solver.q.lang(.copy) orelse return null;
                if (solver.q.lang(.drop) == null) return null;
                const args = try ts.list(&.{.of(.ty, v)});
                if (try solver.selectImpl(copy, args) != null) break :blk .copy;
                break :blk if (try types.select.needsDrop(solver, v)) .drop else .move;
            },
            else => return null,
        };
        try f.behavior.put(solver.table.a, v, mode);
        return mode;
    }
};

pub fn collect(a: std.mem.Allocator, ts: ty.Types, q: anytype, h: *const hir.Body, t: *const typed.Typed, output: ty.Ty) !Facts {
    var facts: Facts = .{ .missing_index = !q.db.indexed };
    var table = types.infer.Table.init(a, ts);
    var cache: types.solve.Cache = .{};
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, &cache, .no_args);
    for ([_][]const ty.Ty{ &.{output}, t.local_ty, t.expr_ty, t.pat_ty }) |col| for (col) |v| {
        _ = try facts.classify(&solver, v, 0);
    };
    var tags: std.AutoHashMapUnmanaged(ty.Ty, ty.Ty) = .empty;
    for (t.pat_resolution, t.pat_ty) |res, value| {
        if (res != .variant) continue;
        const k = ts.get(value);
        if (k != .adt) return error.GapVariantType;
        const slot = try facts.variants.getOrPut(a, .{ .t = value, .index = res.variant });
        if (slot.found_existing) continue;
        const info = try q.adt(k.adt.def);
        if (info.kind == .union_ or res.variant >= info.variants.len) return error.GapVariantPattern;
        const tag = try tags.getOrPut(a, value);
        if (!tag.found_existing) {
            for (info.variants) |v| if (v.discriminant == .explicit) return error.GapExplicitDiscriminant;
            tag.value_ptr.* = .prim(info.repr.int orelse .isize);
        }
        const variant = info.variants[res.variant];
        const fields = variant.fields;
        if (variant.shape == .record) {
            for (fields, 0..) |field, index| try facts.field_index.put(a, .{ .def = variant.def, .name = q.name(field) }, @intCast(index));
        }
        const elems = try a.alloc(ty.Arg, fields.len);
        for (fields, elems) |field, *elem| {
            const ft = try types.fold.erase(ts, try types.fold.subst(ts, try q.typeOf(field), k.adt.args));
            _ = try facts.classify(&solver, ft, 0);
            elem.* = .of(.ty, ft);
        }
        slot.value_ptr.* = .{ .def = variant.def, .tag = if (info.kind == .enum_) tag.value_ptr.* else null, .elems = try ts.list(elems) };
    }
    for (t.adjusts) |adj| _ = try facts.classify(&solver, adj.target, 0);
    for (t.closures, 0..) |closure, index| {
        try facts.closures.put(a, closure.def, index);
        for (closure.captures) |capture| _ = try facts.classify(&solver, capture.ty, 0);
    }
    for (h.exprs) |node| if (node == .lit and node.lit == .float) {
        const sym = node.lit.float.text;
        const entry = try facts.floats.getOrPut(a, sym);
        if (!entry.found_existing) entry.value_ptr.* = q.text(sym);
    };
    for (t.resolution) |r| if (r == .item) switch (q.kind(r.item.def)) {
        .static => {
            if (q.attrs(r.item.def).len != 0) return error.GapStaticAttributes;
            const node = q.node(r.item.def);
            if (node != .item_static) return error.GapStaticOrigin;
            try facts.statics.put(a, r.item.def, if (node.item_static.flags.is_mut) .mut else .not);
        },
        .const_, .assoc_const => try facts.constants.put(a, r.item.def, {}),
        else => {},
    };
    return facts;
}
