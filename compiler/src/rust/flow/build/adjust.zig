//! Keep a place through the dereference prefix. Materializing the receiver
//! before the borrow would move it before the remaining arguments run.
const g = @import("../graph.zig");
const h = @import("../../body/hir.zig");
const ty = @import("../../types/ty.zig");
const typed = @import("../../body/typed.zig");

fn initial(s: anytype, e: h.Expr) anyerror!g.Place {
    const i = @backingInt(e);
    switch (s.h.exprs[i]) {
        .local, .field, .index => return s.rawPlace(e),
        .path => if (s.t.resolution[i] == .local or static(s, e) != null) return s.rawPlace(e),
        .unary => |v| if (v.op == .deref) return s.rawPlace(e),
        else => {},
    }
    const temp = try s.temp(s.t.expr_ty[i], s.h.expr_origins[i]);
    try s.rawValue(e, temp);
    return temp;
}
pub fn static(s: anytype, e: h.Expr) ?@import("../../ids.zig").Def {
    const r = s.t.resolution[@backingInt(e)];
    return if (r == .item and s.facts.statics.contains(r.item.def)) r.item.def else null;
}
pub fn address(s: anytype, e: h.Expr) anyerror!g.Place {
    const i = @backingInt(e);
    const o = s.h.expr_origins[i];
    const def = static(s, e) orelse return error.GapItemPlace;
    const ptr = try s.ts.make(.{ .ptr = .{ .ty = s.t.expr_ty[i], .mutability = s.facts.statics.get(def).? } });
    const tmp = try s.temp(ptr, o);
    try s.assign(tmp, .{ .use = .{ .constant = .{ .ty = ptr, .value = .{ .static = def } } } }, o);
    return s.project(tmp, .deref);
}
pub fn place(s: anytype, e: h.Expr, steps: []const typed.Adjust) anyerror!g.Place {
    var p = try initial(s, e);
    for (steps) |adj| {
        if (adj.kind != .deref) return error.GapAdjustedPlace;
        if (adj.kind.deref != null) return error.GapOverloadedDeref;
        p = try s.project(p, .deref);
    }
    return p;
}
pub fn apply(s: anytype, e: h.Expr, d: g.Place, steps: []const typed.Adjust) anyerror!void {
    const i = @backingInt(e);
    const o = s.h.expr_origins[i];
    var t = s.t.expr_ty[i];
    var p = try initial(s, e);
    for (steps, 0..) |adj, j| {
        if (adj.kind == .deref) {
            if (adj.kind.deref != null) return error.GapOverloadedDeref;
            p = try s.project(p, .deref);
            t = adj.target;
            continue;
        }
        const dst = if (j + 1 == steps.len) d else try s.temp(adj.target, o);
        switch (adj.kind) {
            .borrow => |b| {
                s.region += 1;
                try s.assign(dst, .{ .ref = .{ .place = p, .region = @fromBackingInt(s.region), .kind = if (b.two_phase) .two_phase else if (b.mutability == .mut) .mutable else .shared } }, o);
            },
            .borrow_raw => |mut| try s.assign(dst, .{ .raw_ref = .{ .mutability = mut, .place = p } }, o),
            .never_to_any => return error.GapNeverAdjustment,
            .deref => unreachable,
            inline .reify_fn, .unsafe_fn, .closure_fn, .unsize, .mut_to_const_ptr, .array_to_ptr => |_, k| {
                const cast_kind: g.CastKind = switch (k) {
                    .reify_fn => .reify_fn,
                    .unsafe_fn => .unsafe_fn,
                    .closure_fn => .closure_fn,
                    .unsize => .unsize,
                    .mut_to_const_ptr, .array_to_ptr => .ptr_to_ptr,
                    else => unreachable,
                };
                try s.assign(dst, .{ .cast = .{ .kind = cast_kind, .value = try s.read(t, p), .ty = adj.target } }, o);
            },
        }
        if (j + 1 == steps.len) return;
        p = dst;
        t = adj.target;
    }
    try s.assign(d, .{ .use = try s.read(t, p) }, o);
}

pub fn cast(s: anytype, value: h.Expr, d: g.Place, t: ty.Ty, o: h.Origin) anyerror!void {
    const from = s.ts.get(s.result(value));
    const to = s.ts.get(t);
    const k: g.CastKind = if (to == .ptr) switch (from) {
        .ptr, .ref => .ptr_to_ptr,
        .fn_ptr => .fn_ptr_to_ptr,
        .prim => .with_exposed_provenance,
        else => return error.GapPointerCast,
    } else if (to == .prim and (from == .ptr or from == .fn_ptr)) .expose_address else blk: {
        if (from != .prim or to != .prim) return error.GapPointerCast;
        const ff = @backingInt(from.prim) >= @backingInt(ty.Prim.f16);
        const ft = @backingInt(to.prim) >= @backingInt(ty.Prim.f16);
        break :blk if (ff) (if (ft) .float_to_float else .float_to_int) else if (ft) .int_to_float else .int_to_int;
    };
    try s.assign(d, .{ .cast = .{ .kind = k, .ty = t, .value = try s.operand(value) } }, o);
}

pub fn borrowed(s: anytype, e: h.Expr) anyerror!g.Place {
    const i = @backingInt(e);
    if (s.t.adjust_at[i] != s.t.adjust_at[i + 1]) return s.place(e);
    return initial(s, e);
}

// Allocate the extending temporary before evaluating its operands. This
// keeps those operands on the statement side of the cleanup boundary.
pub fn initializer(s: anytype, pat: h.Pat, e: h.Expr, mark: *usize) anyerror!g.Operand {
    const i = @backingInt(e);
    const j = @backingInt(pat);
    if (s.t.pat_mode[j] == .ref) {
        const p = try borrowed(s, e);
        if (s.active.items.len > mark.* and s.active.items[mark.*] == p.local) mark.* += 1;
        return s.read(s.result(e), p);
    }
    if (s.h.pats[j] != .bind) return @import("pattern.zig").scrutinee(s, e);
    if (s.h.exprs[i] == .borrow and s.t.adjust_at[i] == s.t.adjust_at[i + 1]) {
        const b = s.h.exprs[i].borrow;
        if (static(s, b.value) == null) {
            const p = try borrowed(s, b.value);
            if (s.active.items.len > mark.* and s.active.items[mark.*] == p.local) mark.* += 1;
            const o = s.h.expr_origins[i];
            const d = try s.temp(s.result(e), o);
            try borrow(s, b, p, d, o);
            return s.read(s.result(e), d);
        }
    }
    return s.operand(e);
}

pub fn borrow(s: anytype, b: anytype, p: g.Place, d: g.Place, o: h.Origin) !void {
    if (b.raw) return s.assign(d, .{ .raw_ref = .{ .mutability = b.mutability, .place = p } }, o);
    s.region += 1;
    try s.assign(d, .{ .ref = .{ .kind = if (b.mutability == .mut) .mutable else .shared, .place = p, .region = @fromBackingInt(s.region) } }, o);
}

pub const Annotations = struct {
    types: @import("std").ArrayList(ty.Ty) = .empty,
    patterns: @import("std").AutoHashMapUnmanaged(h.Pat, u32) = .empty,

    pub fn collect(self: *Annotations, s: anytype) !void {
        for (s.t.annotations) |ann| {
            if (!s.ts.flags(ann.ty).has_region) continue;
            if (s.t.closures.len != 0 or ann.on != .pat) return error.GapRegionAnnotation;
            const t = s.ts.get(ann.ty);
            if (t != .ref or s.ts.flags(t.ref.ty).has_region) return error.GapNestedAnnotation;
            const p = ann.on.pat;
            if (s.h.pats[@backingInt(p)] != .bind or s.t.pat_mode[@backingInt(p)] != .move) return error.GapPatternAnnotation;
            try self.patterns.put(s.a, p, @intCast(self.types.items.len));
            try self.types.append(s.a, ann.ty);
        }
    }
};
