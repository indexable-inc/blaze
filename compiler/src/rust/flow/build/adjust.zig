//! Keep a place through the dereference prefix. Materializing the receiver
//! before the borrow would move it before the remaining arguments run.
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const h = @import("../../body/hir.zig");
const ty = @import("../../types/ty.zig");
const typed = @import("../../body/typed.zig");
const fold = @import("../../types/fold.zig");

/// The place that `e` names, or a temporary with its value.
pub fn initial(s: anytype, e: h.Expr) anyerror!g.Place {
    const i = @backingInt(e);
    switch (s.h.exprs[i]) {
        .local, .field, .downcast, .index => return s.rawPlace(e),
        .path => if (s.t.resolution[i] == .local or static(s, e) != null) return s.rawPlace(e),
        .unary => |v| if (v.op == .deref) return s.rawPlace(e),
        else => {},
    }
    const o = s.h.expr_origins[i];
    const temp = if (s.facts.lasting.contains(e)) blk: {
        const l = try s.local(s.t.expr_ty[i], true, .empty, o);
        try s.emit(.{ .storage_live = l }, o);
        break :blk g.Place.of(l);
    } else try s.temp(s.t.expr_ty[i], o);
    try s.rawValue(e, temp);
    return temp;
}
pub fn static(s: anytype, e: h.Expr) ?@import("../../ids.zig").Def {
    const r = s.t.resolution[@backingInt(e)];
    return if (r == .item and s.facts.statics.contains(r.item.def)) r.item.def else null;
}
/// A static whose address is one constant. Each thread has its own copy of the others.
pub fn shared(s: anytype, e: h.Expr) ?@import("../../ids.zig").Def {
    const def = static(s, e) orelse return null;
    return if (s.facts.statics.get(def).?.thread) null else def;
}
pub fn address(s: anytype, e: h.Expr) anyerror!g.Place {
    const i = @backingInt(e);
    const o = s.h.expr_origins[i];
    const def = static(s, e) orelse return error.GapItemPlace;
    const info = s.facts.statics.get(def).?;
    if (info.thread) {
        // A reference, also to a `static mut`: borrows through a raw pointer could outlive the thread.
        const ref = try s.ts.make(.{ .ref = .{ .region = .re_erased, .ty = s.t.expr_ty[i], .mutability = info.mutability } });
        const tmp = try s.temp(ref, o);
        try s.assign(tmp, .{ .thread_local = def }, o);
        return s.project(tmp, .deref);
    }
    const ptr = try s.ts.make(.{ .ptr = .{ .ty = s.t.expr_ty[i], .mutability = info.mutability } });
    const tmp = try s.temp(ptr, o);
    try s.assign(tmp, .{ .use = .{ .constant = .{ .ty = ptr, .value = .{ .static = def } } } }, o);
    return s.project(tmp, .deref);
}
pub fn method(ts: ty.Types, q: anytype, mut: ty.Mutability) !@import("../../ids.zig").Def {
    const tr = (if (mut == .mut) q.lang(.deref_mut) else q.lang(.deref)) orelse return error.GapDerefTrait;
    var found: ?@import("../../ids.zig").Def = null;
    for ((try q.trait(tr)).items) |id| {
        if (q.kind(id) != .assoc_fn) continue;
        const sig = try q.signature(id);
        if (!sig.has_self or sig.is_async) continue;
        const terms = ts.items(ts.get(sig.sig).sig.tys);
        if (terms.len != 2) continue;
        const receiver = ts.get(terms[0].term());
        const result = ts.get(terms[1].term());
        if (receiver != .ref or result != .ref or receiver.ref.mutability != mut or result.ref.mutability != mut) continue;
        if (receiver.ref.region != result.ref.region or (try q.generics(id)).count() != 1) continue;
        if (found != null) return error.GapAmbiguousDerefMethod;
        found = id;
    }
    return found orelse error.GapDerefMethod;
}

fn dereference(s: anytype, p: g.Place, t: ty.Ty, adj: typed.Adjust, o: h.Origin) anyerror!g.Place {
    const mut = adj.kind.deref orelse return s.project(p, .deref);
    const def = s.facts.deref[@backingInt(mut)] orelse return error.GapDerefMethod;
    const callee = try s.ts.make(.{ .fn_def = .{ .def = def, .args = try s.ts.list(&.{.of(.ty, t)}) } });
    const receiver = try s.ts.make(.{ .ref = .{ .ty = t, .region = .re_erased, .mutability = mut } });
    const input = try s.temp(receiver, o);
    s.region += 1;
    try s.assign(input, .{ .ref = .{ .place = p, .region = @fromBackingInt(s.region), .kind = if (mut == .mut) .mutable else .shared } }, o);
    const output = try s.ts.make(.{ .ref = .{ .ty = adj.target, .region = .re_erased, .mutability = mut } });
    const dest = try s.temp(output, o);
    const at = @import("std").math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    try s.operands.append(s.a, try s.read(receiver, input));
    const next = try s.block();
    s.finish(.{ .call = .{
        .callee = .{ .constant = .{ .ty = callee, .value = .zero_sized } },
        .args = .{ .start = at, .len = 1 },
        .dest = dest,
        .target = next,
        .unwind = s.unwind(s.active.items.len),
    } }, o);
    s.start(next);
    return s.project(dest, .deref);
}

pub fn place(s: anytype, e: h.Expr, steps: []const typed.Adjust) anyerror!g.Place {
    var p = try initial(s, e);
    const i = @backingInt(e);
    var t = s.t.expr_ty[i];
    for (steps) |adj| {
        if (adj.kind != .deref) return error.GapAdjustedPlace;
        p = try dereference(s, p, t, adj, s.h.expr_origins[i]);
        t = adj.target;
    }
    return p;
}
pub fn apply(s: anytype, e: h.Expr, d: g.Place, steps: []const typed.Adjust) anyerror!void {
    return applyTo(s, e, try initial(s, e), d, steps);
}
/// `from` holds the value of `e` before its adjustments.
fn applyTo(s: anytype, e: h.Expr, from: g.Place, d: g.Place, steps: []const typed.Adjust) anyerror!void {
    const i = @backingInt(e);
    const o = s.h.expr_origins[i];
    var t = s.t.expr_ty[i];
    var p = from;
    for (steps, 0..) |adj, j| {
        if (adj.kind == .deref) {
            p = try dereference(s, p, t, adj, o);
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
            .union_widen => |def| {
                const args = try s.ts.list(&.{ .of(.ty, t), .of(.ty, adj.target) });
                const ft = try s.ts.make(.{ .fn_def = .{ .def = def, .args = args } });
                const at = @import("std").math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
                try s.operands.append(s.a, try s.read(t, p));
                const next = try s.block();
                s.finish(.{ .call = .{ .callee = .{ .constant = .{ .ty = ft, .value = .zero_sized } }, .args = .{ .start = at, .len = 1 }, .dest = dst, .target = next, .unwind = s.unwind(s.active.items.len) } }, o);
                s.start(next);
            },
            .never_to_any => return error.GapNeverAdjustment,
            .deref => unreachable,
            inline .reify_fn, .unsafe_fn, .closure_fn, .unsize, .mut_to_const_ptr, .array_to_ptr, .witness => |_, k| {
                const cast_kind: g.CastKind = switch (k) {
                    .reify_fn => .reify_fn,
                    .unsafe_fn => .unsafe_fn,
                    .closure_fn => .closure_fn,
                    .unsize => .unsize,
                    .witness => .witness,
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
    if (from == .adt and (to == .prim or to == .arbitrary_int)) {
        const tag = try s.temp(s.facts.tags.get(s.result(value)) orelse return error.GapPointerCast, o);
        const whole = try s.temp(s.result(value), o);
        try s.into(value, whole);
        try s.assign(tag, .{ .discriminant = whole }, o);
        return s.assign(d, .{ .cast = .{ .kind = .int_to_int, .ty = t, .value = .{ .copy = tag } } }, o);
    }
    // A coercion already made the value, so the cast changes no more than regions.
    if (try fold.erase(s.ts, s.result(value)) == try fold.erase(s.ts, t)) {
        // `r as &mut T` borrows from `r` again and does not move it.
        if (from == .ref and from.ref.mutability == .mut) return borrow(s, .{ .raw = false, .mutability = from.ref.mutability }, try s.project(try s.place(value), .deref), d, o);
        return s.assign(d, .{ .use = try s.operand(value) }, o);
    }
    const k: g.CastKind = if (to == .ptr) switch (from) {
        .ptr, .ref => .ptr_to_ptr,
        .fn_ptr => .fn_ptr_to_ptr,
        .prim, .arbitrary_int => .with_exposed_provenance,
        else => return error.GapPointerCast,
    } else if ((to == .prim or to == .arbitrary_int) and (from == .ptr or from == .fn_ptr)) .expose_address else blk: {
        if ((from != .prim and from != .arbitrary_int) or (to != .prim and to != .arbitrary_int)) return error.GapPointerCast;
        const ff = from == .prim and @backingInt(from.prim) >= @backingInt(ty.Prim.f16);
        const ft = to == .prim and @backingInt(to.prim) >= @backingInt(ty.Prim.f16);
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
    const first = s.active.items.len;
    try extend(s, e, 0);
    if (mark.* == first) mark.* = s.active.items.len;
    if (s.t.pat_mode[j] == .ref) {
        const p = try borrowed(s, e);
        if (s.active.items.len > mark.* and s.active.items[mark.*] == p.local) mark.* += 1;
        return s.read(s.result(e), p);
    }
    if (s.h.pats[j] != .bind) return @import("pattern.zig").scrutinee(s, e);
    if (s.h.exprs[i] == .borrow) {
        const b = s.h.exprs[i].borrow;
        if (shared(s, b.value) == null and !Promotions.eligible(s, b)) {
            const p = try borrowed(s, b.value);
            if (s.active.items.len > mark.* and s.active.items[mark.*] == p.local) mark.* += 1;
            const o = s.h.expr_origins[i];
            const d = try s.temp(s.t.expr_ty[i], o);
            try borrow(s, b, p, d, o);
            const steps = s.t.adjusts[s.t.adjust_at[i]..s.t.adjust_at[i + 1]];
            if (steps.len == 0) return s.read(s.result(e), d);
            const adjusted = try s.temp(s.result(e), o);
            try applyTo(s, e, d, adjusted, steps);
            return s.read(s.result(e), adjusted);
        }
    }
    return s.operand(e);
}

/// The initializer of a `super let`.
pub fn super(s: anytype, l: @FieldType(h.Stmt, "let")) ?h.Expr {
    const e = l.init.unwrap() orelse return null;
    return switch (s.h.exprs[@backingInt(e)]) {
        .use_temp => |v| v,
        else => null,
    };
}

/// Starts the `super let` bindings of a block ahead of the block, so that they
/// live as long as a temporary that holds its value.
pub fn outer(s: anytype, stmts: []const h.Stmt) !void {
    for (stmts) |st| if (st == .let and super(s, st.let) != null) {
        const p = st.let.pat;
        const pat = s.h.pats[@backingInt(p)];
        if (pat != .bind or pat.bind.sub != .none or st.let.else_ != .none) return error.GapSuperLet;
        // The enclosing `let` started them already.
        if (s.map[@backingInt(pat.bind.local)] == null) try s.declare(p, s.h.pat_origins[@backingInt(p)]);
    };
}

/// Where a borrowed temporary would live as long as the `let` does, so does a `super let`.
fn extend(s: anytype, e: h.Expr, depth: usize) anyerror!void {
    if (depth >= 128) return error.GapExpressionDepth;
    const list = switch (s.h.exprs[@backingInt(e)]) {
        .block => |b| {
            try outer(s, s.h.list(b.stmts));
            if (b.tail.unwrap()) |tail| try extend(s, tail, depth + 1);
            return;
        },
        .borrow => |b| return extend(s, b.value, depth + 1),
        .cast => |c| return extend(s, c.value, depth + 1),
        .array, .tuple => |r| s.h.list(r),
        .call => |c| if (s.t.resolution[@backingInt(c.callee)] == .item and s.facts.constructors.contains(s.t.resolution[@backingInt(c.callee)].item.def)) s.h.list(c.args) else return,
        .struct_ => |x| {
            for (s.h.list(x.fields)) |f| try extend(s, f.value, depth + 1);
            return;
        },
        .if_ => |x| {
            try extend(s, x.then, depth + 1);
            if (x.else_.unwrap()) |other| try extend(s, other, depth + 1);
            return;
        },
        else => return,
    };
    for (list) |x| try extend(s, x, depth + 1);
}

pub fn borrow(s: anytype, b: anytype, p: g.Place, d: g.Place, o: h.Origin) !void {
    if (b.raw) return s.assign(d, .{ .raw_ref = .{ .mutability = b.mutability, .place = p } }, o);
    s.region += 1;
    try s.assign(d, .{ .ref = .{ .kind = if (b.mutability == .mut) .mutable else .shared, .place = p, .region = @fromBackingInt(s.region) } }, o);
}

pub const Annotations = struct {
    types: @import("std").ArrayList(ty.Ty) = .empty,
    patterns: IdMap(h.Pat, u32) = .empty,
    casts: IdMap(h.Expr, u32) = .empty,
    written: @import("std").ArrayList(g.Written) = .empty,
    items: IdMap(h.Expr, g.WrittenRange) = .empty,

    pub fn collect(self: *Annotations, s: anytype) !void {
        for (s.t.annotations) |ann| {
            if (!s.ts.flags(ann.ty).has_region or unconstrained(s, ann)) continue;
            switch (ann.on) {
                .pat => |p| {
                    if (s.h.pats[@backingInt(p)] != .bind or s.t.pat_mode[@backingInt(p)] != .move) return error.GapPatternAnnotation;
                    try self.patterns.put(s.a, p, @intCast(self.types.items.len));
                    try self.types.append(s.a, ann.ty);
                },
                .expr => |e| {
                    if (s.h.exprs[@backingInt(e)] != .cast) return error.GapRegionAnnotation;
                    try self.casts.put(s.a, e, @intCast(self.types.items.len));
                    try self.types.append(s.a, ann.ty);
                },
                // What one path says is recorded together, unless a block among its arguments has paths.
                inline .args, .owner => |e, is| {
                    const slot = try self.items.getOrPut(s.a, e);
                    const end: u32 = @intCast(self.written.items.len);
                    if (!slot.found_existing) slot.value_ptr.* = .{ .start = end };
                    if (slot.value_ptr.start + slot.value_ptr.len != end) return error.GapRegionAnnotation;
                    slot.value_ptr.len += 1;
                    try self.written.append(s.a, .{ .ty = ann.ty, .is = switch (is) {
                        .args => .args,
                        .owner => .owner,
                        else => comptime unreachable,
                    } });
                },
            }
        }
    }

    pub fn of(self: *const Annotations, e: usize) g.WrittenRange {
        return self.items.get(@fromBackingInt(@as(u32, @intCast(e)))) orelse .{};
    }

    /// `None::<&'static T>` holds no reference, and a covariant `'static`
    /// argument fits every region: nothing is left to check.
    fn unconstrained(s: anytype, ann: anytype) bool {
        if (ann.on != .args) return false;
        const i = @backingInt(ann.on.args);
        const list = s.ts.items(ann.ty);
        if (list.len != 1) return false;
        const t = s.ts.get(list[0].term());
        if (t != .ref or t.ref.region != ty.Term.re_static or s.ts.flags(t.ref.ty).has_region) return false;
        if (s.h.exprs[i] != .path or s.t.resolution[i] != .item) return false;
        const ctor = s.facts.constructors.get(s.t.resolution[i].item.def) orelse return false;
        return ctor.count == 0 and ctor.bare;
    }
};

// The borrowed local belongs to the promoted allocation. Ending its storage
// on return would invalidate the address stored in the enclosing graph.
pub const Promotions = struct {
    const std = @import("std");
    entries: std.ArrayList(*g.Body) = .empty,

    fn eligible(s: anytype, b: anytype) bool {
        if (s.facts.promoted.contains(b.value)) return true;
        if (b.raw or b.mutability == .mut) return false;
        const i = @backingInt(b.value);
        return s.h.exprs[i] == .lit and s.t.adjust_at[i] == s.t.adjust_at[i + 1];
    }

    fn names(v: g.Rvalue) bool {
        return switch (v) {
            .aggregate => |x| x.kind == .adt and x.kind.adt.written.len != 0,
            inline .use, .repeat, .cast => |x| {
                const op: g.Operand = if (@TypeOf(x) == g.Operand) x else x.value;
                return op == .constant and op.constant.written.len != 0;
            },
            else => false,
        };
    }
    pub fn emit(self: *Promotions, s: anytype, b: anytype, t: ty.Ty, d: g.Place, o: h.Origin) !bool {
        if (!eligible(s, b)) return false;
        const pointee = s.t.expr_ty[@backingInt(b.value)];
        const p = g.Place.of(@fromBackingInt(1));
        // The value names no local, so the same tables build it in a body of its own.
        var made = std.meta.Child(@TypeOf(s)){ .facts = s.facts, .promotions = self.*, .a = s.a, .h = s.h, .t = s.t, .ts = s.ts, .overflow = s.overflow, .edition = s.edition, .annotations = s.annotations, .map = &.{}, .labels = &.{}, .depth = s.depth };
        _ = try made.block();
        _ = try made.local(t, true, .empty, o);
        _ = try made.local(pointee, false, .empty, s.h.expr_origins[@backingInt(b.value)]);
        try made.into(b.value, p);
        if (made.blocks.items.len != 1) return error.PromotedControlFlow;
        // Its regions are erased, so nothing would check a lifetime that the source names in it.
        for (made.operands.items) |x| if (x == .constant and x.constant.written.len != 0) return error.GapRegionAnnotation;
        for (made.statements.items) |x| switch (x) {
            .assign => |v| if (names(v.value)) return error.GapRegionAnnotation,
            .ascribe => return error.GapRegionAnnotation,
            else => {},
        };
        try made.assign(.of(.ret), .{ .ref = .{ .place = p, .region = .erased, .kind = if (b.mutability == .mut) .mutable else .shared } }, o);
        // Nothing here ends: a temporary may be what the value refers to.
        var n: u32 = 0;
        for (made.statements.items, made.origins.items) |x, at| if (x != .storage_live) {
            made.statements.items[n] = x;
            if (x == .assign and x.assign.value == .ref) made.statements.items[n].assign.value.ref.region = .erased;
            made.origins.items[n] = at;
            n += 1;
        };
        self.* = made.promotions;
        const body = try s.a.create(g.Body);
        body.* = .{ .phase = .lowered, .owner = s.h.owner, .args = 0, .locals = made.locals.items, .blocks = try s.a.dupe(g.BlockInfo, &.{.{ .origin = o, .statements = .{ .len = n }, .terminator = .return_ }}), .statements = made.statements.items[0..n], .statement_origins = made.origins.items[0..n], .projections = made.projections.items, .operands = made.operands.items, .targets = &.{}, .promoted = &.{}, .asms = &.{}, .annotations = &.{} };
        const index = std.math.cast(u32, self.entries.items.len) orelse return error.TooManyPromotions;
        try self.entries.append(s.a, body);
        try s.assign(d, .{ .use = .{ .constant = .{ .ty = t, .value = .{ .item = .{ .def = s.h.owner, .args = .no_args, .promoted = index } } } } }, o);
        return true;
    }

    /// Every promoted body can refer to every other one of the same owner.
    pub fn finish(self: *Promotions) ![]const *const g.Body {
        for (self.entries.items) |body| body.promoted = self.entries.items;
        for (self.entries.items) |body| try @import("../validate.zig").validate(body);
        return self.entries.items;
    }
};
