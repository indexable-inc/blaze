//! Keep a place through the dereference prefix. Materializing the receiver
//! before the borrow would move it before the remaining arguments run.
const nesting = @import("../../nesting.zig");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const h = @import("../../body/hir.zig");
const ty = @import("../../types/ty.zig");
const typed = @import("../../body/typed.zig");
const fold = @import("../../types/fold.zig");

pub fn stepsOf(t: *const typed.Typed, e: h.Expr) []const typed.Adjust {
    const i = @backingInt(e);
    return t.adjusts[t.adjust_at[i]..t.adjust_at[i + 1]];
}

pub fn resultType(t: *const typed.Typed, e: h.Expr) ty.Ty {
    const steps = stepsOf(t, e);
    return if (steps.len == 0) t.expr_ty[@backingInt(e)] else steps[steps.len - 1].target;
}

/// The place that `e` names, or a temporary with its value.
pub fn initial(s: anytype, e: h.Expr) anyerror!g.Place {
    const i = @backingInt(e);
    if (named(s, e)) return s.rawPlace(e);
    if (try s.promotions.place(s, e)) |p| return p;
    const o = s.h.expr_origins[i];
    const temp = try kept(s, &s.extended, e, s.t.expr_ty[i]) orelse {
        const own = try s.unsettled(s.t.expr_ty[i], o);
        try s.rawValue(e, own);
        try s.settle(own.local, o);
        return own;
    };
    try s.rawValue(e, temp);
    return temp;
}

/// The temporary that a `let` started for `e`, or in a constant one that never ends.
fn kept(s: anytype, started: anytype, e: h.Expr, t: ty.Ty) !?g.Place {
    if (started.get(e)) |l| return .of(l);
    if (!s.facts.lasting.contains(e)) return null;
    const o = s.h.expr_origins[@backingInt(e)];
    const l = try s.local(t, true, .empty, o);
    try s.emit(.{ .storage_live = l }, o);
    return .of(l);
}

/// How many adjustments of `e` come up to the last that makes a new value. The rest go on from
/// that value's place.
fn makes(s: anytype, e: h.Expr) usize {
    const steps = stepsOf(s.t, e);
    var n = steps.len;
    while (n != 0 and steps[n - 1].kind == .deref) n -= 1;
    return n;
}

/// The expression names a place, so it needs no temporary.
pub fn named(s: anytype, e: h.Expr) bool {
    const i = @backingInt(e);
    return switch (s.h.exprs[i]) {
        .local, .field, .member, .downcast, .index => true,
        .path => s.t.resolution[i] == .local or static(s, e) != null,
        .unary => |v| v.op == .deref,
        else => false,
    };
}

pub fn static(s: anytype, e: h.Expr) ?@import("../../ids.zig").Def {
    const r = s.t.resolution[@backingInt(e)];
    return if (r == .item and s.facts.statics.contains(r.item.def)) r.item.def else null;
}

/// The static that `b` borrows, where its address is one constant that needs no check.
pub fn shared(s: anytype, b: @FieldType(h.Node, "borrow")) ?@import("../../ids.zig").Def {
    const def = static(s, b.value) orelse return null;
    const info = s.facts.statics.get(def).?;
    // Each thread has a copy of its own, at another address.
    if (info.thread) return null;
    // The access check has to see and refuse a borrow that could change what cannot change.
    if (b.mutability == .mut and info.mutability != .mut) return null;
    return def;
}

pub fn address(s: anytype, e: h.Expr) anyerror!g.Place {
    const i = @backingInt(e);
    const o = s.h.expr_origins[i];
    const def = static(s, e) orelse return error.GapItemPlace;
    const info = s.facts.statics.get(def).?;
    if (info.thread) {
        // A reference, also to a `static mut`: borrows through a raw pointer could outlive the thread.
        const ref = try s.ts.make(.{ .ref = .{
            .region = .re_erased,
            .ty = s.t.expr_ty[i],
            .mutability = info.mutability,
        } });
        const tmp = try s.temp(ref, o);
        try s.assign(tmp, .{ .thread_local = def }, o);
        return s.project(tmp, .deref);
    }
    const ptr = try s.ts.make(.{ .ptr = .{ .ty = s.t.expr_ty[i], .mutability = info.mutability } });
    const tmp = try s.temp(ptr, o);
    try s.assign(tmp, .{ .use = .{ .constant = .{ .ty = ptr, .value = .{ .static = def } } } }, o);
    return s.project(tmp, .deref);
}

fn dereference(s: anytype, p: g.Place, t: ty.Ty, adj: typed.Adjust, o: h.Origin) anyerror!g.Place {
    const mut = adj.kind.deref orelse return s.project(p, .deref);
    const def = s.facts.deref[@backingInt(mut)] orelse return error.GapDerefMethod;
    const callee = try s.ts.make(.{ .fn_def = .{ .def = def, .args = try s.ts.list(&.{.of(.ty, t)}) } });
    const receiver = try s.ts.make(.{ .ref = .{ .ty = t, .region = .re_erased, .mutability = mut } });
    const input = try s.temp(receiver, o);
    s.region += 1;
    try s.assign(
        input,
        .{ .ref = .{
            .place = p,
            .region = @fromBackingInt(s.region),
            .kind = if (mut == .mut) .mutable else .shared,
        } },
        o,
    );
    const output = try s.ts.make(.{ .ref = .{ .ty = adj.target, .region = .re_erased, .mutability = mut } });
    const dest = try s.temp(output, o);
    const at = @import("std").math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    try s.operands.append(s.a, try s.read(receiver, input));
    try s.invoke(.{ .constant = .{ .ty = callee, .value = .zero_sized } }, .{ .start = at, .len = 1 }, dest, o);
    return s.project(dest, .deref);
}

pub fn place(s: anytype, e: h.Expr, steps: []const typed.Adjust) anyerror!g.Place {
    const i = @backingInt(e);
    const n = makes(s, e);
    var t = if (n == 0) s.t.expr_ty[i] else steps[n - 1].target;
    var p = if (n == 0) try initial(s, e) else made: {
        const long = try kept(s, &s.coerced, e, t);
        const own = long orelse try s.temp(t, s.h.expr_origins[i]);
        try applyTo(s, e, try initial(s, e), own, steps[0..n]);
        if (long == null) try s.settle(own.local, s.h.expr_origins[i]);
        break :made own;
    };
    for (steps[n..]) |adj| {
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
                try s.assign(
                    dst,
                    .{ .ref = .{
                        .place = p,
                        .region = @fromBackingInt(s.region),
                        .kind = if (b.two_phase) .two_phase else if (b.mutability == .mut) .mutable else .shared,
                    } },
                    o,
                );
            },
            .borrow_raw => |mut| try s.assign(dst, .{ .raw_ref = .{ .mutability = mut, .place = p } }, o),
            .convert => |def| {
                const args = try s.ts.list(&.{ .of(.ty, t), .of(.ty, adj.target) });
                const ft = try s.ts.make(.{ .fn_def = .{ .def = def, .args = args } });
                const at = @import("std").math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
                try s.operands.append(s.a, try s.read(t, p));
                try s.invoke(.{ .constant = .{ .ty = ft, .value = .zero_sized } }, .{ .start = at, .len = 1 }, dst, o);
            },
            .never_to_any => return error.GapNeverAdjustment,
            .deref => unreachable,
            inline .reify_fn, .unsafe_fn, .closure_fn, .unsize, .mut_to_const_ptr => |_, k| {
                const cast_kind: g.CastKind = switch (k) {
                    .reify_fn => .reify_fn,
                    .unsafe_fn => .unsafe_fn,
                    .closure_fn => .closure_fn,
                    .unsize => .unsize,
                    .mut_to_const_ptr => .ptr_to_ptr,
                    else => unreachable,
                };
                try s.assign(
                    dst,
                    .{ .cast = .{
                        .kind = cast_kind,
                        .value = try s.read(t, p),
                        .ty = adj.target,
                        .coerced = k == .mut_to_const_ptr,
                    } },
                    o,
                );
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
        const int = s.facts.tags.get(s.result(value)) orelse return error.GapPointerCast;
        const tag = try s.temp(int, o);
        // In `enum E { A = 1, B = E::A as isize }` a value of `E` needs a layout, which needs the value of `B`.
        if (declared(s, value)) |ctor| {
            const start: g.Operand = if (ctor.value) |def|
                .{ .constant = .{ .ty = int, .value = .{ .item = .{ .def = def, .args = .no_args } } } }
            else
                try s.integer(int, 0);
            try s.assign(
                tag,
                if (ctor.after == 0)
                    .{ .use = start }
                else
                    .{ .binary = .{ .op = .add, .lhs = start, .rhs = try s.integer(int, ctor.after) } },
                o,
            );
            return s.assign(d, .{ .cast = .{ .kind = .int_to_int, .ty = t, .value = .{ .copy = tag } } }, o);
        }
        const whole = try s.temp(s.result(value), o);
        try s.into(value, whole);
        try s.assign(tag, .{ .discriminant = whole }, o);
        return s.assign(d, .{ .cast = .{ .kind = .int_to_int, .ty = t, .value = .{ .copy = tag } } }, o);
    }
    // A coercion already made the value, so the cast changes no more than regions.
    // From one raw pointer to another it is still a cast: the two lifetimes need not agree.
    // One that starts from a reference is a coercion too, or takes the array it leads to for its first element.
    const lent = s.ts.tag(s.t.expr_ty[@backingInt(value)]) == .ref;
    if ((lent or from != .ptr) and try fold.erase(s.ts, s.result(value)) == try fold.erase(s.ts, t)) {
        // `r as &mut T` borrows from `r` again and does not move it. An adjusted `r` is new already.
        if (makes(s, value) == 0 and from == .ref and from.ref.mutability == .mut) {
            return borrow(
                s,
                .{ .raw = false, .mutability = from.ref.mutability },
                try s.project(try s.place(value), .deref),
                d,
                o,
            );
        }
        return s.assign(d, .{ .use = try s.operand(value) }, o);
    }
    // Between two function pointers `as` only coerces, and the checker made the coercion. What can still tell them
    // apart is an alias that it did not rewrite, as `<i64 as BitOr>::Output` in the pointer that `i64::bitor` becomes.
    if (from == .fn_ptr and to == .fn_ptr) return s.assign(d, .{ .use = try s.operand(value) }, o);
    const k: g.CastKind = if (to == .ptr) switch (from) {
        .ptr, .ref => .ptr_to_ptr,
        .fn_ptr => .fn_ptr_to_ptr,
        .prim, .arbitrary_int => .with_exposed_provenance,
        else => return error.GapPointerCast,
    } else if ((to == .prim or to == .arbitrary_int) and (from == .ptr or from == .fn_ptr)) .expose_address else blk: {
        if ((from != .prim and from != .arbitrary_int) or (to != .prim and to != .arbitrary_int)) {
            return error.GapPointerCast;
        }
        const ff = from == .prim and @backingInt(from.prim) >= @backingInt(ty.Prim.f16);
        const ft = to == .prim and @backingInt(to.prim) >= @backingInt(ty.Prim.f16);
        break :blk if (ff) (if (ft) .float_to_float else .float_to_int) else if (ft) .int_to_float else .int_to_int;
    };
    try s.assign(
        d,
        .{ .cast = .{ .kind = k, .ty = t, .value = try s.operand(value), .coerced = lent and to == .ptr } },
        o,
    );
}

/// The variant that `e` names, where it is no more than that name.
fn declared(s: anytype, e: h.Expr) ?@import("facts.zig").Constructor {
    const i = @backingInt(e);
    if (s.h.exprs[i] != .path or s.t.resolution[i] != .item or s.t.adjust_at[i] != s.t.adjust_at[i + 1]) return null;
    return s.facts.constructors.get(s.t.resolution[i].item.def);
}

/// The base expression before projections, including overloaded ones
/// whose result place starts at a compiler-generated reference.
pub fn placeRoot(s: anytype, expr: h.Expr) !h.Origin {
    var e = expr;
    for (0..nesting.limit) |_| {
        const i = @backingInt(e);
        const node = s.h.exprs[i];
        if (node == .field) {
            e = node.field.value;
        } else if (node == .index) {
            e = node.index.value;
        } else if (node == .downcast) {
            e = node.downcast.value;
        } else if (node == .unary and node.unary.op == .deref) {
            e = node.unary.value;
        } else {
            return s.h.expr_origins[i];
        }
    }
    return error.GapExpressionDepth;
}

pub fn borrowed(s: anytype, e: h.Expr) anyerror!g.Place {
    const i = @backingInt(e);
    if (s.t.adjust_at[i] != s.t.adjust_at[i + 1]) return s.place(e);
    return initial(s, e);
}

/// Allocates the temporaries that live as long as the bindings before it evaluates anything, so
/// that every other one is on the statement's side of the cleanup boundary.
pub fn initializer(s: anytype, pat: h.Pat, e: h.Expr, mark: *usize) anyerror!g.Operand {
    try extends(s, pat, e);
    mark.* = s.active.items.len;
    return taken(s, pat, e);
}

/// What the pattern of a `let` takes.
pub fn taken(s: anytype, pat: h.Pat, e: h.Expr) anyerror!g.Operand {
    const j = @backingInt(pat);
    if (s.t.pat_mode[j] == .ref) return s.read(s.result(e), try borrowed(s, e));
    if (s.h.pats[j] != .bind or s.h.pats[j].bind.sub != .none) return @import("pattern.zig").scrutinee(s, e);
    const value = try s.operand(e);
    try s.gave(&.{value});
    return value;
}

/// Starts the temporaries that a `let` with this pattern gives the scope of its bindings.
pub fn extends(s: anytype, pat: h.Pat, e: h.Expr) !void {
    try extend(s, e, 0);
    if (try lends(s, pat, 0)) try hold(s, e, 0);
}

/// The pattern says `ref` itself. A binding that borrows by its default mode does not count.
fn lends(s: anytype, pat: h.Pat, depth: usize) anyerror!bool {
    if (depth >= nesting.limit) return error.GapPatternDepth;
    const list = switch (s.h.pats[@backingInt(pat)]) {
        .bind => |b| return b.mode.by_ref or if (b.sub.unwrap()) |sub| try lends(s, sub, depth + 1) else false,
        .struct_ => |x| {
            for (s.h.list(x.fields)) |f| if (try lends(s, f.pat, depth + 1)) return true;
            return false;
        },
        .tuple_struct => |x| x.elems,
        inline .tuple, .slice, .or_ => |x| x,
        .box => |x| return lends(s, x, depth + 1),
        else => return false,
    };
    for (s.h.list(list)) |x| if (try lends(s, x, depth + 1)) return true;
    return false;
}

/// Starts the temporary of each value that the place `e` is in, the innermost first: what
/// borrows from another ends before it.
fn hold(s: anytype, e: h.Expr, depth: usize) anyerror!void {
    if (depth >= nesting.limit) return error.GapExpressionDepth;
    const i = @backingInt(e);
    switch (s.h.exprs[i]) {
        inline .field, .index, .borrow => |x| try hold(s, x.value, depth + 1),
        .unary => |u| if (u.op == .deref) try hold(s, u.value, depth + 1),
        else => {},
    }
    const n = makes(s, e);
    if (!named(s, e) and !s.facts.promoted.base.contains(e) and !s.extended.contains(e))
        try s.extended.put(s.a, e, (try s.temp(s.t.expr_ty[i], s.h.expr_origins[i])).local);
    if (n != 0 and !s.coerced.contains(e))
        try s.coerced.put(
            s.a,
            e,
            (try s.temp(s.t.adjusts[s.t.adjust_at[i] + n - 1].target, s.h.expr_origins[i])).local,
        );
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
/// live as long as a temporary that holds its value. Those before any other `let` start where they
/// are written: what their initializers borrow is a temporary of the same scope, and ends after them.
pub fn outer(s: anytype, stmts: []const h.Stmt, ahead: bool) !void {
    var first = true;
    for (stmts) |st| {
        if (st == .let) {
            if (super(s, st.let) == null) {
                first = false;
                continue;
            }
            const p = st.let.pat;
            const pat = s.h.pats[@backingInt(p)];
            if (pat != .bind or pat.bind.sub != .none or st.let.else_ != .none) return error.GapSuperLet;
            // The enclosing `let` started them already.
            if (s.map.contains(pat.bind.local) or first and !ahead) continue;
            try s.declare(p, s.h.pat_origins[@backingInt(p)]);
            try extends(s, p, super(s, st.let).?);
        }
    }
}

/// Where a borrowed temporary would live as long as the `let` does, so does a `super let`.
fn extend(s: anytype, e: h.Expr, depth: usize) anyerror!void {
    if (depth >= nesting.limit) return error.GapExpressionDepth;
    const list = switch (s.h.exprs[@backingInt(e)]) {
        .block => |b| {
            try outer(s, s.h.list(b.stmts), true);
            if (b.tail.unwrap()) |tail| try extend(s, tail, depth + 1);
            return;
        },
        .borrow => |b| {
            if (shared(s, b) != null or @import("promote.zig").Promotions.eligible(s, b) != null) return;
            try extend(s, b.value, depth + 1);
            return hold(s, b.value, 0);
        },
        .cast => |c| return extend(s, c.value, depth + 1),
        // It borrows each argument, and holds what it made of them.
        .format => |f| {
            const plan = s.facts.formats.entries.get(@backingInt(e)) orelse return error.GapFormatFacts;
            if (plan.calls.len == 0) return;
            for (f.args) |x| {
                try extend(s, x, depth + 1);
                try hold(s, x, 0);
            }
            return s.arrays.put(s.a, e, (try s.temp(plan.array, s.h.expr_origins[@backingInt(e)])).local);
        },
        .array, .tuple => |r| s.h.list(r),
        .call => |c| if (s.t.resolution[@backingInt(c.callee)] == .item and
            s.facts.constructors.contains(s.t.resolution[@backingInt(c.callee)].item.def)) s.h.list(c.args) else return,
        .struct_ => |x| {
            for (s.h.list(x.fields)) |f| try extend(s, f.value, depth + 1);
            return;
        },
        .if_ => |x| {
            try extend(s, x.then, depth + 1);
            if (x.else_.unwrap()) |other| try extend(s, other, depth + 1);
            return;
        },
        .match => |m| {
            for (s.h.list(m.arms)) |arm| try extend(s, arm.body, depth + 1);
            return;
        },
        else => return,
    };
    for (list) |x| try extend(s, x, depth + 1);
}

pub fn borrow(s: anytype, b: anytype, p: g.Place, d: g.Place, o: h.Origin) !void {
    if (b.raw) return s.assign(d, .{ .raw_ref = .{ .mutability = b.mutability, .place = p } }, o);
    s.region += 1;
    try s.assign(
        d,
        .{ .ref = .{
            .kind = if (b.mutability == .mut) .mutable else .shared,
            .place = p,
            .region = @fromBackingInt(s.region),
        } },
        o,
    );
}

pub const Annotations = struct {
    types: @import("std").ArrayList(ty.Ty) = .empty,
    /// A binding of the whole value has the type on its local; any other pattern on the value that it takes apart.
    patterns: IdMap(h.Pat, u32) = .empty,
    /// The type of what a constructor pattern takes apart.
    constructors: IdMap(h.Pat, u32) = .empty,
    casts: IdMap(h.Expr, u32) = .empty,
    written: @import("std").ArrayList(g.Written) = .empty,
    items: IdMap(h.Expr, g.WrittenRange) = .empty,

    pub fn collect(
        self: *Annotations,
        a: @import("std").mem.Allocator,
        body: *const h.Body,
        t: *const typed.Typed,
    ) !void {
        for (t.annotations) |ann| {
            switch (ann.on) {
                .pat => |p| {
                    try self.patterns.put(a, p, @intCast(self.types.items.len));
                    try self.types.append(a, ann.ty);
                },
                .constructor => |p| {
                    try self.constructors.put(a, p, @intCast(self.types.items.len));
                    try self.types.append(a, ann.ty);
                },
                .expr => |e| {
                    // An offset is the same whatever the lifetimes are, and asks nothing of them.
                    if (body.exprs[@backingInt(e)] == .offset_of) continue;
                    if (body.exprs[@backingInt(e)] != .cast) return error.GapRegionAnnotation;
                    try self.casts.put(a, e, @intCast(self.types.items.len));
                    try self.types.append(a, ann.ty);
                },
                // What one path says is recorded together, unless a block among its arguments has paths.
                inline .args, .owner, .signature => |e, is| {
                    const slot = try self.items.getOrPut(a, e);
                    const end: u32 = @intCast(self.written.items.len);
                    if (!slot.found_existing) slot.value_ptr.* = .{ .start = end };
                    if (slot.value_ptr.start + slot.value_ptr.len != end) return error.GapRegionAnnotation;
                    slot.value_ptr.len += 1;
                    try self.written.append(a, .{ .ty = ann.ty, .is = switch (is) {
                        .args => .args,
                        .owner => .owner,
                        .signature => .signature,
                        else => comptime unreachable,
                    } });
                },
            }
        }
    }

    pub fn of(self: *const Annotations, e: usize) g.WrittenRange {
        return self.items.get(@fromBackingInt(@as(u32, @intCast(e)))) orelse .{};
    }
};
