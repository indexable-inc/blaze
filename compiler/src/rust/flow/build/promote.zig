//! Which temporaries become constants of the body that borrows them, and the bodies that make their
//! values. The rule is the one of rustc's `promote_consts`, asked of expressions: the value names
//! nothing around it, making it cannot fail, it owes no drop and no shared reference can write to it.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const ty = @import("../../types/ty.zig");
const typed = @import("../../body/typed.zig");
const hir = @import("../../body/hir.zig");
const ids = @import("../../ids.zig");
const g = @import("../graph.zig");
const patterns = @import("../../body/passes/patterns.zig");
const layout = @import("../../layout/mod.zig");
const adjust = @import("adjust.zig");
const Facts = @import("facts.zig").Facts;
const E = hir.Expr;

/// `traps`: an overflow check in the value still has to run where the borrow stands.
/// `effects`: so do the statements of a block whose tail is the value.
pub const Root = struct { traps: bool = false, effects: bool = false, mutability: ty.Mutability = .not };
pub const Roots = struct {
    /// By borrowed expression: its value, adjustments included.
    whole: IdMap(E, Root) = .empty,
    /// By the expression that a borrowed place starts at: its value before adjustments. The rest of
    /// the place is applied to the constant, so an index in it may be anything.
    base: IdMap(E, Root) = .empty,
    /// By the expression that a place starts at: the place is one in `base` where all that is done with it is
    /// to copy what it holds. A write needs a value of its own.
    copied: IdMap(E, void) = .empty,
};

/// Whether `e` is a part of another expression's value.
fn part(ts: ty.Types, h: *const hir.Body, t: *const typed.Typed, e: E) bool {
    const i = @backingInt(e);
    return switch (h.exprs[i]) {
        .field => t.resolution[i] == .field,
        .index => |x| t.resolution[i] == .builtin and ts.tag(adjust.resultType(t, x.value)) == .array,
        else => false,
    };
}

/// Where the place `e` starts. Null when a dereference is on the way.
fn start(ts: ty.Types, h: *const hir.Body, t: *const typed.Typed, e: E) !?E {
    var at = e;
    for (0..@import("../../nesting.zig").limit) |_| {
        if (!part(ts, h, t, at)) return at;
        at = switch (h.exprs[@backingInt(at)]) {
            inline .field, .index => |x| x.value,
            else => unreachable,
        };
        if (adjust.stepsOf(t, at).len != 0) return null;
    }
    return error.GapExpressionDepth;
}

pub fn collect(facts: *Facts, solver: anytype, h: *const hir.Body, t: *const typed.Typed) !void {
    const a = solver.table.a;
    var w: Search(@TypeOf(solver)) = .{ .facts = facts, .solver = solver, .h = h, .t = t };
    for (t.annotations) |ann| switch (ann.on) {
        .pat, .constructor => {},
        .args, .owner, .signature => {},
        .expr => |e| if (solver.ts.flags(ann.ty).has_region) try w.annotated.put(a, e, {}),
    };
    switch (solver.q.kind(h.owner)) {
        .static, .const_, .assoc_const => _ = try w.always(h.value, 0),
        else => {},
    }
    for (h.exprs, 0..) |node, i| {
        const e: E = @fromBackingInt(@as(u32, @intCast(i)));
        const steps = adjust.stepsOf(w.t, e);
        if (steps.len != 0) switch (steps[0].kind) {
            .borrow => |b| try w.based(e, b.mutability),
            // `Deref::deref(&e)`.
            .deref => |by| if (by) |mut| try w.based(e, mut),
            else => {},
        };
        if (t.resolution[i] == .item) switch (node) {
            .unary, .index => if (facts.projected.get(t.resolution[i].item.def)) |mut| {
                const v = if (node == .index) node.index.value else node.unary.value;
                if (adjust.stepsOf(w.t, v).len == 0) try w.based(v, mut);
            },
            else => {},
        };
        switch (node) {
            .match => |m| for (h.list(m.arms)) |arm| {
                if (!try w.lends(m.value, arm.pat, false)) break;
            } else try w.lent(m.value, h.list(m.arms)),
            .let_ => |l| if (try w.lends(l.value, l.pat, true))
                try w.based(l.value, .not)
            else if (try w.lends(l.value, l.pat, false))
                try w.seen(l.value),
            .block => |b| for (h.list(b.stmts)) |st| if (st == .let) if (st.let.init.unwrap()) |v| {
                if (try w.lends(v, st.let.pat, true)) {
                    try w.based(v, .not);
                } else if (try w.lends(v, st.let.pat, false)) {
                    try w.seen(v);
                }
            },
            .field, .index => try w.copies(e),
            else => {},
        }
        if (node != .borrow or node.borrow.raw) continue;
        const v = node.borrow.value;
        if (adjust.stepsOf(w.t, v).len == 0 and w.projects(v)) {
            try w.based(v, node.borrow.mutability);
            continue;
        }
        w.traps = false;
        w.effects = false;
        const fits = if (node.borrow.mutability == .mut)
            w.empty(v) and !facts.lasting.contains(v)
        else
            try w.adjusted(v, 0) and try w.inert(v, 0);
        if (fits) {
            try facts.promoted.whole.put(a, v, .{
                .traps = w.traps,
                .effects = w.effects,
                .mutability = node.borrow.mutability,
            });
        }
    }
}

fn Search(comptime S: type) type {
    return struct {
        const W = @This();
        const limit = @import("../../nesting.zig").limit;
        facts: *Facts,
        solver: S,
        h: *const hir.Body,
        t: *const typed.Typed,
        /// Expressions with a type that the source wrote with lifetimes.
        annotated: IdMap(E, void) = .empty,
        /// Calls that a constant or static makes whenever it is evaluated.
        certain: IdMap(E, void) = .empty,
        /// In a constant: what each binding that never changes starts as.
        lets: IdMap(hir.Local, E) = .empty,
        traps: bool = false,
        effects: bool = false,
        named: bool = false,

        fn projects(w: *W, e: E) bool {
            return part(w.solver.ts, w.h, w.t, e);
        }

        fn root(w: *W, e: E) !?E {
            return start(w.solver.ts, w.h, w.t, e);
        }

        /// What `e` holds may be copied, which needs no copy of the table that `e` is in.
        fn copies(w: *W, e: E) !void {
            const at = try w.root(e) orelse return;
            if (at == e or w.facts.promoted.copied.contains(at) or !try w.lies(at)) return;
            try w.facts.promoted.copied.put(w.solver.table.a, at, {});
        }

        /// A pattern looks at `e` and copies out of it.
        fn seen(w: *W, e: E) !void {
            const at = try w.root(e) orelse return;
            if (at == e or w.facts.promoted.base.contains(at) or !try w.lies(at)) return;
            try w.facts.promoted.base.put(w.solver.table.a, at, .{});
        }

        /// Whether `at` is a constant that needs nothing worked out where it stands.
        fn lies(w: *W, at: E) !bool {
            switch (w.h.exprs[@backingInt(at)]) {
                .path, .array, .repeat => {},
                else => return false,
            }
            w.traps = false;
            w.effects = false;
            w.named = false;
            return try w.constant(at, 0) and try w.unowned(at, 0) and !w.traps and !w.effects and !w.named;
        }

        /// The place `e`, before its adjustments, is borrowed.
        fn based(w: *W, e: E, mut: ty.Mutability) !void {
            const at = try w.root(e) orelse return;
            w.traps = false;
            w.effects = false;
            w.named = false;
            if (!(if (mut == .mut) at == e and w.hollow(at) else try w.constant(at, 0) and try w.unowned(at, 0))) {
                return;
            }
            // The constant forgets the lifetimes that the source names, so this stays a temporary, where they are
            // checked.
            if (w.named) return;
            try w.facts.promoted.base.put(w.solver.table.a, at, .{
                .traps = w.traps,
                .effects = w.effects,
                .mutability = mut,
            });
        }

        /// Some arm borrows from the matched value, and none asks for more than a constant can give.
        fn lent(w: *W, e: E, arms: []const hir.Arm) !void {
            for (arms) |arm| if (try w.lends(e, arm.pat, true)) return w.based(e, .not);
            try w.seen(e);
        }

        /// Whether the pattern can look at `e` through a shared reference: it moves nothing out and
        /// borrows nothing to change it. With `wanted`, some binding also has to borrow.
        fn lends(w: *W, e: E, p: hir.Pat, wanted: bool) !bool {
            if (adjust.stepsOf(w.t, e).len != 0) return false;
            var found = false;
            return try w.looks(p, &found, 0) and (found or !wanted);
        }

        fn looks(w: *W, p: hir.Pat, found: *bool, depth: usize) anyerror!bool {
            if (depth >= limit) return error.GapPatternDepth;
            const i = @backingInt(p);
            for (w.t.pat_derefs[i]) |t| if (w.solver.ts.tag(t) != .ref) return false;
            // What a reference refers to is no part of the value.
            if (w.t.pat_derefs[i].len != 0) return true;
            const next = depth + 1;
            const list = switch (w.h.pats[i]) {
                .wild, .rest, .never, .path, .value, .range, .ref => return true,
                .deref, .box, .err => return false,
                .bind => |b| {
                    switch (w.t.pat_mode[i]) {
                        .ref => |m| if (m == .mut) return false else {
                            found.* = true;
                        },
                        .move => if (try w.facts.classify(w.solver, w.t.local_ty[@backingInt(b.local)], 0) != .copy)
                            return false,
                    }
                    return w.looks(b.sub.unwrap() orelse return true, found, next);
                },
                .guard => |x| return w.looks(x.pat, found, next),
                .struct_ => |x| {
                    for (w.h.list(x.fields)) |f| if (!try w.looks(f.pat, found, next)) return false;
                    return true;
                },
                .tuple_struct => |x| x.elems,
                inline .tuple, .slice, .or_ => |x| x,
            };
            for (w.h.list(list)) |x| if (!try w.looks(x, found, next)) return false;
            return true;
        }

        /// `[]` is the only value that a mutable reference can have forever. What a constant is made of
        /// stays a temporary, where `check/constant.zig` refuses it.
        fn hollow(w: *W, e: E) bool {
            const node = w.h.exprs[@backingInt(e)];
            if (node == .array) return node.array.len == 0;
            const res = w.t.resolution[@backingInt(e)];
            const t = w.solver.ts.get(w.t.expr_ty[@backingInt(e)]);
            if (node != .path or res != .item or !w.facts.constants.contains(res.item.def) or t != .array) return false;
            const len = w.solver.ts.get(t.array.len);
            return len == .ct_int and len.ct_int.w0 | len.ct_int.w1 | len.ct_int.w2 | len.ct_int.w3 == 0;
        }

        fn empty(w: *W, e: E) bool {
            return adjust.stepsOf(w.t, e).len == 0 and w.hollow(e);
        }

        fn all(w: *W, list: []const E, depth: usize) anyerror!bool {
            for (list) |e| if (!try w.adjusted(e, depth)) return false;
            return true;
        }

        fn adjusted(w: *W, e: E, depth: usize) anyerror!bool {
            var steps = adjust.stepsOf(w.t, e);
            if (steps.len == 0) return w.constant(e, depth);
            if (steps[0].kind == .borrow) {
                if (!try w.reference(e, steps[0].kind.borrow.mutability, depth)) return false;
                steps = steps[1..];
            } else {
                if (!try w.constant(e, depth)) return false;
                if (steps[0].kind == .deref) {
                    // Borrowing what a reference refers to gives the reference.
                    if (steps[0].kind.deref != null or
                        steps.len < 2 or
                        w.solver.ts.tag(w.t.expr_ty[@backingInt(e)]) != .ref)
                    {
                        return false;
                    }
                    switch (steps[1].kind) {
                        .borrow => |b| if (b.mutability == .mut) return false,
                        .borrow_raw => {},
                        else => return false,
                    }
                    steps = steps[2..];
                }
            }
            for (steps) |step| switch (step.kind) {
                .reify_fn, .unsafe_fn, .closure_fn, .unsize, .mut_to_const_ptr => {},
                .convert, .never_to_any, .deref, .borrow, .borrow_raw => return false,
            };
            return true;
        }

        /// A borrow inside a constant value.
        fn reference(w: *W, e: E, mut: ty.Mutability, depth: usize) anyerror!bool {
            if (mut == .mut) return w.hollow(e);
            const at = try w.root(e) orelse return false;
            if (at != e) return try w.readable(e, depth) and try w.unowned(at, depth);
            const i = @backingInt(e);
            const node = w.h.exprs[i];
            if (node == .unary and node.unary.op == .deref) {
                return w.t.resolution[i] == .builtin and
                    w.solver.ts.tag(adjust.resultType(w.t, node.unary.value)) == .ref and
                    try w.adjusted(node.unary.value, depth + 1);
            }
            const res = w.t.resolution[i];
            if (res == .item and w.facts.statics.contains(res.item.def)) return w.solver.q.kind(w.h.owner) == .static;
            return try w.constant(e, depth) and try w.unowned(e, depth);
        }

        /// The value of a field or element of a constant.
        fn readable(w: *W, e: E, depth: usize) anyerror!bool {
            if (depth >= limit) return error.GapExpressionDepth;
            if (!w.projects(e)) return w.constant(e, depth);
            const ts = w.solver.ts;
            const base = switch (w.h.exprs[@backingInt(e)]) {
                .field => |x| blk: {
                    const k = ts.get(adjust.resultType(w.t, x.value));
                    if (k == .adt and (try w.solver.q.adt(k.adt.def)).kind == .union_) return false;
                    break :blk x.value;
                },
                .index => |x| blk: {
                    const len = ts.get(ts.get(adjust.resultType(w.t, x.value)).array.len);
                    if (len != .ct_int or len.ct_int.w2 | len.ct_int.w3 != 0) return false;
                    const at = try w.known(x.index) orelse return false;
                    if (at < 0 or at >= @as(u64, len.ct_int.w0) | @as(u64, len.ct_int.w1) << 32) return false;
                    break :blk x.value;
                },
                else => unreachable,
            };
            return adjust.stepsOf(w.t, base).len == 0 and try w.readable(base, depth + 1);
        }

        /// The value of `e` before its adjustments.
        fn constant(w: *W, e: E, depth: usize) anyerror!bool {
            if (depth >= limit) return error.GapExpressionDepth;
            const i = @backingInt(e);
            const ts = w.solver.ts;
            const next = depth + 1;
            const res = w.t.resolution[i];
            if (res == .item and res.item.literal == .runtime) return false;
            if (w.annotated.contains(e)) w.named = true;
            return switch (w.h.exprs[i]) {
                .lit, .const_block, .offset_of => true,
                .path => switch (res) {
                    .const_param => true,
                    .item => |item| blk: {
                        if (w.facts.constructors.contains(item.def)) break :blk true;
                        break :blk ts.tag(w.t.expr_ty[i]) == .fn_def or w.facts.constants.contains(item.def);
                    },
                    .builtin, .local, .field, .variant, .offset => false,
                },
                .field, .index => w.projects(e) and try w.readable(e, next) and !try w.tears(e),
                .unary => |u| blk: {
                    if (res != .builtin or u.op == .deref or !try w.adjusted(u.value, next)) break :blk false;
                    if (u.op == .neg and w.h.exprs[@backingInt(u.value)] != .lit) w.traps = true;
                    break :blk true;
                },
                .binary => |b| res == .builtin and try w.arithmetic(b, next),
                .cast => |c| blk: {
                    const to = ts.tag(w.t.expr_ty[i]);
                    // An address is not known while constants are made.
                    if (to == .prim or to == .arbitrary_int) switch (ts.tag(adjust.resultType(w.t, c.value))) {
                        .prim, .arbitrary_int, .adt => {},
                        else => break :blk false,
                    };
                    break :blk try w.adjusted(c.value, next);
                },
                .borrow => |b| if (b.raw) blk: {
                    // Only the address of what a reference already refers to.
                    const j = @backingInt(b.value);
                    const node = w.h.exprs[j];
                    break :blk node == .unary and
                        node.unary.op == .deref and
                        w.t.resolution[j] == .builtin and
                        adjust.stepsOf(w.t, b.value).len == 0 and
                        ts.tag(adjust.resultType(
                            w.t,
                            node.unary.value,
                        )) == .ref and
                        try w.adjusted(node.unary.value, next);
                } else if (adjust.stepsOf(w.t, b.value).len == 0)
                    try w.reference(b.value, b.mutability, next)
                else
                    b.mutability == .not and try w.adjusted(b.value, next) and try w.inert(b.value, next),
                .array, .tuple => |r| try w.all(w.h.list(r), next),
                .repeat => |r| try w.adjusted(r.value, next),
                .call => |c| blk: {
                    const j = @backingInt(c.callee);
                    const callee = w.t.resolution[j];
                    if (w.h.exprs[j] != .path or callee != .item or adjust.stepsOf(w.t, c.callee).len != 0) {
                        break :blk false;
                    }
                    if (!w.facts.constructors.contains(callee.item.def)) {
                        const k = ts.get(w.t.expr_ty[j]);
                        if (k != .fn_def or k.fn_def.def != callee.item.def or !w.runs(e, callee.item.def)) {
                            break :blk false;
                        }
                    }
                    break :blk try w.all(w.h.list(c.args), next);
                },
                .method => |m| res == .item and
                    w.runs(e, res.item.def) and
                    try w.adjusted(m.receiver, next) and
                    try w.all(w.h.list(m.args), next),
                .struct_ => |x| blk: {
                    if (res != .item or !w.facts.constructors.contains(res.item.def)) break :blk false;
                    for (w.h.list(x.fields)) |f| if (!try w.adjusted(f.value, next)) break :blk false;
                    break :blk switch (x.base) {
                        .none, .rest => true,
                        .value => |base| adjust.stepsOf(w.t, base).len == 0 and try w.readable(base, next),
                    };
                },
                .block => |b| blk: {
                    if (b.labelled or b.with) break :blk false;
                    // The value names nothing that they make, so they can run on their own.
                    for (w.h.list(b.stmts)) |st| {
                        if (st != .item) {
                            w.effects = true;
                        }
                    }
                    break :blk try w.adjusted(b.tail.unwrap() orelse break :blk false, next);
                },
                .closure => |cl| ts.tag(w.t.expr_ty[i]) == .closure and
                    w.t.closures[w.facts.closures.get(cl.def) orelse return error.GapClosureInfo].captures.len == 0,
                .local,
                .assign,
                .assign_op,
                .assign_pat,
                .if_,
                .let_,
                .match,
                .loop,
                .break_,
                .continue_,
                .return_,
                .become_,
                .pin_mut,
                .task_context,
                .yield_,
                .suspend_,
                .format,
                .asm_,
                .use_temp,
                .inline_for,
                .member,
                .downcast,
                .zero_sized,
                .err,
                => false,
            };
        }

        /// A function that std lets every body promote, or one that this constant calls in any case.
        fn runs(w: *W, call: E, def: ids.Def) bool {
            if (@import("../../body/check/given.zig").of(w.t.given, call).len != 0) return false;
            return w.certain.contains(call) or
                @import("../../items/data.zig").hasAttribute(w.solver.q, def, .rustc_promotable);
        }

        fn arithmetic(w: *W, b: @FieldType(hir.Node, "binary"), depth: usize) anyerror!bool {
            const ts = w.solver.ts;
            const k = ts.get(adjust.resultType(w.t, b.lhs));
            // Comparing addresses is no work for a constant.
            if (k != .prim or b.op == .and_ or b.op == .or_) return false;
            if (!try w.adjusted(b.lhs, depth) or !try w.adjusted(b.rhs, depth)) return false;
            const signed = switch (k.prim) {
                .i8, .i16, .i32, .i64, .i128, .isize => true,
                .u8, .u16, .u32, .u64, .u128, .usize => false,
                .f16, .f32, .f64, .f128, .bool, .char, .str, .never => return true,
            };
            switch (b.op) {
                .div, .rem => {
                    const by = try w.known(b.rhs) orelse return false;
                    if (by == 0) return false;
                    if (signed and by == -1) {
                        const least = -(@as(i130, 1) << @intCast(layout.primitive(k.prim, ts.word()).size * 8 - 1));
                        if ((try w.known(b.lhs) orelse return false) == least) return false;
                    }
                },
                .add, .sub, .mul, .shl, .shr => w.traps = true,
                else => {},
            }
            return true;
        }

        /// The number that a literal or a named constant stands for.
        fn known(w: *W, e: E) !?i130 {
            if (adjust.stepsOf(w.t, e).len != 0) return null;
            const ts = w.solver.ts;
            const i = @backingInt(e);
            const node = w.h.exprs[i];
            if (node == .lit) return if (node.lit == .int) try w.number(w.t.expr_ty[i], node.lit.int.value) else null;
            if (node == .unary and node.unary.op == .neg and w.t.resolution[i] == .builtin) {
                const inner = w.h.exprs[@backingInt(node.unary.value)];
                return if (inner == .lit and inner.lit == .int)
                    try w.number(w.t.expr_ty[i], 0 -% inner.lit.int.value)
                else
                    null;
            }
            if (node != .path or
                w.t.resolution[i] != .item or
                !w.facts.constants.contains(w.t.resolution[i].item.def))
            {
                return null;
            }
            const v = try patterns.Constants.value(ts, w.h, w.t, w.solver.q, e) orelse return null;
            return if (ts.tag(v) == .ct_int) patterns.position(ts, v) else null;
        }

        fn number(w: *W, t: ty.Ty, bits: u128) !i130 {
            const v = try g.integerTerm(w.solver.ts, t, bits);
            return patterns.position(w.solver.ts, v);
        }

        fn inert(w: *W, e: E, depth: usize) anyerror!bool {
            const steps = adjust.stepsOf(w.t, e);
            // Without a value there is nothing to owe.
            if (steps.len != 0 and steps[0].kind == .never_to_any) return true;
            return if (steps.len == 0) w.unowned(e, depth) else w.plain(adjust.resultType(w.t, e));
        }

        /// No value of the type owes a drop or can change behind a shared reference.
        fn plain(w: *W, t: ty.Ty) !bool {
            return !try w.owes(t) and try w.frozen(t);
        }

        fn owes(w: *W, t: ty.Ty) !bool {
            return (try w.facts.classify(w.solver, t, 0) orelse return true) == .drop;
        }

        fn frozen(w: *W, t: ty.Ty) !bool {
            if (w.solver.ts.tag(t) == .prim) return true;
            const lang = w.solver.q.lang(.freeze) orelse return w.solver.q.lang(.unsafe_cell) == null;
            return (try w.solver.require(lang, t)).status == .yes;
        }

        /// Whether this value does neither, whatever others of its type do: `None` holds nothing.
        /// Whether taking the value of `e` moves out of an array, which is a fault where it stands.
        fn tears(w: *W, e: E) !bool {
            var at = e;
            while (w.projects(at)) at = switch (w.h.exprs[@backingInt(at)]) {
                .field => |x| x.value,
                .index => return try w.facts.classify(w.solver, w.t.expr_ty[@backingInt(e)], 0) != .copy,
                else => unreachable,
            };
            return false;
        }

        fn unowned(w: *W, e: E, depth: usize) anyerror!bool {
            if (depth >= limit) return error.GapExpressionDepth;
            const i = @backingInt(e);
            const t = w.t.expr_ty[i];
            if (try w.plain(t)) return true;
            const next = depth + 1;
            const res = w.t.resolution[i];
            const fields: []const E = switch (w.h.exprs[i]) {
                .array, .tuple => |r| w.h.list(r),
                .repeat => |r| return w.inert(r.value, next),
                .block => |b| return if (b.labelled)
                    false
                else if (b.tail.unwrap()) |tail|
                    w.inert(tail, next)
                else
                    false,
                .if_ => |x| return try w.inert(x.then, next) and
                    try w.inert(x.else_.unwrap() orelse return false, next),
                .match => |m| {
                    for (w.h.list(m.arms)) |arm| if (!try w.inert(arm.body, next)) return false;
                    return true;
                },
                .const_block => |d| return w.kept(d, t),
                .local => |l| return w.inert(w.lets.get(l) orelse return false, next),
                .path => {
                    if (res == .local) return w.inert(w.lets.get(res.local) orelse return false, next);
                    if (res == .item and w.facts.constants.contains(res.item.def)) return w.kept(res.item.def, t);
                    return w.passive(res, t);
                },
                inline .field, .index => |x| return w.projects(e) and
                    adjust.stepsOf(w.t, x.value).len == 0 and
                    try w.unowned(x.value, next),
                .call => |c| if (try w.passive(w.t.resolution[@backingInt(c.callee)], t))
                    w.h.list(c.args)
                else
                    return false,
                .struct_ => |x| {
                    if (x.base == .rest or !try w.passive(res, t)) return false;
                    if (x.base == .value and
                        !(adjust.stepsOf(w.t, x.base.value).len == 0 and try w.unowned(x.base.value, next)))
                    {
                        return false;
                    }
                    for (w.h.list(x.fields)) |f| if (!try w.inert(f.value, next)) return false;
                    return true;
                },
                else => return false,
            };
            for (fields) |x| if (!try w.inert(x, next)) return false;
            return true;
        }

        /// The same of a constant's value. What a trait's constant is depends on the impl.
        fn kept(w: *W, d: ids.Def, t: ty.Ty) !bool {
            const q = w.solver.q;
            if (q.kind(d) == .assoc_const) {
                const above = q.parent(d) orelse return false;
                if (q.kind(above) == .trait or (try q.impl(above)).trait != null) return false;
            }
            // A constant that cannot be read has its own report. Its value is not known here.
            const mark = q.mark();
            const keeps = q.keeps(d) catch |err| {
                if (err == error.OutOfMemory) return err;
                q.forget(mark);
                return false;
            };
            return !(keeps.drop and try w.owes(t)) and !(keeps.cell and !try w.frozen(t));
        }

        /// A constructor of a type that adds nothing to what its fields owe and allow.
        fn passive(w: *W, res: typed.Resolution, t: ty.Ty) !bool {
            const q = w.solver.q;
            if (res != .item or
                !w.facts.constructors.contains(res.item.def) or
                w.solver.ts.tag(t) != .adt or
                w.facts.missing_index)
            {
                return false;
            }
            const flags = (try q.adt(w.solver.ts.get(t).adt.def)).flags;
            if (flags.unsafe_cell or flags.owned_box) return false;
            var impls = q.implsOf(w.solver.table.home, q.lang(.drop) orelse return true, .of(w.solver.ts, t));
            return impls.next() == null;
        }

        /// Records the calls that run before anything can branch. False from the first branch on.
        fn always(w: *W, e: E, depth: usize) anyerror!bool {
            if (depth >= limit) return error.GapExpressionDepth;
            const next = depth + 1;
            switch (w.h.exprs[@backingInt(e)]) {
                .lit, .path, .local, .const_block, .closure, .offset_of, .zero_sized => return true,
                inline .borrow, .field, .cast, .unary, .repeat => |x| return w.always(x.value, next),
                .index => |x| return try w.always(x.value, next) and try w.always(x.index, next),
                .binary => |x| return x.op != .and_ and
                    x.op != .or_ and
                    try w.always(x.lhs, next) and
                    try w.always(x.rhs, next),
                .array, .tuple => |r| {
                    for (w.h.list(r)) |x| if (!try w.always(x, next)) return false;
                    return true;
                },
                .struct_ => |x| {
                    for (w.h.list(x.fields)) |f| if (!try w.always(f.value, next)) return false;
                    return if (x.base == .value) w.always(x.base.value, next) else true;
                },
                .call => |c| {
                    if (!try w.always(c.callee, next)) return false;
                    for (w.h.list(c.args)) |x| if (!try w.always(x, next)) return false;
                },
                .method => |m| {
                    if (!try w.always(m.receiver, next)) return false;
                    for (w.h.list(m.args)) |x| if (!try w.always(x, next)) return false;
                },
                .block => |b| {
                    if (b.labelled) return false;
                    for (w.h.list(b.stmts)) |st| switch (st) {
                        .item => {},
                        .expr => |x| if (!try w.always(x.value, next)) return false,
                        .let => |l| {
                            if (l.else_ != .none) return false;
                            if (l.init.unwrap()) |x| if (!try w.always(x, next)) return false;
                        },
                    };
                    return if (b.tail.unwrap()) |x| w.always(x, next) else true;
                },
                else => return false,
            }
            try w.certain.put(w.solver.table.a, e, {});
            return true;
        }
    };
}

/// The constants made so far. Each has a body of its own, whose storage never ends: the address of
/// its local is what the enclosing graph gets.
pub const Promotions = struct {
    entries: std.ArrayList(*g.Body) = .empty,
    /// Where the place starts that is being copied from.
    copied: ?E = null,

    /// Before the place `e` is made: what it holds is copied, and nothing else is done with it.
    pub fn copies(self: *Promotions, s: anytype, e: E) !void {
        const at = try start(s.ts, s.h, s.t, e) orelse return;
        if (s.facts.promoted.copied.contains(at)) self.copied = at;
    }

    pub fn eligible(s: anytype, b: anytype) ?Root {
        if (b.raw) return null;
        if (s.facts.promoted.whole.get(b.value)) |r| return r;
        const i = @backingInt(b.value);
        const res = s.t.resolution[i];
        if (res == .item and res.item.literal == .runtime) return null;
        return if (b.mutability == .not and s.h.exprs[i] == .lit and s.t.adjust_at[i] == s.t.adjust_at[i + 1])
            .{}
        else
            null;
    }

    /// `&value`, of type `t`.
    pub fn borrow(self: *Promotions, s: anytype, b: anytype, t: ty.Ty, d: g.Place, o: hir.Origin) !bool {
        const r = eligible(s, b) orelse return false;
        const v = try self.make(s, b.value, s.result(b.value), t, r, false, o);
        try s.assign(d, .{ .use = v }, o);
        return true;
    }

    /// The place of a constant that other places start at, in a temporary's stead.
    pub fn place(self: *Promotions, s: anytype, e: E) !?g.Place {
        const r = s.facts.promoted.base.get(e) orelse if (self.copied == e) Root{} else return null;
        const i = @backingInt(e);
        const o = s.h.expr_origins[i];
        const t = try s.ts.make(.{ .ref = .{
            .region = .re_erased,
            .mutability = r.mutability,
            .ty = s.t.expr_ty[i],
        } });
        const v = try self.make(s, e, s.t.expr_ty[i], t, r, true, o);
        const address = try s.temp(t, o);
        try s.assign(address, .{ .use = v }, o);
        return try s.project(address, .deref);
    }

    fn make(
        self: *Promotions,
        s: anytype,
        e: E,
        pointee: ty.Ty,
        t: ty.Ty,
        r: Root,
        bare: bool,
        o: hir.Origin,
    ) !g.Operand {
        if ((r.traps and s.overflow) or (r.effects and !s.forever)) {
            const checked = try s.temp(pointee, o);
            if (bare) try s.rawValue(e, checked) else try s.into(e, checked);
        }
        return self.build(s, e, pointee, t, o, .{ .borrow = .{ .root = r, .bare = bare } });
    }

    pub fn list(
        self: *Promotions,
        s: anytype,
        e: E,
        input: ty.Ty,
        output: ty.Ty,
        t: ty.Ty,
        o: hir.Origin,
    ) anyerror!g.Operand {
        return self.build(s, e, output, t, o, .{ .list = input });
    }

    const Source = union(enum) { borrow: struct { root: Root, bare: bool }, list: ty.Ty };

    fn build(
        self: *Promotions,
        s: anytype,
        e: E,
        pointee: ty.Ty,
        t: ty.Ty,
        o: hir.Origin,
        source: Source,
    ) anyerror!g.Operand {
        const borrowed = source == .borrow or pointee != t;
        const p = g.Place.of(if (borrowed) @fromBackingInt(1) else .ret);
        // The value names no local, so the same tables build it in a body of its own.
        var claims: std.ArrayList(g.Claim) = .empty;
        var made = std.meta.Child(@TypeOf(s)){
            .forever = true,
            .facts = s.facts,
            .promotions = self.*,
            .a = s.a,
            .h = s.h,
            .t = s.t,
            .ts = s.ts,
            .overflow = source == .list,
            .annotations = s.annotations,
            .depth = s.depth,
            .claims = &claims,
        };
        _ = try made.block();
        _ = try made.local(t, true, .empty, o);
        if (borrowed) _ = try made.local(pointee, false, .empty, s.h.expr_origins[@backingInt(e)]);
        switch (source) {
            .borrow => |b| if (b.bare) try made.rawValue(e, p) else try made.into(e, p),
            .list => |input| try made.listCall(@backingInt(e), p, input),
        }
        if (borrowed) {
            try made.assign(
                .of(.ret),
                .{ .ref = .{
                    .place = p,
                    .region = .erased,
                    .kind = if (source == .borrow and source.borrow.root.mutability == .mut) .mutable else .shared,
                } },
                o,
            );
        }
        made.finish(.return_, o);
        // flow/check/constrain.zig walks this body where the constant is used, so its lifetimes are checked.
        for (made.statements.items) |*x| switch (x.*) {
            .assign => |*v| if (v.value == .ref) {
                v.value.ref.region = .erased;
            },
            else => {},
        };
        self.* = made.promotions;
        const body = try s.a.create(g.Body);
        body.* = .{
            .phase = .lowered,
            .owner = s.h.owner,
            .args = 0,
            .locals = made.locals.items,
            .blocks = made.blocks.items,
            .statements = made.statements.items,
            .statement_origins = made.origins.items,
            .projections = made.projections.items,
            .operands = made.operands.items,
            .targets = made.targets.items,
            .promoted = &.{},
            .asms = &.{},
            .annotations = &.{},
            .claims = claims.items,
        };
        return self.register(s, t, body);
    }

    pub fn register(self: *Promotions, s: anytype, t: ty.Ty, body: *g.Body) !g.Operand {
        const index = std.math.cast(u32, self.entries.items.len) orelse return error.TooManyPromotions;
        try self.entries.append(s.a, body);
        return .{ .constant = .{
            .ty = t,
            .value = .{ .item = .{ .def = s.h.owner, .args = .no_args, .promoted = index } },
        } };
    }

    /// Every promoted body can refer to every other one of the same owner.
    pub fn finish(self: *Promotions, said: []const g.Written) ![]const *const g.Body {
        for (self.entries.items) |body| {
            body.promoted = self.entries.items;
            body.written = said;
        }
        for (self.entries.items) |body| try @import("../validate.zig").validate(body);
        return self.entries.items;
    }
};
