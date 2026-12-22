//! Track upvar uses during inference. A closure's owned locals are marked
//! when their patterns are checked, before any use in the closure body.
const std = @import("std");
const h = @import("../hir.zig");
const t = @import("../typed.zig");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const T = ty.Term;
const E = h.Expr;
const pattern = @import("pattern.zig").pattern;
const reference = @import("ops.zig").reference;
const Step = std.meta.Child(@FieldType(t.Capture, "path"));

const Use = struct { local: h.Local, start: usize, end: usize, parent: ?E };

pub const State = struct {
    closures: std.ArrayList(t.Closure) = .empty,
    index: std.AutoHashMapUnmanaged(ids.Def, usize) = .empty,
    coroutines: std.AutoHashMapUnmanaged(ids.Def, @FieldType(@import("coroutine.zig").Frame, "kind")) = .empty,
    scope: ?*Scope = null,

    pub fn get(s: *State, d: ids.Def) !*t.Closure {
        return &s.closures.items[s.index.get(d) orelse return error.UnknownClosure];
    }
};

pub const Scope = struct {
    locals: std.AutoHashMapUnmanaged(h.Local, void) = .empty,
    uses: std.ArrayList(Use) = .empty,

    chain: std.ArrayList(E) = .empty,
    start: usize,

    pub fn use(s: *Scope, c: anytype, l: h.Local, e: E) !void {
        if (s.locals.contains(l)) return;
        var i = c.depth - 1;
        var at = e;
        while (i > 0) {
            const p = c.stack[i - 1];
            const projection = switch (c.b.exprs[@backingInt(p)]) {
                .field => true,
                .index => |idx| idx.value == at,
                .unary => |u| u.op == .deref,
                else => false,
            };
            if (!projection) break;
            i -= 1;
            at = p;
        }
        const start = s.chain.items.len;
        try s.chain.appendSlice(c.a, c.stack[i..c.depth]);
        try s.uses.append(c.a, .{ .local = l, .start = start, .end = s.chain.items.len, .parent = if (i > 0) c.stack[i - 1] else null });
    }
};

fn capture(c: anytype, s: *Scope, x: *const h.Closure, out: *t.Closure) anyerror!void {
    var places: Places = .{};
    var borrows: std.AutoHashMapUnmanaged(E, ty.Mutability) = .empty;
    for (c.changes.items[s.start..]) |ch| switch (ch.adjustment.kind) {
        .borrow => |b| try borrows.put(c.a, ch.expr, b.mutability),
        .borrow_raw => |m| try borrows.put(c.a, ch.expr, m),
        else => {},
    };
    for (s.uses.items) |use| {
        var base = c.table.shallow(c.local_ty[@backingInt(use.local)]);
        var id = try places.intern(c.a, .{ .local = use.local, .parent = null, .field = null }, base);
        var precise = c.edition == .rust2021 or c.edition == .rust2024 or c.edition == .blaze;
        var indirect = false;
        var i = use.end - 1;
        while (i > use.start) {
            i -= 1;
            const idx = @backingInt(s.chain.items[i]);
            const value = c.table.shallow(c.expr_ty[idx]);
            const op = c.b.exprs[idx];
            while (c.ts.tag(base) == .ref) {
                const target = c.table.shallow(c.ts.get(base).ref.ty);
                if (precise and !x.by_move) {
                    id = try places.intern(c.a, .{ .local = use.local, .parent = id, .field = null }, target);
                } else {
                    precise = false;
                    indirect = true;
                }
                base = target;
                if (op == .unary) break;
            } else if (op == .unary) return error.RawDerefCapture;
            if (op == .index) precise = false;
            if (precise and op == .field) {
                if (c.ts.tag(base) == .adt) {
                    const adt = try c.q.adt(c.ts.get(base).adt.def);
                    precise = adt.kind == .struct_ and adt.repr.pack == null;
                }
                if (precise) id = try places.intern(c.a, .{ .local = use.local, .parent = id, .field = c.resolution[idx].field }, value);
            }
            base = value;
        }
        const last = s.chain.items[use.start];
        var borrow = borrows.get(last);
        if (use.parent) |parent| switch (c.b.exprs[@backingInt(parent)]) {
            inline .assign, .assign_op => |op| if (op.lhs == last) {
                borrow = .mut;
            },
            .borrow => |op| borrow = op.mutability,
            .binary => |op| switch (op.op) {
                .eq, .ne, .lt, .le, .gt, .ge => borrow = .not,
                else => {},
            },
            else => {},
        };

        const moved = borrow == null and !try copied(c, base);
        const write = borrow == .mut;
        if (moved) out.kind = .fn_once else if (write and out.kind == .fn_) out.kind = .fn_mut;
        const mode: Mode = if (moved or x.by_move) .value else if (!write) .shared else if (indirect) .unique else .mutable;
        const node = &places.nodes.items[id];
        node.direct = true;
        if (@backingInt(mode) > @backingInt(node.mode)) node.mode = mode;
    }
    out.captures = try places.emit(c);
}

pub fn infer(c: anytype, e: E, x: *const h.Closure, hint: ?T) anyerror!T {
    if (c.lambda.scope != null) return error.NestedClosure;
    var scope: Scope = .{ .start = c.changes.items.len };
    c.lambda.scope = &scope;
    defer c.lambda.scope = null;
    const expected: []const ty.Arg = if (hint) |v| switch (c.ts.get(c.table.shallow(v))) {
        .fn_ptr => |p| c.ts.items(c.ts.get(p.sig).sig.tys),
        .infer => try expectations(c, c.table.shallow(v)),
        else => return error.ClosureExpectation,
    } else &.{};
    if (expected.len != 0 and expected.len != x.params.len + 1) return c.fault(e, .mismatched_types, .err, hint.?);
    const args = try c.a.alloc(ty.Arg, x.params.len + 1);
    for (x.params, 0..) |p, i| {
        const v = if (p.ty.unwrap()) |node| try c.written(node, .{ .pat = p.pat }) else if (expected.len != 0) expected[i].term() else try c.fresh(.general);
        args[i] = .of(.ty, v);
        try pattern(c, p.pat, v, .move);
    }
    const saved = c.output;
    defer c.output = saved;
    c.output = if (x.ret.unwrap()) |node| try c.written(node, .{ .expr = e }) else if (expected.len != 0) expected[x.params.len].term() else try c.fresh(.general);
    const saved_frame = c.suspension;
    defer c.suspension = saved_frame;
    c.suspension = try @import("coroutine.zig").begin(c, x, args);
    _ = try c.expr(x.body, c.output);
    args[x.params.len] = .of(.ty, c.output);
    const sig = try c.ts.make(.{ .sig = .{ .tys = try c.ts.list(args), .flags = .{}, .abi = .empty } });
    var out: t.Closure = .{ .def = x.def, .kind = .fn_, .signature = .{ .regions = 0, .sig = sig }, .captures = &.{} };
    try capture(c, &scope, x, &out);
    const result = try @import("coroutine.zig").resultType(c, x, &out);
    try c.lambda.index.put(c.a, x.def, c.lambda.closures.items.len);
    try c.lambda.closures.append(c.a, out);
    return result;
}

const eq = @import("../../types/relate.zig").eq;
const Bound = struct { self: T, input: T, output: ?T, kind: ty.ClosureKind };

fn bound(c: anytype, pred: T) ?Bound {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "lang")) return null;
    var output: ?T = null;
    var kind: ty.ClosureKind = .fn_once;
    const args = c.ts.items(switch (c.ts.get(pred)) {
        .is_trait => |g| blk: {
            if (g.regions != 0 or g.polarity != .positive or g.constness != .not) return null;
            if (g.trait == c.q.lang(.@"fn")) kind = .fn_ else if (g.trait == c.q.lang(.fn_mut)) kind = .fn_mut else if (g.trait != c.q.lang(.fn_once)) return null;
            break :blk g.args;
        },
        .is_projection => |g| blk: {
            if (g.regions != 0 or g.def != c.q.lang(.fn_once_output)) return null;
            output = g.term.term();
            break :blk g.args;
        },
        else => return null,
    });
    if (args.len != 2) return null;
    return .{ .self = c.table.shallow(args[0].term()), .input = c.table.shallow(args[1].term()), .output = output, .kind = kind };
}

pub fn prove(c: anytype, pred: T) anyerror!?bool {
    if (comptime !@hasField(@TypeOf(c.*), "lambda")) return null;
    if (try @import("coroutine.zig").prove(c, pred)) |ok| return ok;
    const b = bound(c, pred) orelse return null;
    if (c.ts.tag(b.self) != .closure) return null;
    const cl = try c.lambda.get(c.ts.get(b.self).closure.def);
    if (@backingInt(cl.kind) > @backingInt(b.kind)) return false;
    const sig = c.ts.items(c.ts.get(cl.signature.sig).sig.tys);
    const input = try c.ts.make(.{ .tuple = .{ .elems = try c.ts.list(sig[0 .. sig.len - 1]) } });
    if (!try eq(&c.table, b.input, input)) return false;
    if (b.output) |v| return try eq(&c.table, v, sig[sig.len - 1].term());
    return true;
}

fn expectations(c: anytype, self: T) ![]const ty.Arg {
    var found: ?Bound = null;
    for (c.pending.items) |goal| {
        const b = bound(c, goal.pred) orelse continue;
        if (self != b.self or c.ts.tag(b.input) != .tuple) continue;
        found = b;
        if (b.output != null) break;
    }
    const b = found orelse return &.{};
    const input = c.ts.items(c.ts.get(b.input).tuple.elems);
    const values = try c.a.alloc(ty.Arg, input.len + 1);
    @memcpy(values[0..input.len], input);
    values[input.len] = .of(.ty, b.output orelse try c.fresh(.general));
    return values;
}

pub fn copied(c: anytype, value: T) anyerror!bool {
    switch (c.ts.get(value)) {
        .prim => |p| return p != .str,
        .infer => |v| return if (v.kind == .general) error.UnresolvedCapture else true,
        .ref => |r| return r.mutability == .not,
        .ptr, .fn_ptr, .fn_def => return true,
        .tuple => |tup| {
            for (c.ts.items(tup.elems)) |elem| if (!try copied(c, c.table.shallow(elem.term()))) return false;
            return true;
        },
        .array => |arr| return copied(c, c.table.shallow(arr.elem)),
        .closure => |cl| {
            for ((try c.lambda.get(cl.def)).captures) |cap| if (!try copied(c, c.table.shallow(cap.ty))) return false;
            return true;
        },
        else => {},
    }
    if (comptime !@hasDecl(@TypeOf(c.q.*), "implsOf")) return error.CaptureCopyFacts;
    const solver = @import("../../types/solve/root.zig");
    if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
    const tr = c.q.lang(.copy) orelse return error.CaptureCopyFacts;
    const args = try c.ts.list(&.{.of(.ty, value)});
    const goal = try c.ts.make(.{ .is_trait = .{ .trait = tr, .args = args, .polarity = .positive, .regions = 0, .constness = .not } });
    const snap = c.table.snapshot();
    defer c.table.rollback(snap);
    var cache: solver.Cache = .{};
    var slv = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, &cache, try @import("calls.zig").environment(c));
    return switch ((try slv.prove(goal)).status) {
        .yes => true,
        .no => false,
        .ambiguous => error.UnresolvedCapture,
        .overflow => error.ObligationOverflow,
    };
}

const Mode = enum(u8) { shared, unique, mutable, value };
const Prefix = struct { local: h.Local, parent: ?usize, field: ?u32 };
const Place = struct { key: Prefix, ty: T, direct: bool = false, mode: Mode = .shared };

const Places = struct {
    index: std.AutoHashMapUnmanaged(Prefix, usize) = .empty,
    nodes: std.ArrayList(Place) = .empty,

    fn intern(p: *Places, a: std.mem.Allocator, key: Prefix, v: T) !usize {
        const entry = try p.index.getOrPut(a, key);
        if (!entry.found_existing) {
            entry.value_ptr.* = p.nodes.items.len;
            try p.nodes.append(a, .{ .key = key, .ty = v });
        }
        return entry.value_ptr.*;
    }

    fn emit(p: *Places, c: anytype) ![]const t.Capture {
        // Parents precede children. Strengthen overlapping captures bottom-up,
        // then suppress every descendant of a directly captured prefix.
        var n = p.nodes.items.len;
        while (n > 0) {
            n -= 1;
            const child = p.nodes.items[n];
            const parent = &(p.nodes.items[child.key.parent orelse continue]);
            const mode: Mode = if (child.key.field == null and child.mode == .mutable) .unique else child.mode;
            if (@backingInt(mode) > @backingInt(parent.mode)) parent.mode = mode;
        }
        var captures: std.ArrayList(t.Capture) = .empty;
        // Surviving paths share prefixes, so reserve an upper bound before storing slices.
        var count: usize = 0;
        for (p.nodes.items) |node| {
            if (!node.direct) continue;
            var key = node.key;
            while (key.parent) |i| : (key = p.nodes.items[i].key) {
                if (p.nodes.items[i].direct) break;
                count += 1;
            }
        }
        var steps = try std.ArrayList(Step).initCapacity(c.a, count);
        for (p.nodes.items) |*node| {
            if (node.key.parent) |i| if (p.nodes.items[i].direct) {
                node.direct = true;
                continue;
            };
            if (!node.direct) continue;
            const start = steps.items.len;
            var key = node.key;
            while (key.parent) |i| : (key = p.nodes.items[i].key)
                steps.appendAssumeCapacity(if (key.field) |idx| .{ .field = .{ .index = idx, .variant = 0 } } else .deref);
            std.mem.reverse(Step, steps.items[start..]);
            const mode: t.CaptureMode = switch (node.mode) {
                .value => .by_value,
                .mutable => .{ .by_ref = .mutable },
                .shared => .{ .by_ref = .shared },
                .unique => .{ .by_ref = .unique_immutable },
            };
            const captured = if (node.mode == .value) node.ty else try reference(c.ts, node.ty, if (node.mode == .shared) .not else .mut);
            try captures.append(c.a, .{ .local = key.local, .path = steps.items[start..], .mode = mode, .ty = captured });
        }
        return captures.items;
    }
};
