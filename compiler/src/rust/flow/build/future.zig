//! A coroutine's body is built as that of a closure that is called by value. Its last
//! argument belongs to the current poll, so both the first entry and each resume replace it.
const std = @import("std");
const g = @import("../graph.zig");
const hir = @import("../../body/hir.zig");
const typed = @import("../../body/typed.zig");
const ty = @import("../../types/ty.zig");
const ids = @import("../../ids.zig");
const A = std.mem.Allocator;
const T = ty.Ty;
const query = @import("../../types/query.zig");
const closures = @import("closure.zig");
const Facts = @import("facts.zig").Facts;

/// What a coroutine captured, in its own body.
pub fn state(a: A, ts: ty.Types, captures: []const typed.Capture) !T {
    const elems = try a.alloc(ty.Arg, captures.len);
    for (elems, captures) |*elem, cap| elem.* = .of(.ty, cap.ty);
    return ts.make(.{ .tuple = .{ .elems = try ts.list(elems) } });
}

fn configure(a: A, ts: ty.Types, q: anytype, facts: *Facts, kind: query.Coroutine.Kind, t: T) !void {
    facts.coroutine = .{ .kind = kind, .ty = t };
    switch (kind) {
        .future => {},
        .gen => return,
        .async_gen, .plain => return error.GapCoroutineKind,
    }
    const context_def = q.lang(.Context) orelse return error.GapTaskContextType;
    const params = try q.generics(context_def);
    const args = try a.alloc(ty.Arg, params.count());
    for (args, 0..) |*arg, i| {
        if (params.at(@intCast(i)).sort != .region) return error.GapTaskContextParameters;
        arg.* = .of(.region, .re_erased);
    }
    const task = try ts.make(.{ .adt = .{ .def = context_def, .args = try ts.list(args) } });
    facts.context = try ts.make(.{ .ref = .{ .ty = task, .region = .re_erased, .mutability = .mut } });
    facts.pin = q.lang(.pin);
    if (facts.pin) |pin| {
        const adt = try q.adt(pin);
        if (adt.kind != .struct_ or adt.variants.len != 1 or adt.variants[0].fields.len != 1) return error.GapPinLayout;
        const ft = ts.get(try q.typeOf(adt.variants[0].fields[0]));
        if (ft != .param or ft.param.index != 0) return error.GapPinField;
    }
}

/// The body of a coroutine, over the tuple of what it captured. `value` is what it runs. The
/// coroutine of an `async fn` captured the parameters, and its body binds them.
pub fn body(a: A, ts: ty.Types, q: anytype, h: *const hir.Body, t: *const typed.Typed, record: *const typed.Closure, at: T, output: T, value: hir.Expr, edition: ids.Edition, overflow: bool, facts: *Facts) !g.Body {
    try facts.linear.deferred(record.captures);
    try configure(a, ts, q, facts, record.coroutine orelse return error.GapCoroutineKind, at);
    var view = h.*;
    view.owner = record.def;
    view.params = &.{};
    view.value = value;
    var env = try closures.Environment.init(a, ts, record, try state(a, ts, record.captures));
    env.binds = record.def == h.owner;
    var out = try @import("mod.zig").inner(a, ts, &view, t, output, edition, overflow, facts.*, &env);
    if (!env.binds) out.frozen = try closures.frozen(a, record, facts);
    return out;
}

/// What an `async fn` itself does.
pub fn constructor(a: A, ts: ty.Types, h: *const hir.Body, record: *const typed.Closure, at: T) !g.Body {
    const o = h.expr_origins[@backingInt(h.value)];
    const locals = try a.alloc(g.LocalInfo, record.captures.len + 1);
    const operands = try a.alloc(g.Operand, record.captures.len);
    locals[0] = .{ .ty = at, .mutable = true, .origin = o };
    for (operands, record.captures, locals[1..], 1..) |*op, cap, *local, i| {
        const from = h.locals[@backingInt(cap.local)];
        local.* = .{ .ty = cap.ty, .mutable = false, .name = from.name, .origin = from.origin };
        op.* = .{ .move = .of(@fromBackingInt(@as(u32, @intCast(i)))) };
    }
    const c = ts.get(at).coroutine;
    const value: g.Rvalue = .{ .aggregate = .{ .kind = .{ .coroutine = .{ .def = c.def, .args = c.args } }, .fields = .{ .len = @intCast(operands.len) } } };
    return .{
        .phase = .built,
        .owner = h.owner,
        .args = @intCast(operands.len),
        .locals = locals,
        .blocks = try a.dupe(g.BlockInfo, &.{.{ .origin = o, .statements = .{ .len = 1 }, .terminator = .return_ }}),
        .statements = try a.dupe(g.Statement, &.{.{ .assign = .{ .place = .of(.ret), .value = value } }}),
        .statement_origins = try a.dupe(hir.Origin, &.{o}),
        .operands = operands,
        .projections = &.{},
        .targets = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
}

const machine = @import("../drops/coroutine.zig");

/// How the coroutine `self`, which makes a `payload`, is resumed: `poll` for a task, `next` for `gen`.
pub fn answer(a: A, ts: ty.Types, q: anytype, facts: *const Facts, self: T, payload: T, origin: hir.Origin) !machine.Answer {
    const task = facts.context != null;
    const yields = try if (task) variant(q, .Pending) else variant(q, .Some);
    const returns = try if (task) variant(q, .Ready) else variant(q, .None);
    if (yields.adt != returns.adt) return error.GapCoroutineAnswer;
    const args: []const ty.Arg = switch ((try q.generics(yields.adt)).count()) {
        0 => &.{},
        1 => &.{.of(.ty, payload)},
        else => return error.GapCoroutineAnswer,
    };
    const by = try ts.make(.{ .ref = .{ .ty = self, .mutability = .mut, .region = .re_erased } });
    const pinned = if (task) try ts.make(.{ .adt = .{ .def = facts.pin orelse return error.GapPinLayout, .args = try ts.list(&.{.of(.ty, by)}) } }) else by;
    const path: []const g.Projection = &.{ .{ .field = .{ .index = 0, .ty = by } }, .deref };
    return .{
        .ty = try ts.make(.{ .adt = .{ .def = yields.adt, .args = try ts.list(args) } }),
        .yields = yields.variant,
        .returns = returns.variant,
        .carries = .{ .yielded = !task, .returned = task },
        .receiver = pinned,
        .path = try a.dupe(g.Projection, path[if (task) 0 else 1..]),
        .context = facts.context,
        .origin = origin,
    };
}

const Named = struct { adt: ids.Def, variant: machine.Variant };
fn variant(q: anytype, comptime item: query.LangItem) !Named {
    const def = q.lang(item) orelse return error.GapCoroutineAnswer;
    const adt = q.parent(def) orelse return error.GapCoroutineAnswer;
    for ((try q.adt(adt)).variants, 0..) |v, i| if (v.def == def) return .{ .adt = adt, .variant = .{ .def = adt, .index = @intCast(i) } };
    return error.GapCoroutineAnswer;
}

pub fn context(s: anytype, d: g.Place, t: T, o: hir.Origin) anyerror!void {
    if (s.facts.context != t) return error.GapTaskContextType;
    const p = try s.project(.of(s.context orelse return error.GapCoroutineContext), .deref);
    s.region += 1;
    try s.assign(d, .{ .ref = .{ .kind = .mutable, .place = p, .region = @fromBackingInt(s.region) } }, o);
}

pub fn pinMut(s: anytype, d: g.Place, t: T, e: hir.Expr, o: hir.Origin) anyerror!void {
    const adt = s.ts.get(t);
    if (adt != .adt or adt.adt.def != s.facts.pin) return error.GapPinLayout;
    const args = s.ts.items(adt.adt.args);
    if (args.len != 1) return error.GapPinField;
    const reference = args[0].term();
    const p = try s.place(e);
    const borrowed = try s.temp(reference, o);
    s.region += 1;
    try s.assign(borrowed, .{ .ref = .{ .kind = .mutable, .place = p, .region = @fromBackingInt(s.region) } }, o);
    const start = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    try s.operands.append(s.a, .{ .move = borrowed });
    const kind: g.Aggregate = .{ .adt = .{ .def = adt.adt.def, .variant = 0, .args = adt.adt.args } };
    try s.assign(d, .{ .aggregate = .{ .kind = kind, .fields = .{ .start = start, .len = 1 } } }, o);
}
