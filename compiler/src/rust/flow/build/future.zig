//! Capture arguments when constructing the future. The final hidden argument
//! belongs to the current poll, so both initial entry and resume replace it.
const std = @import("std");
const flow = @import("../mod.zig");
const g = @import("../graph.zig");
const hir = @import("../../body/hir.zig");
const typed = @import("../../body/typed.zig");
const ty = @import("../../types/ty.zig");
const ids = @import("../../ids.zig");
const A = std.mem.Allocator;
const T = ty.Ty;
const safe = @import("../range/mod.zig");

pub fn family(a: A, ts: ty.Types, q: anytype, cache: *flow.Cache, h: *const hir.Body, t: *const typed.Typed, declared: T, edition: ids.Edition, checks: bool, children: ?*std.ArrayList(g.Body), part: @import("facts.zig").Part, paid: ?*@import("../check/constrain.zig").Paid) anyerror!flow.Result {
    const record = t.closures[0];
    const overflow = checks or safe.proves(q, h.owner, edition);
    if (t.closures.len != 1 or t.opaque_defs.len != 1) return error.GapNestedFuture;
    const def = t.opaque_defs[0];
    const result = ts.get(declared);
    if (result != .alias or result.alias.def != def.def or ts.tag(def.ty) != .coroutine) return error.GapFutureDefinition;
    if (ts.tag(record.return_ty) == .ref or t.annotations.len != 0) return error.GapFutureRegions;
    var facts = try @import("facts.zig").collect(a, ts, q, cache, h, t, record.return_ty);
    facts.paid = paid;
    if (part == .instance) facts.part = part;
    try facts.linear.deferred(record.captures);
    try configure(a, ts, q, &facts);
    const b = try @import("mod.zig").withFacts(a, ts, h, t, record.return_ty, edition, overflow, facts);
    const proved = try safe.guard(a, ts, q, h.owner, edition, &b);
    if (proved == .fault) return .{ .fault = proved.fault };
    const checked = try flow.finish(a, ts, &proved.body, q, facts);
    if (checked == .fault) return checked;
    const machines = try flow.coroutine.future(a, ts, &checked.body);
    const parent = try constructor(a, ts, &b, def.ty, record.captures);
    if (children) |list| try list.appendSlice(a, &.{ machines.resume_body, machines.drop_body });
    return parent;
}

const Facts = @import("facts.zig").Facts;

fn configure(a: A, ts: ty.Types, q: anytype, facts: *Facts) !void {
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

pub fn capture(s: anytype, o: hir.Origin) !void {
    for (s.facts.captured) |c| {
        const i = @backingInt(c.local);
        if (c.mode != .by_value or c.path.len != 0 or c.ty != s.t.local_ty[i]) return error.GapBlockCapture;
        switch (s.ts.tag(c.ty)) {
            .prim, .fn_def, .fn_ptr, .ptr => {},
            else => return error.GapBlockCaptureDrop,
        }
        s.map[i] = try s.local(c.ty, s.facts.mutable[i], s.h.locals[i].name, s.h.locals[i].origin);
    }
    if (s.facts.context) |ctx| s.context = try s.local(ctx, true, .empty, o);
}

pub fn block(a: A, ts: ty.Types, q: anytype, h: *const hir.Body, t: *const typed.Typed, cl: *const hir.Closure, edition: ids.Edition, checks: bool, parent: Facts, children: ?*std.ArrayList(g.Body)) anyerror!?flow.Fault {
    var facts = parent;
    const overflow = checks or safe.proves(q, h.owner, edition);
    const record = t.closures[facts.closures.get(cl.def) orelse return error.GapClosureInfo];
    if (cl.params.len != 0 or record.resume_ty != T.unit) return error.GapBlockParameters;
    if (ts.tag(record.return_ty) == .ref or t.annotations.len != 0) return error.GapFutureRegions;
    facts.captured = record.captures;
    switch (cl.kind) {
        .gen_block => facts.generator = true,
        .async_block => try configure(a, ts, q, &facts),
        else => return error.GapCoroutineKind,
    }
    var view = h.*;
    view.owner = cl.def;
    view.params = &.{};
    view.value = cl.body;
    const b = try @import("mod.zig").withFacts(a, ts, &view, t, record.return_ty, edition, overflow, facts);
    // Destruction of the enclosing value requires a cancellation entry.
    for (b.blocks) |bb| if (bb.terminator == .drop) return error.GapBlockDrop;
    const proved = try safe.guard(a, ts, q, h.owner, edition, &b);
    if (proved == .fault) return proved.fault;
    const checked = try flow.finish(a, ts, &proved.body, q, facts);
    if (checked == .fault) return checked.fault;
    const machines = if (facts.generator) try flow.coroutine.generator(a, ts, &checked.body, record.yield_ty) else try flow.coroutine.future(a, ts, &checked.body);
    if (children) |list| try list.appendSlice(a, &.{ machines.resume_body, machines.drop_body });
    return null;
}

fn constructor(a: A, ts: ty.Types, b: *const g.Body, t: T, captures: []const typed.Capture) !flow.Result {
    const o = b.blocks[0].origin;
    if (b.args != captures.len + 1) return error.GapAsyncCaptureCount;
    const locals = try a.dupe(g.LocalInfo, b.locals[0..b.args]);
    locals[0].ty = t;
    const operands = try a.alloc(g.Operand, captures.len);
    for (operands, captures, 1..) |*op, cap, i| {
        if (cap.mode != .by_value or cap.ty != locals[i].ty or cap.path.len != 0) return error.GapAsyncCapture;
        op.* = .{ .move = .of(@fromBackingInt(@as(u32, @intCast(i)))) };
    }
    const c = ts.get(t).coroutine;
    const r: g.Rvalue = .{ .aggregate = .{ .kind = .{ .coroutine = .{ .def = c.def, .args = c.args } }, .fields = .{ .len = @intCast(operands.len) } } };
    const graph: g.Body = .{
        .phase = .built,
        .owner = b.owner,
        .args = @intCast(operands.len),
        .locals = locals,
        .blocks = try a.dupe(g.BlockInfo, &.{.{ .origin = o, .statements = .{ .len = 1 }, .terminator = .return_ }}),
        .statements = try a.dupe(g.Statement, &.{.{ .assign = .{ .place = .of(.ret), .value = r } }}),
        .statement_origins = try a.dupe(hir.Origin, &.{o}),
        .operands = operands,
        .projections = &.{},
        .targets = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    return flow.lower(a, ts, &graph);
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
