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

pub fn family(a: A, ts: ty.Types, q: anytype, h: *const hir.Body, t: *const typed.Typed, declared: T, edition: ids.Edition, overflow: bool, children: ?*std.ArrayList(g.Body)) anyerror!flow.Result {
    const record = t.closures[0];
    if (t.closures.len != 1 or t.opaque_defs.len != 1) return error.GapNestedFuture;
    const def = t.opaque_defs[0];
    const result = ts.get(declared);
    if (result != .alias or result.alias.def != def.def or ts.tag(def.ty) != .coroutine) return error.GapFutureDefinition;
    if (ts.tag(record.return_ty) == .ref or t.annotations.len != 0) return error.GapFutureRegions;
    var facts = try @import("facts.zig").collect(a, ts, q, h, t, record.return_ty);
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
    const b = try @import("mod.zig").withFacts(a, ts, h, t, record.return_ty, edition, overflow, facts);
    const checked = try flow.finish(a, ts, &b, q, facts);
    if (checked == .fault) return checked;
    const machines = try flow.coroutine.future(a, ts, &checked.body);
    const parent = try constructor(a, ts, &b, def.ty, record.captures);
    if (children) |list| try list.appendSlice(a, &.{ machines.resume_body, machines.drop_body });
    return parent;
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

test "rust.flow async context on initial poll and after pending" {
    const rust = @import("../../mod.zig");
    const Fixture = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\async fn f()->bool { true.await }
            \\async fn immediate()->bool {true}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {}
            \\#[lang="future_trait"] trait F { #[lang="future_output"] type O; }
            \\#[lang="pin"] struct Holder<T>(T);
            \\#[lang="Context"] struct Task;
            \\enum Step { #[lang="Ready"] Done(bool), #[lang="Pending"] Wait }
            \\#[lang="into_future"] fn start(x:bool)->bool { x }
            \\#[lang="poll"] fn advance(x:Holder<&mut bool>,t:&mut Task)->Step {loop{}}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const fixture = @import("../../items/fixture.zig");
    const names = try fixture.parse(a, symbols, try Fixture.read(a, ""));
    var db = try rust.items.Database(fixture.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.count()}, 1);
    var q = db.worker(a, 0);
    try q.buildIndex();
    for ([_]ids.Def{ names.named("f"), names.named("immediate") }, 0..) |owner, i| {
        const h = try rust.body.lower(a, &names, owner, symbols);
        const t = try rust.body.check(a, ts, &q, &h, .rust2024);
        const sig = try q.signature(owner);
        const output = ts.items(ts.get(sig.sig).sig.tys)[0].term();
        var children: std.ArrayList(g.Body) = .empty;
        const parent = try flow.family(a, ts, &q, &h, &t, output, .rust2024, true, &children);
        try std.testing.expect(parent == .body);
        try std.testing.expectEqual(0, parent.body.args);
        try std.testing.expectEqual(2, children.items.len);
        const resume_body = children.items[0];
        try std.testing.expectEqual(2, resume_body.args);
        try std.testing.expectEqual(1, children.items[1].args);
        try std.testing.expectEqual(@as(usize, 4) - i, resume_body.blocks[0].terminator.switch_int.targets.len);
        for (children.items) |child| try flow.validate(&child);
    }
}
