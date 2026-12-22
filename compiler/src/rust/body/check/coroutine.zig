//! Yield and resume types belong to the nearest closure boundary. An async
//! closure returns a coroutine whose own return type is the body output.
const h = @import("../hir.zig");
const typed = @import("../typed.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const query = @import("../../types/query.zig");
const eq = @import("../../types/relate.zig").eq;
const Def = @import("../../ids.zig").Def;
const declared = @import("opaque.zig").declared;
const T = ty.Term;
const Kind = query.Coroutine.Kind;

pub const Frame = struct {
    yield_ty: T = .unit,
    resume_ty: T = .unit,
    kind: Kind,
    yielded: bool = false,
};

fn identity(c: anytype) !T {
    return fold.erase(c.ts, try c.q.identity(c.b.owner));
}

pub fn function(c: anytype, opaque_def: Def, written: T) anyerror!void {
    const output = try declared(c, written);
    const owner = c.b.owner;
    const value = try c.ts.make(.{ .coroutine = .{ .def = owner, .args = try identity(c) } });
    try c.hidden.append(c.a, .{ .def = opaque_def, .ty = value });
    const sig = try c.ts.make(.{ .sig = .{
        .tys = try c.ts.list(&.{.of(.ty, output)}),
        .flags = .{},
        .abi = .empty,
    } });
    const inputs = c.ts.items(c.ts.get(try fold.erase(c.ts, (try c.q.signature(owner)).sig)).sig.tys);
    if (inputs.len != c.b.params.len + 1) return error.BodySignatureArity;
    const captures = try c.a.alloc(typed.Capture, c.b.params.len);
    // Function arguments enter the future by value, even when unused.
    for (captures, c.b.params, inputs[0..captures.len]) |*cap, pat, input| {
        const p = c.b.pats[@backingInt(pat)];
        if (p != .bind or p.bind.mode.by_ref or p.bind.sub != .none) return error.AsyncParameterPattern;
        cap.* = .{ .local = p.bind.local, .mode = .by_value, .ty = try declared(c, input.term()), .path = &.{} };
    }
    try c.lambda.coroutines.put(c.a, owner, .future);
    try c.table.coroutines.put(c.table.a, owner, .{ .kind = .future, .resume_ty = .unit, .yield_ty = .unit, .output = output });
    try c.lambda.index.put(c.a, owner, c.lambda.closures.items.len);
    try c.lambda.closures.append(c.a, .{
        .def = owner,
        .signature = .{ .regions = 0, .sig = sig },
        .captures = captures,
        .kind = .fn_once,
        .coroutine = .future,
        .return_ty = output,
    });
    c.suspension = .{ .kind = .future };
}

pub fn begin(c: anytype, x: *const h.Closure, args: []const ty.Arg) anyerror!?Frame {
    switch (x.kind) {
        .closure => return null,
        .async_closure, .async_block => return .{ .kind = .future },
        .gen_block, .async_gen_block => {
            if (!try eq(&c.table, c.output, .unit))
                return c.fault(x.body, .mismatched_types, c.output, .unit);
            c.output = .unit;
            return .{
                .kind = if (x.kind == .gen_block) .gen else .async_gen,
                .yield_ty = try c.fresh(.general),
            };
        },
        .coroutine => {
            if (x.params.len > 1) return c.fault(x.body, .argument_count, .err, .err);
            return .{
                .kind = .plain,
                .yield_ty = try c.fresh(.general),
                .resume_ty = if (x.params.len == 1) args[0].term() else .unit,
            };
        },
    }
}

pub fn yieldValue(c: anytype, e: h.Expr, v: h.Opt(h.Expr)) anyerror!T {
    const state = c.suspension orelse return error.YieldOutsideCoroutine;
    if (state.kind == .future) return error.YieldInAsync;
    const target = state.yield_ty;
    const resume_ty = state.resume_ty;
    c.suspension.?.yielded = true;
    if (v.unwrap()) |value| {
        _ = try c.expr(value, target);
    } else if (!try eq(&c.table, .unit, target)) {
        return c.fault(e, .mismatched_types, .unit, target);
    }
    return resume_ty;
}

pub fn resultType(c: anytype, x: *const h.Closure, out: *typed.Closure) anyerror!T {
    const subst = try identity(c);
    const state = c.suspension orelse return c.ts.make(.{ .closure = .{ .def = x.def, .args = subst } });
    try c.lambda.coroutines.put(c.a, x.def, state.kind);
    out.coroutine = state.kind;
    out.resume_ty = state.resume_ty;
    out.yield_ty = if (state.yielded) state.yield_ty else .unit;
    out.return_ty = c.output;
    try c.table.coroutines.put(c.table.a, x.def, .{ .kind = state.kind, .resume_ty = out.resume_ty, .yield_ty = out.yield_ty, .output = out.return_ty });
    const value = try c.ts.make(.{ .coroutine = .{ .def = x.def, .args = subst } });
    if (x.kind != .async_closure) return value;
    var sig = c.ts.get(out.signature.sig).sig;
    const args = try c.a.dupe(ty.Arg, c.ts.items(sig.tys));
    args[args.len - 1] = .of(.ty, value);
    sig.tys = try c.ts.list(args);
    out.signature.sig = try c.ts.make(.{ .sig = sig });
    return c.ts.make(.{ .coroutine_closure = .{ .def = x.def, .args = subst } });
}

// The global item database cannot query the body that is currently inferring
// these terms. Only dispatch on local definitions known to this checker.
pub fn prove(c: anytype, pred: T) anyerror!?bool {
    if (c.lambda.coroutines.count() == 0) return null;
    const goal = c.ts.get(pred);
    const args = c.ts.items(switch (goal) {
        .is_trait => |g| if (g.regions == 0 and g.polarity == .positive and g.constness == .not) g.args else return null,
        .is_projection => |g| if (g.regions == 0 and g.term.sort == .ty) g.args else return null,
        else => return null,
    });
    if (args.len == 0) return null;
    const self = c.ts.get(c.table.shallow(args[0].term()));
    const def = switch (self) {
        inline .coroutine, .coroutine_closure => |f| f.def,
        else => return null,
    };
    const kind = c.lambda.coroutines.get(def) orelse return null;
    const closure = try c.lambda.get(def);
    const projection = goal == .is_projection;
    const tr = if (projection) c.q.parent(goal.is_projection.def) orelse return null else goal.is_trait.trait;
    const lang = c.q.langOf(tr) orelse return null;
    const item = if (projection) c.q.langOf(goal.is_projection.def) else null;
    if (self == .coroutine_closure) {
        const requested: ty.ClosureKind = switch (lang) {
            .async_fn => .fn_,
            .async_fn_mut => .fn_mut,
            .async_fn_once => .fn_once,
            else => return null,
        };
        if (item == .call_ref_future) {
            if (args.len != 3 or args[2].sort != .region) return error.AsyncClosureArguments;
        } else if (args.len != 2) return error.AsyncClosureArguments;
        if (@backingInt(closure.kind) > @backingInt(requested)) return false;
        const sig = c.ts.items(c.ts.get(closure.signature.sig).sig.tys);
        const input = try c.ts.make(.{ .tuple = .{ .elems = try c.ts.list(sig[0 .. sig.len - 1]) } });
        if (!try eq(&c.table, args[1].term(), input)) return false;
        if (!projection) return true;
        const term = switch (item orelse return error.AsyncClosureProjection) {
            .async_fn_once_output => closure.return_ty,
            .call_once_future, .call_ref_future => sig[sig.len - 1].term(),
            else => return error.AsyncClosureProjection,
        };
        return try eq(&c.table, goal.is_projection.term.term(), term);
    }
    const expected: @import("../../types/query.zig").LangItem = switch (kind) {
        .future => .future_trait,
        .gen => .iterator,
        .async_gen => .async_iterator,
        .plain => .coroutine,
    };
    if (lang != expected) return null;
    if (kind == .plain) {
        if (args.len != 2) return error.CoroutineArguments;
        if (!try eq(&c.table, args[1].term(), closure.resume_ty)) return false;
    } else if (args.len != 1) return error.CoroutineArguments;
    if (!projection) return true;
    const term = switch (kind) {
        .future => if (item == .future_output) closure.return_ty else return error.AsyncOutputProjection,
        .gen, .async_gen => closure.yield_ty,
        .plain => switch (item orelse return error.CoroutineProjection) {
            .coroutine_yield => closure.yield_ty,
            .coroutine_return => closure.return_ty,
            else => return error.CoroutineProjection,
        },
    };
    return try eq(&c.table, goal.is_projection.term.term(), term);
}

test "rust.body async return and generator suspension have separate outputs" {
    const std = @import("std");
    const fixture = @import("../../items/fixture.zig");
    const items = @import("../../items/mod.zig");
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../../symbols.zig").Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const source = try fixture.parse(a, symbols,
        \\#[lang="sized"] trait S {}
        \\#[lang="future_trait"] trait F { #[lang="future_output"] type O; }
        \\async fn f((_,_):(u8,u8), _:bool) -> bool { true }
    );
    var db = try items.Database(fixture.Crate).init(a, symbols, ts.global, &.{&source}, &.{source.count()}, 1, null);
    var q = db.worker(a, 0);
    const owner = source.named("f");
    const sig = try q.signature(owner);
    const result = ts.items(ts.get(sig.sig).sig.tys)[2].term();
    const body = try @import("../lower/mod.zig").lower(a, &source, owner, symbols);
    var c: @import("mod.zig").Context(@TypeOf(&q)) = undefined;
    c.a = a;
    c.q = &q;
    c.ts = ts;
    c.b = &body;
    c.table = .init(a, ts);
    c.lambda = .{};
    c.hidden = .empty;
    c.pending = .empty;
    c.suspension = null;
    const output = try @import("opaque.zig").output(&c, result, sig.is_async);
    try t.expectEqual(T.bool, output);
    try t.expectEqual(T.bool, (try c.lambda.get(owner)).return_ty);
    const captures = (try c.lambda.get(owner)).captures;
    try t.expectEqual(2, captures.len);
    try t.expect(ts.get(captures[0].ty) == .tuple);
    try t.expectEqual(T.bool, captures[1].ty);
    try t.expectEqual(2, body.exprs[@backingInt(body.value)].block.stmts.len);
    const future = c.hidden.items[0].ty;
    try t.expectEqual(owner, ts.get(future).coroutine.def);
    const target = try c.fresh(.general);
    const goal = try ts.make(.{ .is_projection = .{
        .def = q.lang(.future_output).?,
        .regions = 0,
        .args = try ts.list(&.{.of(.ty, future)}),
        .term = .of(.ty, target),
    } });
    try t.expect((try prove(&c, goal)) == true);
    try t.expectEqual(T.bool, c.table.shallow(target));
    const f: h.Closure = .{ .kind = .gen_block, .params = &.{}, .body = body.value, .by_move = false, .ret = .none, .def = Def.fromRaw(90) };
    c.output = try c.fresh(.general);
    c.suspension = try begin(&c, &f, &.{});
    try t.expectEqual(T.unit, c.output);
    try t.expect(try eq(&c.table, c.suspension.?.yield_ty, .i32));
    var out = (try c.lambda.get(owner)).*;
    out.def = f.def;
    c.suspension.?.yielded = true;
    const value = try resultType(&c, &f, &out);
    try t.expectEqual(f.def, ts.get(value).coroutine.def);
    try t.expectEqual(T.i32, c.table.shallow(out.yield_ty));
    try t.expectEqual(T.unit, out.return_ty);
}
