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

/// The function whose body is checked makes a value of `kind`: `written` is what the future gives, or what each turn of
/// the walk gets. Gives the type of the body, which for a walk is `()`.
pub fn function(c: anytype, opaque_def: Def, written: T, kind: Kind) anyerror!T {
    const said = try declared(c, written);
    if (kind == .async_gen or kind == .plain) return error.GapCoroutineKind;
    const each: T = if (kind == .gen) said else .unit;
    const output: T = if (kind == .gen) .unit else said;
    const owner = c.b.owner;
    const value = try c.ts.make(.{ .coroutine = .{ .def = owner, .args = try identity(c) } });
    try c.hidden.append(c.a, .{ .def = opaque_def, .ty = value });
    const sig = try c.ts.make(.{ .sig = .{
        .tys = try c.ts.list(&.{.of(.ty, output)}),
        .flags = .{},
        .abi = .empty,
    } });
    const inputs = c.ts.items(c.ts.field(try fold.erase(c.ts, (try query.outline(c.q, owner)).sig), .sig, .tys));
    if (inputs.len != c.b.params.len + 1) return error.BodySignatureArity;
    const captures = try c.a.alloc(typed.Capture, c.b.params.len);
    // Function arguments enter the future by value, even when unused.
    for (captures, c.b.params, inputs[0..captures.len]) |*cap, pat, input| {
        const p = c.b.pats[@backingInt(pat)];
        if (p != .bind or p.bind.mode.by_ref or p.bind.sub != .none) return error.AsyncParameterPattern;
        cap.* = .{ .local = p.bind.local, .mode = .by_value, .ty = try declared(c, input.term()), .path = &.{} };
    }
    try c.table.setCoroutine(owner, .{ .kind = kind, .resume_ty = .unit, .yield_ty = each, .output = output });
    try c.lambda.index.put(c.a, owner, c.lambda.closures.items.len);
    try c.lambda.closures.append(c.a, .{
        .def = owner,
        .signature = .{ .regions = 0, .sig = sig },
        .captures = captures,
        .kind = .fn_once,
        .coroutine = kind,
        .yield_ty = each,
        .return_ty = output,
    });
    c.suspension = .{ .kind = kind, .yield_ty = each };
    return output;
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
    const state = c.suspension orelse return c.fault(e, .yield_outside_walk, .err, .err);
    if (state.kind == .future) return c.fault(e, .yield_outside_walk, .err, .err);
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
    const value = try c.ts.make(.{ .coroutine = .{ .def = x.def, .args = subst } });
    var made: typed.Closure = if (x.kind == .async_closure)
        .{
            .def = x.def,
            .kind = .fn_once,
            .signature = .{
                .regions = 0,
                .sig = try c.ts.make(.{ .sig = .{
                    .tys = try c.ts.list(&.{.of(.ty, c.output)}),
                    .flags = .{},
                    .abi = .empty,
                } }),
            },
            .captures = &.{},
        }
    else
        out.*;
    made.coroutine = state.kind;
    made.resume_ty = state.resume_ty;
    made.yield_ty = if (state.yielded) state.yield_ty else .unit;
    made.return_ty = c.output;
    for ([_]?Def{ x.def, x.moved }) |name| if (name) |d|
        try c.table.setCoroutine(d, .{
            .kind = state.kind,
            .resume_ty = made.resume_ty,
            .yield_ty = made.yield_ty,
            .output = made.return_ty,
        });
    if (x.kind != .async_closure) {
        out.* = made;
        return value;
    }
    out.task = try c.a.dupe(typed.Closure, &.{made});
    var sig = c.ts.get(out.signature.sig).sig;
    const args = try c.a.dupe(ty.Arg, c.ts.items(sig.tys));
    args[args.len - 1] = .of(.ty, value);
    sig.tys = try c.ts.list(args);
    out.signature.sig = try c.ts.make(.{ .sig = sig });
    return c.ts.make(.{ .coroutine_closure = .{ .def = x.def, .args = subst } });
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
    const result = ts.items(ts.field(sig.sig, .sig, .tys))[2].term();
    const body = try @import("../lower/mod.zig").lower(a, &source, owner, symbols);
    var c: @import("mod.zig").Context(@TypeOf(&q)) = undefined;
    c.a = a;
    c.q = &q;
    c.ts = ts;
    c.b = &body;
    c.table = .init(a, ts, null);
    c.lambda = .{};
    c.hidden = .empty;
    c.pending = .empty;
    c.suspension = null;
    const output = try @import("opaque.zig").output(&c, result, sig.hides());
    try t.expectEqual(T.bool, output);
    try t.expectEqual(T.bool, (try c.lambda.get(owner)).return_ty);
    const captures = (try c.lambda.get(owner)).captures;
    try t.expectEqual(2, captures.len);
    try t.expect(ts.get(captures[0].ty) == .tuple);
    try t.expectEqual(T.bool, captures[1].ty);
    try t.expectEqual(2, body.exprs[@backingInt(body.value)].block.stmts.len);
    const future = c.hidden.items[0].ty;
    try t.expectEqual(owner, ts.field(future, .coroutine, .def));
    try t.expectEqual(T.bool, c.table.coroutines.get(owner).?.output);
    const f: h.Closure = .{
        .kind = .gen_block,
        .params = &.{},
        .body = body.value,
        .by_move = false,
        .ret = .none,
        .def = Def.fromRaw(90),
    };
    c.output = try c.fresh(.general);
    c.suspension = try begin(&c, &f, &.{});
    try t.expectEqual(T.unit, c.output);
    try t.expect(try eq(&c.table, c.suspension.?.yield_ty, .i32));
    var out = (try c.lambda.get(owner)).*;
    out.def = f.def;
    c.suspension.?.yielded = true;
    const value = try resultType(&c, &f, &out);
    try t.expectEqual(f.def, ts.field(value, .coroutine, .def));
    try t.expectEqual(T.i32, c.table.shallow(out.yield_ty));
    try t.expectEqual(T.unit, out.return_ty);
}
