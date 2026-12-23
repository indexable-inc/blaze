//! Only the token can select a constructor. Coercing a str value here would
//! also convert locals and let an unresolved parameter choose a type.
const hir = @import("../hir.zig");
const ids = @import("../../ids.zig");
const T = @import("../../types/ty.zig").Term;
const calls = @import("calls.zig");
const assoc = @import("associated.zig");
const solver = @import("../../types/solve/root.zig");

pub fn convert(c: anytype, e: hir.Expr, text: ids.Symbol, expected: ?T) anyerror!?T {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "literal")) return null;
    const want = c.table.shallow(expected orelse return null);
    const origin = c.b.expr_origins[@backingInt(e)];
    if (!@import("../../edition.zig").enabled(.modes, c.b.editionAt(origin))) return null;
    const k = c.ts.get(want);
    if (k == .ref and k.ref.mutability != .not) return null;
    const target = if (k == .ref) c.table.shallow(k.ref.ty) else want;
    if (c.ts.tag(target) != .adt) return null;
    if (enabled(c, e) and (k != .ref or c.b.passed(e) == .argument) and c.q.lang(.String) == c.ts.get(target).adt.def)
        return try from(c, e, try @import("ops.zig").reference(c.ts, .prim(.str), .not), target);
    if (!c.q.db.indexed) return error.MissingImplIndex;
    const def = try c.q.literal(c.ts.get(target).adt.def) orelse return null;
    const parent = c.q.parent(def) orelse return error.LiteralImplMissing;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    const m = try assoc.attempt(c, &s, e, target, .{ .parent = parent, .item = def, .is_trait = false }, false, true) orelse return null;
    const args = try c.table.resolve(m.args);
    const ft = try assoc.resolved(c, e, def, args);
    const tys = c.ts.items(c.ts.field(try calls.signature(c, def, args), .sig, .tys));
    const output = tys[tys.len - 1].term();
    const result = if (k == .ref and c.ts.tag(output) != .ref) try @import("ops.zig").reference(c.ts, output, .not) else output;
    if (result.isLocal() or ft.isLocal() or c.ts.flags(ft).has_param) return error.GapOpenLiteralConstructor;
    const above = c.q.db.above orelse return error.GapLiteralEvaluator;
    if (try above.literal(c.q, c.b.owner, ft, result, text)) |message| {
        return c.add(.{ .origin = origin, .code = .literal_panic, .name = message });
    }
    return result;
}

fn enabled(c: anytype, e: hir.Expr) bool {
    return c.const_context == .not and c.b.editionAt(c.b.expr_origins[@backingInt(e)]) == .blaze2027;
}

pub const Vector = struct { target: T, elem: T };

pub fn vector(c: anytype, e: hir.Expr, expected: ?T) ?Vector {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "literal")) return null;
    const want = c.table.shallow(expected orelse return null);
    const k = c.ts.get(want);
    if (k != .adt or !enabled(c, e)) return null;
    if (k.adt.def != (c.q.db.literal_items.get(.Vec) orelse return null)) return null;
    const args = c.ts.items(k.adt.args);
    if (args.len == 0 or args[0].sort != .ty) return null;
    return .{ .target = want, .elem = args[0].term() };
}

/// Flow emits an ordinary call so effect inference follows its implementation.
fn runtime(c: anytype, e: hir.Expr, def: ids.Def, args: T, input: T, target: T, repeat: bool) anyerror!T {
    if ((try c.q.generics(def)).count() != c.ts.items(args).len) return c.fault(e, .mismatched_types, input, target);
    const sig = c.ts.get(try calls.signature(c, def, args)).sig;
    const tys = c.ts.items(sig.tys);
    const eq = @import("../../types/relate.zig").eq;
    if (sig.flags.is_unsafe or sig.flags.variadic or tys.len != @as(usize, if (repeat) 3 else 2) or
        (repeat and tys[1].term() != T.usize) or !try eq(&c.table, tys[0].term(), input) or
        !try eq(&c.table, tys[tys.len - 1].term(), target))
        return c.fault(e, .mismatched_types, input, target);
    try calls.bounds(c, e, def, args);
    c.resolution[@backingInt(e)] = .{ .item = .{ .def = def, .args = args, .runtime_literal = true } };
    return target;
}

pub fn from(c: anytype, e: hir.Expr, input: T, target: T) anyerror!T {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "literal")) return input;
    const def = c.q.db.literal_items.get(.from_fn) orelse return input;
    if (c.q.kind(def) != .assoc_fn) return input;
    const tr = c.q.parent(def) orelse return input;
    if (c.q.kind(tr) != .trait or (try c.q.generics(tr)).count() != 2) return input;
    const pred = try @import("operator.zig").between(c, tr, target, input);
    try c.pending.append(c.a, .{ .at = e, .pred = pred });
    return runtime(c, e, def, c.ts.get(pred).is_trait.args, input, target, false);
}

pub fn filled(c: anytype, e: hir.Expr, vec: Vector) anyerror!T {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "literal")) return error.BodyExpressionDispatch;
    const def = c.q.db.literal_items.get(.vec_from_elem) orelse return c.fault(e, .mismatched_types, vec.elem, vec.target);
    if (c.q.kind(def) != .fn_) return c.fault(e, .mismatched_types, vec.elem, vec.target);
    return runtime(c, e, def, try c.ts.list(&.{.of(.ty, vec.elem)}), vec.elem, vec.target, true);
}
