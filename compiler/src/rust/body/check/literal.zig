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
        c.failure = .{ .origin = origin, .code = .literal_panic, .name = message };
        return error.Reported;
    }
    return result;
}
