//! A path without its type: `.Name`, `.name(x)`, `.Name { a }`, `.{ a }`.
//! The type is the one already expected at that place. Its variants, inherent
//! constants and inherent functions are the only candidates: no trait and no
//! other type is searched, and an unknown type is refused, never guessed.
const hir = @import("../../body/hir.zig");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const solver = @import("../../types/solve/root.zig");
const assoc = @import("../../body/check/associated.zig");
const calls = @import("../../body/check/calls.zig");
const visible = @import("../../body/visibility.zig").visible;
const eq = @import("../../types/relate.zig").eq;
const T = ty.Term;

/// Whether an expression takes its type from its place.
pub fn omitted(b: *const hir.Body, e: hir.Expr) bool {
    return switch (b.exprs[@backingInt(e)]) {
        .path => |p| p.base == .expected,
        .struct_ => |x| x.path.base == .expected,
        .call => |x| switch (b.exprs[@backingInt(x.callee)]) {
            .path => |p| p.base == .expected,
            else => false,
        },
        else => false,
    };
}

/// The constant that `S { .. }` uses for a field without a written value.
pub fn default(q: anytype, field: ids.Def) !?ids.Def {
    if (comptime !@hasDecl(@TypeOf(q.*), "find")) return error.DefaultFields;
    const node = q.node(field).field.default;
    return if (node == .none) null else q.find(field, node) orelse error.DefaultFieldConstant;
}

fn known(c: anytype, origin: hir.Origin, expected: ?T) !T {
    var t = c.table.shallow(expected orelse return c.report(origin, .write_the_type, .err, .err));
    if (c.ts.tag(t) == .infer) {
        try calls.solve(c, false);
        t = c.table.shallow(t);
    }
    if (c.ts.tag(t) == .infer) return c.report(origin, .write_the_type, t, .err);
    return t;
}

/// The struct, or the enum that has the variant `rest` names.
pub fn adt(c: anytype, origin: hir.Origin, rest: []const ids.Symbol, expected: ?T) !T {
    const t = try known(c, origin, expected);
    const k = c.ts.get(t);
    if (k == .adt) {
        const a = try c.q.adt(k.adt.def);
        if (rest.len == 0 and a.kind != .enum_) return t;
        if (rest.len == 1 and a.kind == .enum_)
            for (a.variants) |v| if (c.q.name(v.def) == rest[0]) return t;
    }
    return c.report(origin, .no_such_member, t, .err);
}

pub fn value(c: anytype, e: hir.Expr, rest: []const ids.Symbol, expected: ?T) !T {
    const origin = c.b.expr_origins[@backingInt(e)];
    const t = try known(c, origin, expected);
    const name = rest[0];
    const k = c.ts.get(t);
    if (k == .adt and c.q.kind(k.adt.def) == .enum_) {
        if (try assoc.constructor(c, e, k.adt.def, k.adt.args, name)) |v| return v;
    }
    if (k == .param or k == .alias) return c.report(origin, .no_such_member, t, .err);
    if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    var found: ?assoc.Candidate = null;
    var hidden = false;
    for (c.q.inherentImpls(.of(c.ts, t))) |parent| for (c.q.children(parent)) |item| {
        if (c.q.name(item) != name or !assoc.isValue(c.q, item)) continue;
        const candidate: assoc.Candidate = .{ .parent = parent, .item = item, .is_trait = false };
        if (try assoc.attempt(c, &s, e, t, candidate, false, false) == null) continue;
        if (!try visible(c.q, item, c.b.owner)) {
            hidden = true;
            continue;
        }
        if (found != null) return c.report(origin, .ambiguous_method, t, .err);
        found = candidate;
    };
    const item = found orelse return c.report(origin, if (hidden) .private else .no_such_member, t, .err);
    const m = try assoc.attempt(c, &s, e, t, item, false, true) orelse return error.AssociatedProbeChanged;
    const v = try assoc.resolved(c, e, item.item, m.args);
    const made = if (c.q.kind(item.item) == .assoc_fn) blk: {
        const tys = c.ts.items(c.ts.get(try calls.signature(c, item.item, m.args)).sig.tys);
        break :blk tys[tys.len - 1].term();
    } else v;
    // The member must give this very type: a coercion would hide a wrong one.
    if (!c.ts.flags(made).has_alias and !try eq(&c.table, made, t)) return c.report(origin, .mismatched_types, made, t);
    return v;
}
