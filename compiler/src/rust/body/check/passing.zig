//! Classify once, when the argument meets its formal. Only Copy waits for writeback.
const h = @import("../hir.zig");
const typed = @import("../typed.zig");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const calls = @import("calls.zig");
const ops = @import("ops.zig");
const operator = @import("operator.zig");
const T = ty.Term;
const E = h.Expr;

fn named(c: anytype, e: E) ?ids.Symbol {
    var root = e;
    while (operator.beneath(c, root)) |base| root = base;
    const i = @backingInt(root);
    const r = c.resolution[i];
    if (r == .local) {
        const l = c.b.locals[@backingInt(r.local)];
        if (l.kind != .temp) return l.name;
    }
    if (c.b.exprs[i] == .path and r == .item and c.q.kind(r.item.def) == .static) return c.q.name(r.item.def);
    return null;
}

fn refuse(c: anytype, e: E, code: typed.Code, value: T, name: ids.Symbol) anyerror {
    return c.add(.{
        .origin = c.b.expr_origins[@backingInt(e)],
        .code = code,
        .a = try c.table.resolve(value),
        .name = name,
    });
}

pub fn checkKeeps(c: anytype) !void {
    for (c.keeps.items) |e| {
        const value = c.expr_ty[@backingInt(e)];
        if (named(c, e)) |name| {
            if (!try @import("closure.zig").copied(c, value)) switch (refuse(c, e, .unmarked_keep, value, name)) {
                error.Reported => {},
                else => |err| return err,
            };
        }
    }
    if (c.failures.items.len != 0) return error.Reported;
}

fn lend(c: anytype, e: E, value: T, m: ty.Mutability, again: bool) !T {
    if (m == .mut) try operator.mutateValue(c, e);
    const base = if (again) c.table.shallow(c.ts.field(value, .ref, .ty)) else value;
    if (again) try c.adjust(e, .{ .deref = null }, base);
    const t = try ops.reference(c.ts, base, m);
    try c.adjust(e, .{ .borrow = .{ .mutability = m, .two_phase = m == .mut } }, t);
    return t;
}

/// Borrow inside use_temp, before the temporary could take the value.
pub fn iteration(c: anytype, e: E, change: bool) anyerror!T {
    const v = try c.expr(e, null);
    if (v == T.err) return v;
    const k = c.ts.get(v);
    const m: ty.Mutability = if (change) .mut else if (k == .ref) k.ref.mutability else .not;
    return lend(c, e, v, m, k == .ref and k.ref.mutability == m);
}

/// False leaves the ordinary argument checker responsible for the expression.
pub fn apply(c: anytype, call: E, e: E, param: T, hint: T) anyerror!bool {
    const mark = c.b.passed(e) orelse return false;
    const callee = c.resolution[@backingInt(call)];
    if (callee == .item and c.q.kind(callee.item.def) == .constructor) return false;
    const formal = c.table.shallow(param);
    const f = c.ts.get(formal);
    const mutable = f == .ref and f.ref.mutability == .mut;
    switch (mark) {
        .iterated => {
            _ = try ops.coerceFrom(c, e, try iteration(c, e, false), formal, true);
            return true;
        },
        .argument => {
            if (f != .ref) {
                try c.keeps.append(c.a, e);
                return false;
            }
            if (mutable) {
                const v = try c.hinted(e, formal);
                if (named(c, e)) |name| return refuse(c, e, .unmarked_change, v, name);
                _ = try ops.coerce(c, e, v, formal);
                return true;
            }
        },
        .changed => {},
    }
    const suggested = c.ts.get(c.table.shallow(hint));
    const target: ?T = if (suggested == .ref)
        try calls.known(c, suggested.ref.ty)
    else if (f == .ref)
        try calls.known(c, f.ref.ty)
    else
        null;
    // A literal constructor can return the reference itself. Give it the full hint, as for a written borrow.
    const node = c.b.exprs[@backingInt(e)];
    const v = if (node == .borrow or (node == .lit and node.lit == .str and mark == .argument))
        try c.hinted(e, hint)
    else
        try ops.borrowedValue(c, e, target);
    if (v == T.err) return true;
    const k = c.ts.get(v);
    var actual: ?T = null;
    if (mark == .changed) {
        if (f == .ref and !mutable) return refuse(c, e, .needless_change, v, named(c, e) orelse .empty);
        const again = k == .ref and k.ref.mutability == .mut;
        actual = try lend(c, e, v, .mut, again);
    } else if (v != T.never) {
        const u = c.table.shallow(f.ref.ty);
        if (k != .ref or (c.ts.tag(u) == .infer and ops.pendingSize(c, u) and try calls.unsized(c, k.ref.ty)))
            actual = try lend(c, e, v, .not, false);
    }
    _ = try ops.coerceFrom(c, e, actual orelse v, formal, actual != null);
    return true;
}
