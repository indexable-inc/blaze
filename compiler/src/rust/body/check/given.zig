//! `using` parameters come last in a signature, and no caller writes them: a
//! call takes each from the values that `with name = value` and the caller's
//! own `using` clause put in scope, by type. As a value (`fn(A, &Log)`,
//! `F: Fn(A, &Log)`) a function shows them as ordinary parameters.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const h = @import("../hir.zig");
const Def = @import("../../ids.zig").Def;
const eq = @import("../../types/relate.zig").eq;
const ops = @import("ops.zig");
const T = ty.Term;

pub fn supported(comptime C: type) bool {
    return @hasField(@typeInfo(C).pointer.child, "given");
}

/// The rows of `call` in a list sorted by call.
pub fn of(rows: anytype, call: h.Expr) @TypeOf(rows) {
    const Row = @typeInfo(@TypeOf(rows)).pointer.child;
    const range = std.sort.equalRange(Row, rows, call, struct {
        fn order(key: h.Expr, row: Row) std.math.Order {
            return std.math.order(@backingInt(key), @backingInt(row.call));
        }
    }.order);
    return rows[range[0]..range[1]];
}

/// How many of the last parameters of `d` no caller writes.
pub fn implicit(c: anytype, d: Def) !u32 {
    return if (comptime supported(@TypeOf(c))) (try c.q.signature(d)).implicit else 0;
}

/// Takes the last parameters of a call from its scope.
pub fn fill(c: anytype, call: h.Expr, params: []const ty.Arg) !void {
    if (comptime !supported(@TypeOf(c))) return;
    const rows = of(c.b.capabilities, call);
    const taken = try c.a.alloc(bool, rows.len);
    @memset(taken, false);
    for (params) |param| {
        const i = try find(c, call, param.term(), rows) orelse return c.fault(call, .missing_capability, param.term(), .err);
        // One value cannot stand for two parameters: the callee tells them apart.
        if (taken[i]) return c.fault(call, .ambiguous_capability, param.term(), .err);
        taken[i] = true;
        try c.given.append(c.a, .{ .call = call, .value = rows[i].value });
        const own = try c.expr(rows[i].value, null);
        const p = c.ts.get(c.table.shallow(param.term()));
        var from = own;
        if (p == .ref and c.ts.tag(own) != .ref) {
            from = try ops.reference(c.ts, own, p.ref.mutability);
            try c.adjust(rows[i].value, .{ .borrow = .{ .mutability = p.ref.mutability, .two_phase = false } }, from);
        }
        _ = try ops.coerce(c, rows[i].value, from, param.term());
    }
    // An expression that no parameter takes is never evaluated.
    for (rows, taken) |row, used| if (!used) {
        c.expr_ty[@backingInt(row.value)] = .unit;
    };
}

/// Rows go from the innermost scope out; the first scope with a match decides.
fn find(c: anytype, call: h.Expr, param: T, rows: anytype) !?usize {
    var found: ?usize = null;
    for (rows, 0..) |row, i| {
        if (found) |j| if (rows[j].scope != row.scope) return j;
        const local = c.b.exprs[@backingInt(row.value)].local;
        if (!try fits(c, param, c.local_ty[@backingInt(local)])) continue;
        if (found != null) return c.fault(call, .ambiguous_capability, param, .err);
        found = i;
    }
    return found;
}

fn fits(c: anytype, param: T, value: T) !bool {
    const a = c.table.shallow(param);
    const b = c.table.shallow(value);
    const x = c.ts.get(a);
    const y = c.ts.get(b);
    if (x != .ref and y == .ref) return false;
    if (x == .ref and y == .ref and x.ref.mutability == .mut and y.ref.mutability == .not) return false;
    const snap = c.table.snapshot();
    defer c.table.rollback(snap);
    return eq(&c.table, if (x == .ref) x.ref.ty else a, if (y == .ref) y.ref.ty else b);
}
