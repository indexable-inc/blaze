const ty = @import("../ty.zig");
const Def = @import("../../ids.zig").Def;
const tree = @import("../../syntax/tree.zig");
const Error = @import("../../items/query.zig").Error;
const cache = @import("../../items/cache.zig");

pub fn literal(q: anytype, value: ty.Term, ts: ty.Types) !?ty.Term {
    if (comptime !@hasDecl(@TypeOf(q.*), "expectConst")) return null;
    const v = ts.get(value).ct_unevaluated;
    switch (q.kind(v.def)) {
        .anon_const => {},
        .const_, .assoc_const => if (v.args != ty.Term.no_args) return null,
        else => return null,
    }
    // Only closed expressions are cached. A reference to a parameter
    // stops evaluation even when the caller has supplied a substitution.
    return scalar(q, v.def);
}

fn scalar(q: anytype, d: Def) Error!?ty.Term {
    if (q.stack.items.len >= 96) return q.fail(d, "constant definition depth");
    return (try cache.ask(q, d, .scalar, ?ty.Term, compute)).*;
}

fn compute(q: anytype, d: Def) Error!?ty.Term {
    const n = if (q.kind(d) == .anon_const) q.row(d).place.node else switch (q.node(d)) {
        .item_const => |x| x.value,
        else => return null,
    };
    if (n == .none) return null;
    return expression(q, d, n, try q.typeOf(d), 0);
}

fn expression(q: anytype, d: Def, n: tree.Index, expected: ty.Term, depth: u8) Error!?ty.Term {
    if (depth == 96) return q.fail(d, "constant expression depth");
    const tr = &q.source(d).tree;
    switch (tr.get(n)) {
        .arg_const => |x| return expression(q, d, x.value, expected, depth + 1),
        .expr_paren => |x| return expression(q, d, x.value, expected, depth + 1),
        .block => |b| {
            if (b.kind != .plain or b.stmts.len != 1 or b.attrs.len != 0 or b.label != .none) return null;
            const stmt = tr.get(tr.list(b.stmts)[0]);
            if (stmt != .stmt_expr or stmt.stmt_expr.semi != .no or stmt.stmt_expr.attrs.len != 0) return null;
            return expression(q, d, stmt.stmt_expr.value, expected, depth + 1);
        },
        .expr_path => |x| {
            const p = q.path(d, x.path) orelse return null;
            if (p.unresolved != 0 or p.res != .def or q.kind(p.res.def) != .const_) return null;
            const target = p.res.def;
            if ((try q.generics(target)).count() != 0) return null;
            if (try q.typeOf(target) != expected) return q.fail(d, "E0308");
            return scalar(q, target);
        },
        .expr_binary => |x| {
            if (expected != ty.Term.usize) return null;
            const left = try expression(q, d, x.lhs, expected, depth + 1) orelse return null;
            const right = try expression(q, d, x.rhs, expected, depth + 1) orelse return null;
            const a = small(q.types, left) orelse return null;
            const b = small(q.types, right) orelse return null;
            // Target width isn't part of the item query. Fold only
            // results identical on 16-, 32- and 64-bit targets.
            const result: u64 = switch (x.op) {
                .add => a + b,
                .mul => a * b,
                .sub => if (a >= b) a - b else return q.fail(d, "E0080"),
                .div => if (b != 0) a / b else return q.fail(d, "E0080"),
                .rem => if (b != 0) a % b else return q.fail(d, "E0080"),
                .bit_and => a & b,
                .bit_or => a | b,
                .bit_xor => a ^ b,
                .shl, .shr, .eq, .ne, .lt, .le, .gt, .ge, .and_, .or_ => return null,
            };
            if (result > 65535) return null;
            return try q.types.make(.{ .ct_int = .{ .ty = expected, .w0 = @intCast(result), .w1 = 0, .w2 = 0, .w3 = 0 } });
        },
        .lit => {},
        .expr_unary => |x| if (x.op != .neg or tr.tag(x.value) != .lit) return null,
        else => return null,
    }
    var ctx: @import("../../items/context.zig").Context = .{};
    return try @import("../../items/lower.zig").constant(q, d, &ctx, n, expected);
}

fn small(ts: ty.Types, t: ty.Term) ?u64 {
    const v = ts.get(t).ct_int;
    return if (v.w1 | v.w2 | v.w3 == 0 and v.w0 <= 65535) v.w0 else null;
}

test "rust.types.solve scalar array lengths" {
    const t = @import("std").testing;
    const check = @import("source_test.zig").check;
    try t.expect(try check("fn f()->[u8;{2*3}]{[0;6]}") == null);
    try t.expect(try check("fn f()->[u8;M]{[0;6]} const N:usize=2; const M:usize=(N+1)*N;") == null);
    try t.expect(try check("fn f()->[u8;{2*3}]{[0;5]}") == .mismatched_types);
    try t.expectError(error.Reported, check("fn f()->[u8;M]{[0;1]} const M:usize=1/0;"));
    try t.expectError(error.Cycle, check("fn f()->[u8;M]{[0;1]} const M:usize=M+1;"));
}
