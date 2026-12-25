//! match (&a, &b) { (l, r) => if *l OP *r { true } else { failed(source, l, r) } }
const std = @import("std");
const ids = @import("../../ids.zig");
const I = @import("../../syntax/tree.zig").Index;
const h = @import("../hir.zig");
const mod = @import("mod.zig");
const Error = mod.Error;
const reserve = mod.reserve;

pub fn body(b: anytype, arg: I, target: ids.Def) Error!h.Expr {
    const home = b.names.home(target);
    var check = false;
    var failed = ids.Def.none;
    for (home.diagnosticItems()) |item| {
        const name = home.text(item.name);
        if (item.def == target and std.mem.eql(u8, name, "blaze_assert")) check = true;
        if (std.mem.eql(u8, name, "blaze_assert_failed")) failed = item.def;
    }
    if (!check) return b.expr(arg);
    return clause(b, arg, failed);
}

// Each conjunct must hold. An alternative, in contrast, may fail without
// failing the assertion. Leave its comparisons and short circuit intact.
fn clause(b: anytype, arg: I, failed: ids.Def) Error!h.Expr {
    const tree = b.tree();
    var i = arg;
    while (tree.tag(i) == .expr_paren) i = tree.as(.expr_paren, i).value;
    if (tree.tag(i) != .expr_binary) return b.expr(arg);
    const x = tree.as(.expr_binary, i);
    switch (x.op) {
        .and_ => {
            if (b.depth >= @import("../../nesting.zig").limit) return error.BodyDepth;
            b.depth += 1;
            defer b.depth -= 1;
            const lhs = try clause(b, x.lhs, failed);
            const rhs = try clause(b, x.rhs, failed);
            return b.push(i, .{ .binary = .{ .op = .and_, .lhs = lhs, .rhs = rhs } });
        },
        .eq, .ne, .lt, .le, .gt, .ge => {},
        .add, .sub, .mul, .div, .rem, .bit_and, .bit_or, .bit_xor, .shl, .shr, .or_ => return b.expr(arg),
    }
    if (failed == ids.Def.none) return error.MissingDefinition;
    const source = @import("../../names/extent.zig").expressionText(
        b.a,
        tree,
        b.names.view(b.buffer),
        arg,
    ) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        return error.ExpressionSyntax;
    };

    const pair = try reserve(u32, b.a, &b.words, 2);
    const bindings = try reserve(u32, b.a, &b.words, 2);
    const args = try reserve(u32, b.a, &b.words, 3);
    const text = try b.push(arg, .{ .lit = .{ .str = try b.symbols.intern(source) } });
    b.words.items[args] = @backingInt(text);
    var values: [2]h.Expr = undefined;
    for ([_]I{ x.lhs, x.rhs }, 0..) |operand, j| {
        const value = try b.expr(operand);
        const reference = try b.push(operand, .{ .borrow = .{ .raw = false, .mutability = .not, .value = value } });
        b.words.items[pair + j] = @backingInt(reference);
        const local = try b.addLocal(operand, .empty, .temp);
        const bind = try b.pushPat(operand, .{ .bind = .{ .local = local, .mode = .{}, .sub = .none } });
        b.words.items[bindings + j] = @backingInt(bind);
        const read = try b.push(operand, .{ .local = local });
        values[j] = try b.push(operand, .{ .unary = .{ .op = .deref, .value = read } });
        const side = try b.push(operand, .{ .local = local });
        b.words.items[args + 1 + j] = @backingInt(side);
    }
    const tuple = try b.push(arg, .{ .tuple = .{ .start = pair, .len = 2 } });
    const pattern = try b.pushPat(arg, .{ .tuple = .{ .start = bindings, .len = 2 } });
    const cond = try b.push(i, .{ .binary = .{ .op = x.op, .lhs = values[0], .rhs = values[1] } });
    const yes = try b.push(i, .{ .lit = .{ .bool = true } });
    const path = try b.pathStore(.{ .base = .{ .res = .{ .def = failed } }, .args = &.{}, .rest = &.{} });
    const callee = try b.push(i, .{ .path = path });
    const no = try b.push(i, .{ .call = .{ .callee = callee, .args = .{ .start = args, .len = 3 } } });
    const result = try b.push(i, .{ .if_ = .{ .cond = cond, .then = yes, .else_ = .of(no) } });
    const arm = try reserve(h.Arm, b.a, &b.arms, 1);
    b.arms.items[arm] = .{ .pat = pattern, .guard = .none, .body = result };
    return b.push(arg, .{ .match = .{ .value = tuple, .arms = .{ .start = arm, .len = 1 }, .source = .match } });
}
