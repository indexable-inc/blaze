//! Direct calls instantiate the closure's argument types in the outer
//! scope. Only the body sees the patterns and its own return/break targets.
const std = @import("std");
const none = @import("../../front/parser/mod.zig").null_node;
const t = @import("../typeck/types.zig");
const E = error{OutOfMemory};

pub fn call(b: anytype, n: u32, expected: u32) E!u32 {
    var target = b.left[n];
    while (target != none and b.tag[target] == .expr_paren) target = b.left[target];
    if (target == none or b.tag[target] != .expr_closure) return @import("calls.zig").call(b, n, expected);
    return check(b, target, .{ .args = b.ast.callArgs(n) });
}

pub fn closure(b: anytype, n: u32, expected: u32) E!u32 {
    const id = b.infer.resolve(expected);
    if (id >= b.ctx.types.len or b.ctx.types.items(.tag)[id] != .fn_ptr) return b.unknown("closure signature");
    const row = b.ctx.types.get(id);
    const signature = b.ctx.extra_types.items[row.a..][0 .. row.b + 1];
    for (signature) |ty| if (ty == t.TY_ERROR or b.ctx.types.items(.tag)[ty] == .type_var) return b.unknown("function pointer signature");
    const result = try check(b, n, .{ .signature = signature });
    return if (result == t.TY_ERROR) result else id;
}

const Context = union(enum) { args: []const u32, signature: []const u32 };

fn check(b: anytype, n: u32, context: Context) E!u32 {
    const token = b.tok[n];
    switch (b.lex.tokens.items(.tag)[token]) {
        .kw_move, .pipe, .pipe_pipe => {},
        else => return b.unknown("closure qualifier"),
    }
    const info = b.ast.closureInfo(n);
    const supplied = switch (context) {
        .args => |args| args.len,
        .signature => |sig| sig.len - 1,
    };
    if (supplied != info.param_count) {
        try b.fail(token, if (context == .args) "E0057" else "E0593", try std.fmt.allocPrint(b.a, "expected {d} arguments, found {d}", .{ info.param_count, supplied }));
        return t.TY_ERROR;
    }
    const inputs = try b.a.alloc(u32, info.param_count);
    for (inputs, 0..) |*param, i| {
        const annotation = info.param_pairs[i * 2 + 1];
        const declared = if (annotation == none) t.TY_ERROR else try b.typeNode(annotation);
        param.* = switch (context) {
            .args => |args| try b.expr(args[i], declared),
            .signature => |sig| sig[i + 1],
        };
        if (param.* == t.TY_ERROR) return t.TY_ERROR;
        if (context == .signature and annotation != none and !try b.infer.unify(b.a, param.*, declared))
            return b.unknown("closure parameter coercion");
        if (declared != t.TY_ERROR) param.* = declared;
    }
    const output = if (info.ret_ty != none) try b.typeNode(info.ret_ty) else switch (context) {
        .args => try b.infer.fresh(b.a, .any),
        .signature => |sig| sig[0],
    };
    if (context == .signature and !try b.infer.unify(b.a, context.signature[0], output))
        return b.unknown("closure result coercion");

    const outer = b.locals.items.len;
    const ret = b.ret;
    const loop = b.loop;
    defer {
        b.locals.shrinkRetainingCapacity(outer);
        b.ret = ret;
        b.loop = loop;
    }
    b.loop = null;
    b.ret = output;
    // A closure can coerce to a fn pointer only if it captures nothing.
    // Hide each outer binding behind poison, retaining name resolution so
    // a captured callable cannot accidentally resolve to a free function.
    if (context == .signature) {
        try b.locals.ensureUnusedCapacity(b.a, outer);
        for (b.locals.items[0..outer]) |local| try b.bind(local.name, t.TY_ERROR);
    }
    for (inputs, 0..) |ty, i| try @import("flow.zig").pattern(b, info.param_pairs[2 * i], ty);
    const result = try b.expr(info.body, output);
    if (result == t.TY_ERROR) return result;
    if (result == t.TY_NEVER and b.infer.kindOf(output) == .any) return result;
    return b.infer.resolve(output);
}
