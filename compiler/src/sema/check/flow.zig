//! Statement scopes, destructuring and control-flow joins. Never contributes
//! no constraint to a join. An unknown branch poisons the join.
const std = @import("std");
const types = @import("../typeck/types.zig");
const none = @import("../../front/parser/mod.zig").null_node;
const E = error{OutOfMemory};
const unknown = types.TY_ERROR;
const unit = types.TY_VOID;
const never = types.TY_NEVER;

pub const Loop = struct {
    expected: u32,
    result: u32 = never,
    allow_value: bool,
};

fn concrete(b: anytype, ty: u32) ?u32 {
    const t = b.infer.resolve(ty);
    return if (t == unknown or t >= b.ctx.types.len) null else t;
}

pub fn pattern(b: anytype, n: u32, ty: u32) E!void {
    if (n == none) {
        _ = b.unknown("missing pattern");
        return;
    }
    const tok = b.tok[n];
    const name = b.text(tok);
    switch (b.tag[n]) {
        .pat_wild => {},
        .pat_ident, .pat_path => {
            if (b.tag[n] == .pat_path and (b.right[n] != b.left[n] + 1 or
                (name.len > 0 and std.ascii.isUpper(name[0]))))
            {
                _ = b.unknown("path pattern");
                return;
            }
            const by_ref = b.tag[n] == .pat_ident and b.right[n] & 2 != 0;
            try b.bind(name, if (by_ref) b.unknown("ref binding") else ty);
            if (b.tag[n] == .pat_ident and b.left[n] != none) try pattern(b, b.left[n], ty);
        },
        .pat_lit => {
            // Match ergonomics peels references for non-reference patterns.
            if (concrete(b, ty)) |t| switch (b.ctx.types.items(.tag)[t]) {
                .ref_imm, .ref_mut => {
                    _ = b.unknown("borrowed literal pattern");
                    return;
                },
                else => {},
            };
            _ = try b.coerce(n, try b.literal(n), ty);
        },
        .pat_ref => {
            if (concrete(b, ty)) |t| {
                const tag = b.ctx.types.items(.tag)[t];
                if (b.is(tok, "&") and (tag == .ref_imm or tag == .ref_mut) and
                    (!b.is(tok + 1, "mut") or tag == .ref_mut))
                    return pattern(b, b.left[n], b.ctx.types.items(.a)[t]);
            }
            _ = b.unknown("reference pattern");
        },
        .pat_tuple => {
            const children = b.list(n);
            if (children.len == 0) {
                _ = try b.coerce(n, unit, ty);
                return;
            }
            if (concrete(b, ty)) |t| {
                if (b.ctx.types.items(.tag)[t] == .tuple and b.ctx.types.items(.b)[t] == children.len) {
                    const elems = b.ctx.extra_types.items[b.ctx.types.items(.a)[t]..][0..children.len];
                    for (children, elems) |child, elem| try pattern(b, child, elem);
                    return;
                }
            }
            _ = b.unknown("tuple pattern");
        },
        .pat_struct, .pat_tuple_struct => {
            if (concrete(b, ty)) |t| {
                if (b.ctx.types.items(.tag)[t] == .struct_ty) {
                    const s = b.ctx.structs.get(b.ctx.types.items(.a)[t]);
                    if (s.name == b.ws.interner.lookup(name) and s.is_tuple == (b.tag[n] == .pat_tuple_struct) and !s.is_union) {
                        const fields = b.ctx.fields.items(.name)[s.field_start..][0..s.field_len];
                        const parts = b.list(n);
                        var rest = false;
                        for (parts, 0..) |part, i| {
                            if (b.tag[part] == .pat_rest) {
                                rest = true;
                                if (s.is_tuple) _ = b.unknown("tuple struct rest");
                                break;
                            }
                            const sub = if (b.tag[part] == .pat_field) b.left[part] else part;
                            const sym = b.ws.interner.lookup(b.text(b.tok[part]));
                            for (fields, 0..) |field, j| {
                                if (if (s.is_tuple) i == j else field == sym) {
                                    try pattern(b, sub, b.ctx.fields.items(.ty)[s.field_start + j]);
                                    break;
                                }
                            } else _ = b.unknown("pattern field");
                        }
                        if (!rest and parts.len != fields.len) _ = b.unknown("partial struct pattern");
                        return;
                    }
                }
            }
            _ = b.unknown("constructor pattern");
        },
        else => _ = b.unknown(@tagName(b.tag[n])),
    }
}

fn letStmt(b: anytype, n: u32) E!u32 {
    const info = b.ast.letInfo(n);
    const annotation = if (info.ty == none) unknown else try b.typeNode(info.ty);
    const init = b.right[n];
    const value = if (init != none) try b.expr(init, annotation) else b.unknown("deferred initialization");
    if (info.else_block != none) {
        _ = try b.expr(info.else_block, never);
    } else if (info.pat != none and b.tag[info.pat] == .pat_lit) {
        _ = b.unknown("refutable let");
    }
    try pattern(b, info.pat, if (annotation != unknown) annotation else value);
    return if (value == never) never else unit;
}

fn block(b: anytype, n: u32, expected: u32) E!u32 {
    const tok = b.tok[n];
    if (tok >= 2 and b.is(tok - 1, ":") and b.lex.tokens.items(.tag)[tok - 2] == .lifetime)
        return b.unknown("labelled block");
    var diverged = false;
    const stmts = b.list(n);
    for (stmts, 0..) |s, i| {
        const t = switch (b.tag[s]) {
            .stmt_let => try letStmt(b, s),
            .stmt_expr_semi => try b.expr(b.left[s], unknown),
            .stmt_expr => if (i + 1 == stmts.len) return b.expr(b.left[s], expected) else try b.expr(b.left[s], unit),
            else => return b.unknown(@tagName(b.tag[s])),
        };
        if (t == unknown) return unknown;
        diverged = diverged or t == never;
    }
    return if (diverged) never else unit;
}

fn condition(b: anytype, n: u32) E!void {
    if (b.tag[n] == .expr_let_cond) {
        try pattern(b, b.left[n], try b.expr(b.right[n], unknown));
    } else _ = try b.expr(n, types.TY_BOOL);
}

fn hint(expected: u32, prior: u32) u32 {
    if (expected != unknown) return expected;
    return if (prior == never) unknown else prior;
}

fn join(prior: u32, next: u32) u32 {
    if (prior == unknown or next == unknown) return unknown;
    return if (next == never) prior else next;
}

fn match(b: anytype, n: u32, expected: u32) E!u32 {
    const parts = b.list(n);
    const ty = try b.expr(parts[0], unknown);
    var result: u32 = never;
    var covers_true = false;
    var covers_false = false;
    for (parts[1..]) |arm| {
        const start = b.locals.items.len;
        defer b.locals.shrinkRetainingCapacity(start);
        const p = b.left[arm];
        try pattern(b, p, ty);
        if (b.ast.match_arm_guards.get(arm)) |guard| {
            _ = try b.expr(guard, types.TY_BOOL);
        } else switch (b.tag[p]) {
            .pat_lit => {
                covers_true = covers_true or b.is(b.tok[p], "true");
                covers_false = covers_false or b.is(b.tok[p], "false");
            },
            .pat_path, .pat_wild => {
                covers_true = true;
                covers_false = true;
            },
            else => {},
        }
        result = join(result, try b.expr(b.right[arm], hint(expected, result)));
    }
    if (!covers_true or !covers_false) return b.unknown("match exhaustiveness");
    return result;
}

pub fn flow(b: anytype, n: u32, expected: u32) E!u32 {
    const start = b.locals.items.len;
    defer b.locals.shrinkRetainingCapacity(start);
    const l = b.left[n];
    const r = b.right[n];
    switch (b.tag[n]) {
        .expr_block => return block(b, n, expected),
        .expr_unsafe_block, .expr_const_block => return b.expr(l, expected),
        .expr_return => {
            if (l == none) {
                _ = try b.coerce(n, unit, b.ret);
            } else _ = try b.expr(l, b.ret);
            return never;
        },
        .expr_if => {
            const parts = b.list(n);
            try condition(b, parts[0]);
            const has_else = parts[2] != none;
            const yes = try b.expr(parts[1], if (has_else) expected else unit);
            if (!has_else) return unit;
            b.locals.shrinkRetainingCapacity(start);
            return join(yes, try b.expr(parts[2], hint(expected, yes)));
        },
        .expr_match => return match(b, n, expected),
        .expr_while, .expr_loop => {
            const unconditional = b.tag[n] == .expr_loop;
            const outer = b.loop;
            defer b.loop = outer;
            var frame = Loop{ .expected = if (unconditional) expected else unit, .allow_value = unconditional };
            b.loop = &frame;
            if (!unconditional) try condition(b, l);
            _ = try b.expr(if (unconditional) l else r, unit);
            return if (unconditional) frame.result else unit;
        },
        .expr_for => return b.unknown("IntoIterator"),
        .expr_break => {
            if (b.lex.tokens.items(.tag)[b.tok[n] + 1] == .lifetime) return b.unknown("labelled break");
            const frame = b.loop orelse return b.unknown("break target");
            if (l != none and !frame.allow_value) return b.unknown("while break value");
            const want = hint(frame.expected, frame.result);
            const t = if (l == none) try b.coerce(n, unit, want) else try b.expr(l, want);
            frame.result = join(frame.result, t);
            return never;
        },
        .expr_continue => return if (l == none and b.loop != null) never else b.unknown("continue target"),
        else => unreachable,
    }
}
