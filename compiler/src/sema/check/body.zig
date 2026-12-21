const std = @import("std");
const parser = @import("../../front/parser/mod.zig");
const lexer = @import("../../front/lexer.zig");
const resolve = @import("../resolve/mod.zig");
const t = @import("../typeck/types.zig");
const intern = @import("../typeck/intern.zig");
const flow = @import("flow.zig");
const none = parser.null_node;
const poison = t.TY_ERROR;
const E = error{OutOfMemory};
const S = []const u8;
pub const Issue = struct { token: u32, code: S, message: S };
pub const Literal = struct { node: u32, ty: u32 };
pub const Body = struct {
    a: std.mem.Allocator,
    item: u32,
    ws: *const @import("../workspace/mod.zig").Workspace,
    res: *const resolve.ResolveResult,
    ctx: *const @import("../typeck/context.zig").TypeContext,
    scope: resolve.ScopeId,
    ast: *const parser.Ast,
    src: S,
    lex: *const lexer.LexResult,
    tag: []const parser.NodeTag,
    left: []const u32,
    right: []const u32,
    tok: []const u32,
    goals: *@import("goals.zig").Cache,
    closed: bool,
    ret: u32,
    str_ref: u32,
    locals: std.ArrayList(struct { name: S, ty: u32 }) = .empty,
    literals: std.ArrayList(Literal) = .empty,
    infer: @import("infer.zig").Infer = .{},
    loop: ?*flow.Loop = null,
    reason: ?S = null,
    issue: ?Issue = null,
    depth: u32 = 0,
    pub fn sourceName(b: *Body, token: u32, sym: t.SymId) resolve.ResolveResult.SourceName {
        return .{ .sym = sym, .edition = b.ws.editionAt(b.res.items.items(.file_id)[b.item], token) };
    }

    pub fn text(b: *Body, k: u32) S {
        return resolve.tokText(b.src, b.lex, k);
    }
    pub fn is(b: *Body, k: u32, s: S) bool {
        return std.mem.eql(u8, b.text(k), s);
    }
    pub fn list(b: *Body, n: u32) []const u32 {
        return b.ast.extra_data.items[b.left[n]..b.right[n]];
    }
    pub fn unknown(b: *Body, why: S) u32 {
        if (b.reason == null) b.reason = why;
        return poison;
    }
    pub fn fail(b: *Body, token: u32, code: S, message: S) E!void {
        if (b.issue == null and b.reason == null) b.issue = .{ .token = token, .code = code, .message = message };
    }
    pub fn bind(b: *Body, name: S, ty: u32) E!void {
        try b.locals.append(b.a, .{ .name = name, .ty = ty });
    }
    pub fn local(b: *Body, name: S) ?u32 {
        var i = b.locals.items.len;
        while (i > 0) {
            i -= 1;
            const v = b.locals.items[i];
            if (std.mem.eql(u8, name, v.name)) return v.ty;
        }
        return null;
    }
    pub fn generic(b: *Body, name: S) ?u32 {
        const sym = b.ws.interner.lookup(name) orelse return null;
        const node = b.res.items.items(.ast_node)[b.item];
        if (!@import("names.zig").declared(b, b.ast.fnInfo(node).name_tok, name)) return null;
        return intern.lookup(b.ctx, .generic_param, sym.index(), 0);
    }
    pub fn typeNode(b: *Body, n: u32) E!u32 {
        if (n == none) return b.unknown("missing type");
        switch (b.tag[n]) {
            .ty_never => return t.TY_NEVER,
            .ty_infer => return b.infer.fresh(b.a, .any),
            .ty_paren => return b.typeNode(b.left[n]),
            .ty_ref => {
                const ty = try b.typeNode(b.left[n]);
                if (ty != poison) return intern.lookup(b.ctx, if (b.right[n] == 1) .ref_mut else .ref_imm, ty, 0) orelse b.unknown("reference type");
            },
            .ty_tuple => if (b.left[n] == b.right[n]) return t.TY_VOID,
            .ty_path => if (b.right[n] == b.left[n] + 1) {
                const name = b.text(b.left[n]);
                if (b.generic(name)) |g| return g;
                if (b.is(b.left[n], "bool")) return t.TY_BOOL;
                if (b.is(b.left[n], "char")) return t.TY_CHAR;
                if (b.is(b.left[n], "str")) return t.TY_STR;
                if (@import("../typeck/builtins.zig").primitiveFromName(name)) |p| return p;
                if (b.ws.interner.lookup(name)) |sym| if (b.res.pathType(b.ws, b.res.items.items(.file_id)[b.item], b.scope, b.left[n], b.left[n], sym, null)) |id| return b.ctx.item_to_type.get(id) orelse b.unknown("type alias");
            },
            else => {},
        }
        return b.unknown(@tagName(b.tag[n]));
    }
    pub fn literal(b: *Body, n: u32) E!u32 {
        const k = b.tok[n];
        const ty = switch (@import("literal.zig").classifyToken(b.lex.tokens.items(.tag)[k], b.text(k))) {
            .concrete => |v| v,
            .string => b.str_ref,
            .integer => try b.infer.fresh(b.a, .integer),
            .float => try b.infer.fresh(b.a, .float),
            .unknown => return b.unknown("literal"),
        };
        try b.literals.append(b.a, .{ .node = n, .ty = ty });
        return ty;
    }
    pub fn coerce(b: *Body, n: u32, x: u32, y: u32) E!u32 {
        return @import("coerce.zig").coerce(b, n, x, y);
    }
    pub fn expr(b: *Body, n: u32, expected: u32) E!u32 {
        if (n == none or b.depth >= 192) return b.unknown("expression limit");
        b.depth += 1;
        defer b.depth -= 1;
        if (b.reason != null or b.issue != null) return poison;
        return b.coerce(n, try b.walk(n, expected), expected);
    }
    fn walk(b: *Body, n: u32, expected: u32) E!u32 {
        const l = b.left[n];
        const r = b.right[n];
        switch (b.tag[n]) {
            .expr_block, .expr_unsafe_block, .expr_const_block, .expr_if, .expr_match, .expr_return, .expr_loop, .expr_while, .expr_for, .expr_continue, .expr_break => return flow.flow(b, n, expected),
            .expr_closure => return @import("closures.zig").closure(b, n, expected),
            .expr_call => return if (b.tag[l] == .expr_closure or b.tag[l] == .expr_paren) @import("closures.zig").call(b, n, expected) else @import("calls.zig").call(b, n, expected),
            .expr_method_call, .expr_field => return @import("members.zig").member(b, n, expected),
            .expr_unary, .expr_assign, .expr_binary => return @import("operators.zig").operator(b, n, expected),
            .expr_literal => return b.literal(n),
            .expr_cast => {
                const from = b.infer.defaultType(try b.expr(l, poison));
                const to = try b.typeNode(r);
                if ((b.ctx.isInt(from) or b.ctx.isFloat(from)) and (b.ctx.isInt(to) or b.ctx.isFloat(to))) return to;
                if ((from == t.TY_BOOL or from == t.TY_CHAR) and b.ctx.isInt(to)) return to;
                if (from == t.TY_U8 and to == t.TY_CHAR) return to;
            },
            .expr_paren => return b.expr(l, expected),
            .expr_tuple => {
                if (l == r) return t.TY_VOID;
                const target = b.infer.resolve(expected);
                if (target < b.ctx.types.len and b.ctx.types.items(.tag)[target] == .tuple) {
                    const row = b.ctx.types.get(target);
                    if (row.b == r - l) {
                        for (b.list(n), b.ctx.extra_types.items[row.a..][0..row.b]) |child, elem| {
                            if (elem == poison) return b.unknown("tuple element");
                            _ = try b.expr(child, elem);
                        }
                        return target;
                    }
                }
            },
            .expr_path => if (r == l + 1) {
                const name = b.text(l);
                if (b.local(name)) |v| return v;
                if (b.ws.interner.lookup(name)) |sym| if (b.res.pathType(b.ws, b.res.items.items(.file_id)[b.item], b.scope, b.left[n], b.left[n], sym, null)) |id| {
                    if (b.ctx.item_to_type.get(id)) |v| if (b.ctx.types.items(.tag)[v] == .struct_ty and b.ctx.structs.items(.field_len)[b.ctx.types.items(.a)[v]] == 0) return v;
                };
            },
            else => {},
        }
        return b.unknown(@tagName(b.tag[n]));
    }
    pub fn check(b: *Body, node: u32) E!void {
        const info = b.ast.fnInfo(node);
        const sig = b.ctx.fn_sigs.rows[b.item] orelse return voidUnknown(b, "missing signature");
        try @import("names.zig").signature(b, node);
        if (info.params.len != sig.param_len) return voidUnknown(b, "variadic signature");
        const opaque_return = info.ret_ty != none and b.tag[info.ret_ty] == .ty_impl_trait;
        if (opaque_return) {
            b.ret = try b.infer.fresh(b.a, .any);
        } else if (b.ret == poison or b.ctx.types.items(.tag)[b.ret] == .type_var) return voidUnknown(b, "return type");
        for (info.params, b.ctx.fnSigParams(sig)) |p, param| {
            if (param.ty == poison or b.ctx.types.items(.tag)[param.ty] == .type_var) return voidUnknown(b, "parameter type");
            if (param.is_self) try b.bind("self", param.ty) else try flow.pattern(b, b.left[p], param.ty);
        }
        _ = try b.expr(info.body, b.ret);
        if (opaque_return and b.reason == null and b.issue == null) {
            const bound = b.left[info.ret_ty];
            if (bound == none or b.tag[bound] != .ty_path or b.right[bound] != b.left[bound] + 1 or b.is(b.right[bound], "+")) return voidUnknown(b, "compound impl Trait");
            const stmts = b.list(info.body);
            const last = if (stmts.len > 0) stmts[stmts.len - 1] else info.body;
            try @import("goals.zig").require(b, if (b.tag[last] == .stmt_expr) b.left[last] else last, b.ret, b.text(b.left[bound]), b.scope);
        }
        for (0..b.infer.vars.len) |i| if (b.infer.defaultType(@import("infer.zig").first_var + @as(u32, @intCast(i))) == poison) return voidUnknown(b, "unconstrained type");
        for (b.literals.items) |*lit| lit.ty = b.infer.defaultType(lit.ty);
    }
    fn voidUnknown(b: *Body, s: S) void {
        _ = b.unknown(s);
    }
};
