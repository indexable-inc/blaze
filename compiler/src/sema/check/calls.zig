//! Instantiate a callee's signature only. Its body remains universally quantified.
const std = @import("std");
const ty = @import("../typeck/types.zig");
const resolve = @import("../resolve/mod.zig");
const parser = @import("../../front/parser/mod.zig");
const lexer = @import("../../front/lexer.zig");
const goals = @import("goals.zig");
const E = error{OutOfMemory};
const S = []const u8;

const Header = struct {
    src: S,
    lex: *const lexer.LexResult,
    scope: u32,

    fn text(h: Header, i: u32) S {
        return resolve.tokText(h.src, h.lex, i);
    }
    fn is(h: Header, i: u32, s: S) bool {
        return std.mem.eql(u8, h.text(i), s);
    }
};

const Param = struct {
    name: S,
    variable: u32,
    bounds: u32,
    end: u32,
    arg: u32 = parser.null_node,
};

const Instantiation = struct {
    params: []Param = &.{},
    len: usize = 0,

    fn find(self: *Instantiation, name: S) ?*Param {
        for (self.params[0..self.len]) |*p| if (std.mem.eql(u8, p.name, name)) return p;
        return null;
    }

    fn parse(self: *Instantiation, b: anytype, h: Header, begin: u32) E!bool {
        if (!h.is(begin, "<")) return true;
        self.params = try b.a.alloc(Param, ty.TypeSubst.max_type_params);
        var i = begin + 1;
        while (i < h.lex.tokens.len and !h.is(i, ">")) {
            if (self.len == self.params.len or h.lex.tokens.items(.tag)[i] != .ident) return false;
            const name = h.text(i);
            i += 1;
            var start = i;
            if (h.is(i, ":")) {
                start = i + 1;
                while (true) {
                    i += 1;
                    if (i >= h.lex.tokens.len or h.lex.tokens.items(.tag)[i] != .ident) return false;
                    i += 1;
                    if (!h.is(i, "+")) break;
                }
            }
            self.params[self.len] = .{ .name = name, .bounds = start, .end = i, .variable = try b.infer.fresh(b.a, .any) };
            self.len += 1;
            if (h.is(i, ",")) i += 1 else if (!h.is(i, ">")) return false;
        }
        return h.is(i, ">");
    }

    fn whereBounds(self: *Instantiation, b: anytype, h: Header, begin: u32, end: u32) E!bool {
        var i = begin;
        while (i < end) {
            const p = self.find(h.text(i)) orelse return false;
            i += 1;
            if (!h.is(i, ":")) return false;
            while (true) {
                i += 1;
                if (i >= end or h.lex.tokens.items(.tag)[i] != .ident) return false;
                const bound = h.text(i);
                i += 1;
                if (i != end and !h.is(i, ",") and !h.is(i, "+")) return false;
                try goals.require(b, p.arg, p.variable, bound, h.scope);
                if (!h.is(i, "+")) break;
            }
            if (i < end) i += 1;
        }
        return true;
    }

    fn apply(self: *Instantiation, b: anytype, t: u32, arg: u32) u32 {
        if (t == ty.TY_ERROR or t >= b.ctx.types.len) return b.unknown("callee signature");
        switch (b.ctx.types.items(.tag)[t]) {
            .generic_param => {
                const name = b.ws.interner.get(@fromBackingInt(b.ctx.types.items(.a)[t]));
                const p = self.find(name) orelse return b.unknown("generic substitution");
                if (p.arg == parser.null_node) p.arg = arg;
                return p.variable;
            },
            .type_var, .dyn_trait, .dyn_callable => return b.unknown("callee signature"),
            .prim, .struct_ty, .enum_ty => {},
            else => if (self.len != 0) return b.unknown("nested generic substitution"),
        }
        return t;
    }
};

pub fn call(b: anytype, n: u32, expected: u32) E!u32 {
    const path = b.left[n];
    if (path == parser.null_node or b.tag[path] != .expr_path) return b.unknown("indirect call");
    const first = b.left[path];
    if (b.right[path] <= first) return b.unknown("callee path");
    const token = b.right[path] - 1;
    const qualified = token != first;
    const name = b.text(token);
    if (name.len == 0) return b.unknown("callee name");
    if (!qualified and b.local(name) != null) return b.unknown("callable local");
    const target = if (b.ws.interner.lookup(name)) |sym| b.res.pathItem(b.ws, b.res.items.items(.file_id)[b.item], b.scope, first, token, sym, null) else null;
    const item = target orelse {
        if (qualified) return b.unknown("qualified call");
        if (!b.closed or std.ascii.isUpper(name[0]) or prelude.has(name)) return b.unknown("unresolved call");
        try b.fail(token, "E0425", try std.fmt.allocPrint(b.a, "expected a function, found no `{s}` in scope", .{name}));
        return ty.TY_ERROR;
    };
    const sig = b.ctx.fn_sigs.rows[item] orelse return b.unknown("constructor or callable value");
    const fi = b.res.items.items(.file_id)[item];
    const ast = &b.ws.files.items(.ast)[fi];
    const node = b.res.items.items(.ast_node)[item];
    const info = ast.fnInfo(node);
    const h = Header{ .src = b.ws.files.items(.src)[fi], .lex = &b.ws.files.items(.lexed)[fi], .scope = b.res.items.items(.scope)[item] };
    if (info.params.len != sig.param_len) return b.unknown("variadic call");
    const args = b.ast.callArgs(n);
    if (args.len != sig.param_len) {
        for (b.ctx.fnSigParams(sig)) |p| if (std.mem.startsWith(u8, b.ws.interner.get(p.name), "__cap_")) return b.unknown("implicit capability");
        try b.fail(token, "E0061", try std.fmt.allocPrint(b.a, "expected {d} arguments, found {d}", .{ sig.param_len, args.len }));
        return ty.TY_ERROR;
    }
    if (info.name_tok >= 2 and h.is(info.name_tok - 2, "async")) return b.unknown("async call");
    var inst: Instantiation = .{};
    if (!try inst.parse(b, h, info.name_tok + 1)) return b.unknown("generic declaration");
    const ret = inst.apply(b, sig.ret_ty, parser.null_node);
    if (ret >= 0x80000000 and expected != ty.TY_ERROR and expected != ty.TY_NEVER)
        _ = try b.infer.unify(b.a, ret, expected);
    for (args, b.ctx.fnSigParams(sig), info.params) |arg, p, pnode| {
        const annotation = ast.nodes.items(.rhs)[pnode];
        if (annotation != parser.null_node and ast.nodes.items(.tag)[annotation] == .ty_impl_trait) {
            const bound = ast.nodes.items(.lhs)[annotation];
            if (bound == parser.null_node or ast.nodes.items(.tag)[bound] != .ty_path) return b.unknown("impl Trait input");
            const tok = ast.nodes.items(.main_tok)[bound];
            if (ast.nodes.items(.rhs)[bound] != tok + 1 or h.is(tok + 1, "+")) return b.unknown("compound impl Trait");
            const actual = try b.expr(arg, ty.TY_ERROR);
            try goals.require(b, arg, actual, h.text(tok), h.scope);
        } else {
            const target_ty = inst.apply(b, p.ty, arg);
            if (target_ty == ty.TY_ERROR) return target_ty;
            if (try b.expr(arg, target_ty) == ty.TY_ERROR) return ty.TY_ERROR;
        }
    }
    for (inst.params[0..inst.len]) |p| {
        if (p.arg == parser.null_node) return b.unknown("unconstrained generic");
        var i = p.bounds;
        while (i < p.end) : (i += 2) try goals.require(b, p.arg, p.variable, h.text(i), h.scope);
    }
    if (inst.len != 0) {
        if (info.body == parser.null_node) return b.unknown("external generic signature");
        const end = ast.nodes.items(.main_tok)[info.body];
        var i = info.name_tok + 1;
        while (i < end) : (i += 1) if (h.lex.tokens.items(.tag)[i] == .kw_where) {
            if (!try inst.whereBounds(b, h, i + 1, end)) return b.unknown("where clause");
            break;
        };
    }
    return b.infer.resolve(ret);
}

const prelude = std.StaticStringMap(void).initComptime(.{ .{"drop"}, .{"size_of"}, .{"size_of_val"}, .{"align_of"}, .{"align_of_val"}, .{"include"}, .{"todo"}, .{"unreachable"} });
