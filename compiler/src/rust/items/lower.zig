const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const paths = @import("paths.zig");
const params = @import("generics.zig");
const Context = @import("context.zig").Context;
const Error = @import("query.zig").Error;
const Def = ids.Def;
const Index = tree.Index;

pub fn typeOf(q: anytype, d: Def) Error!ty.Ty {
    var c: Context = .{};
    switch (q.kind(d)) {
        .struct_, .enum_, .union_ => return q.types.make(.{ .adt = .{ .def = d, .args = try q.identity(d) } }),
        .anon_const => return q.anonymous(d),
        .foreign_type => return q.types.make(.{ .foreign = .{ .def = d } }),
        .param_type, .param_impl => return q.param(d),
        .fn_, .assoc_fn => return q.types.make(.{ .fn_def = .{ .def = d, .args = try q.identity(d) } }),
        .variant => return q.typeOf(q.parent(d) orelse return q.fail(d, "variant without parent")),
        .constructor => {
            const owner = q.parent(d) orelse return q.fail(d, "constructor without parent");
            const data = switch (q.node(owner)) {
                inline .item_struct, .variant => |x| x.data,
                else => return q.fail(d, "constructor owner"),
            };
            return switch (q.source(owner).tree.tag(data)) {
                .data_unit => q.typeOf(owner),
                .data_tuple => q.types.make(.{ .fn_def = .{ .def = d, .args = try q.identity(d) } }),
                else => q.fail(d, "constructor shape"),
            };
        },
        .opaque_type => {
            const owner = q.parent(d) orelse return q.fail(d, "opaque without parent");
            if (q.kind(owner) == .fn_ or q.kind(owner) == .assoc_fn) {
                const sig = try q.signature(owner);
                c.regions = sig.regions;
                const terms = q.types.items(q.types.get(sig.sig).sig.tys);
                const ret = terms[terms.len - 1].term();
                const k = q.types.get(ret);
                if (k == .alias and k.alias.def == d) return ret;
            }
            return opaqueType(q, owner, &c, d);
        },
        .static, .const_ => c.output = .re_static,
        .impl => c.impl_region = 0,
        .field, .assoc_const, .param_const, .type_alias, .assoc_type => {},
        else => return q.fail(d, "definition has no declared type"),
    }
    const n = switch (q.node(d)) {
        inline .item_const, .item_static, .field, .param_const, .item_type => |x| x.ty,
        .item_impl => |x| x.self,
        else => return q.fail(d, "missing type syntax"),
    };
    if (n == .none) {
        if (q.kind(d) == .assoc_type) return q.types.make(.{ .alias = .{ .def = d, .args = try q.identity(d), .kind = .projection } });
        return q.fail(d, "missing declared type");
    }
    return lower(q, d, &c, n);
}

pub fn selfType(q: anytype, d: Def) Error!ty.Ty {
    var owner = d;
    while (true) {
        switch (q.kind(owner)) {
            .trait, .trait_alias => return q.param(owner),
            .impl, .struct_, .enum_, .union_ => return q.typeOf(owner),
            else => owner = q.parent(owner) orelse return q.fail(d, "E0411"),
        }
    }
}

pub fn lifetime(q: anytype, d: Def, c: *Context, t: tree.OptToken) Error!ty.Region {
    if (t.unwrap()) |tok| {
        const src = q.source(d);
        const name = src.tokens.text[@backingInt(tok)];
        const text = q.text(name);
        if (std.mem.eql(u8, text, "'static")) return .re_static;
        if (!std.mem.eql(u8, text, "'_")) {
            for (src.tree.list(c.binder), 0..) |param, i| {
                if (src.tree.tag(param) != .param_lifetime) return q.fail(d, "non-region binder");
                if (src.tokens.text[@backingInt(src.tree.as(.param_lifetime, param).name)] == name)
                    return q.types.make(.{ .re_bound = .{ .depth = 0, .index = @intCast(i) } });
            }
            var g = c.generics orelse try q.generics(d);
            while (true) {
                for (g.own, 0..) |p, i| {
                    if (p.sort == .region and p.name == name)
                        return q.types.make(.{ .re_param = .{ .index = g.start + @as(u32, @intCast(i)), .name = name } });
                }
                g = g.parent orelse break;
            }
            var owner = d;
            while (true) {
                switch (q.kind(owner)) {
                    .fn_, .assoc_fn => {
                        if (try params.lateIndex(q, owner, name)) |index|
                            return q.types.make(.{ .re_bound = .{ .depth = c.depth, .index = index } });
                        break;
                    },
                    .module => break,
                    else => owner = q.parent(owner) orelse break,
                }
            }
            return q.fail(d, "E0261");
        }
    }
    if (c.impl_region) |i| {
        const g = try q.generics(d);
        if (i >= g.own.len or !g.own[i].synthetic or g.own[i].sort != .region) return q.fail(d, "E0106");
        c.impl_region = i + 1;
        return q.types.make(.{ .re_param = .{ .index = i, .name = .empty } });
    }
    if (!c.input) return c.output orelse q.fail(d, "E0106");
    const index = c.regions;
    c.regions = std.math.add(u32, index, 1) catch return q.fail(d, "region count overflow");
    return q.types.make(.{ .re_bound = .{ .depth = 0, .index = index } });
}

pub fn lower(q: anytype, d: Def, c: *Context, n: Index) Error!ty.Ty {
    const tr = &q.source(d).tree;
    const object = c.object;
    defer c.object = object;
    // Only the directly enclosing type contributes an object lifetime.
    switch (tr.tag(n)) {
        .ty_dyn, .ty_paren => {},
        else => c.object = null,
    }
    switch (tr.get(n)) {
        .ty_path => |x| return paths.path(q, d, c, x.path),
        .ty_self_implicit => return selfType(q, d),
        .ty_ref => |x| {
            const region = try lifetime(q, d, c, x.lifetime);
            c.object = region;
            return q.types.make(.{ .ref = .{ .region = region, .ty = try lower(q, d, c, x.ty), .mutability = if (x.mutability == .mut) .mut else .not } });
        },
        .ty_ptr => |x| return q.types.make(.{ .ptr = .{ .ty = try lower(q, d, c, x.ty), .mutability = if (x.mutability == .mut) .mut else .not } }),
        .ty_slice => |x| return q.types.make(.{ .slice = .{ .elem = try lower(q, d, c, x.elem) } }),
        .ty_array => |x| return q.types.make(.{ .array = .{ .elem = try lower(q, d, c, x.elem), .len = try constant(q, d, c, x.len, .usize) } }),
        .ty_tuple => |x| {
            if (x.elems.len == 0) return .unit;
            var buf: [12]ty.Arg = undefined;
            const elems = if (x.elems.len <= buf.len) buf[0..x.elems.len] else try q.a.alloc(ty.Arg, x.elems.len);
            for (tr.list(x.elems), elems) |child, *arg| arg.* = .of(.ty, try lower(q, d, c, child));
            return q.types.make(.{ .tuple = .{ .elems = try q.types.list(elems) } });
        },
        .ty_paren => |x| return lower(q, d, c, x.ty),
        .ty_never => return .never,
        .ty_infer => return q.fail(d, "E0121"),
        .ty_impl => {
            const target = q.find(d, n) orelse return q.fail(d, "unindexed impl Trait");
            return switch (q.kind(target)) {
                .param_impl => q.param(target),
                .opaque_type => opaqueType(q, d, c, target),
                else => q.fail(d, "E0562"),
            };
        },
        .ty_dyn => |x| return @import("bounds.zig").dynamic(q, d, c, x.bounds),
        .ty_fn => return @import("signature.zig").pointer(q, d, c, n),
        .ty_macro => return q.macroType(d, n, c),
        .ty_typeof => return q.fail(d, "E0516"),
        .ty_unsafe_binder => return q.fail(d, "unsafe type binder"),
        .ty_pattern => return q.fail(d, "pattern type"),
        else => return q.fail(d, "expected type syntax"),
    }
}

pub fn constant(q: anytype, d: Def, c: *Context, n: Index, expected: ty.Ty) Error!ty.Const {
    const src = q.source(d);
    const tr = &src.tree;
    const value = if (tr.tag(n) == .arg_const) tr.as(.arg_const, n).value else n;
    try q.expectConst(d, value, expected);
    if (n != value) try q.expectConst(d, n, expected);
    switch (tr.get(value)) {
        .expr_paren => |x| return constant(q, d, c, x.value, expected),
        .lit => return literal(q, d, value, expected, false),
        .expr_unary => |x| if (x.op == .neg and tr.tag(x.value) == .lit) return literal(q, d, x.value, expected, true),
        .ty_path, .expr_path, .path => {
            const p = switch (tr.get(value)) {
                inline .ty_path, .expr_path => |x| x.path,
                else => value,
            };
            const partial = q.path(d, p) orelse return q.fail(d, "unresolved const path");
            if (partial.unresolved == 0 and partial.res == .def) {
                const target = partial.res.def;
                switch (q.kind(target)) {
                    .param_const => {
                        if (c.generics) |g| return (try params.lookup(q, g, target)) orelse q.fail(d, "E0128");
                        return q.param(target);
                    },
                    .const_ => {
                        const segments = tr.list(tr.as(.path, p).segments);
                        if (segments.len == 0) return q.fail(d, "empty const path");
                        const arguments = tr.as(.segment, segments[segments.len - 1]).args;
                        return q.types.make(.{ .ct_unevaluated = .{ .def = target, .args = try paths.args(q, d, c, target, arguments, .no_args) } });
                    },
                    else => {},
                }
            }
        },
        else => {},
    }
    const target = q.find(d, value) orelse q.find(d, n) orelse return q.fail(d, "unindexed constant expression");
    if (q.kind(target) != .anon_const) return q.fail(d, "constant expression definition");
    return q.types.make(.{ .ct_unevaluated = .{ .def = target, .args = try q.identity(d) } });
}

fn literal(q: anytype, d: Def, n: Index, expected: ty.Ty, negative: bool) Error!ty.Const {
    const src = q.source(d);
    const tok = @backingInt(src.tree.token(n));
    const text = q.text(src.tokens.text[tok]);
    const tag = src.tokens.tags[tok];
    var value: u128 = switch (tag) {
        .kw_true => 1,
        .kw_false => 0,
        .int_lit => number(text, q.types.get(expected)) catch |err| return q.fail(d, switch (err) {
            error.Overflow => "overflowing integer constant",
            error.InvalidCharacter => "invalid integer constant",
            error.Mismatch => "E0308",
        }),
        .char_lit, .byte_lit => @import("../../front/lexer.zig").charValue(text) orelse return q.fail(d, "invalid character literal"),
        else => return q.fail(d, "non-scalar const literal"),
    };
    if ((tag == .kw_true or tag == .kw_false) and expected != ty.Term.bool) return q.fail(d, "E0308");
    if (tag == .char_lit and expected != ty.Term.prim(.char)) return q.fail(d, "E0308");
    if (tag == .byte_lit and expected != ty.Term.prim(.u8)) return q.fail(d, "E0308");
    if (tag == .int_lit) {
        const kind = q.types.get(expected);
        if (kind != .prim) return q.fail(d, "unresolved integer constant type");
        const width: u8 = switch (kind.prim) {
            .u8, .i8 => 8,
            .u16, .i16 => 16,
            .u32, .i32 => 32,
            .u64, .i64 => 64,
            .u128, .i128 => 128,
            .usize, .isize => 0,
            else => return q.fail(d, "E0308"),
        };
        const signed = @tagName(kind.prim)[0] == 'i';
        if (negative and !signed) return q.fail(d, "E0600");
        if (width != 0) {
            const mask = @as(u128, std.math.maxInt(u128)) >> @as(u7, @intCast(128 - width));
            const max = if (signed) (mask >> 1) + @as(u128, @intFromBool(negative)) else mask;
            if (value > max) return q.fail(d, "overflowing integer constant");
        }
        if (negative) value = 0 -% value;
    } else if (negative) return q.fail(d, "E0600");
    return q.types.make(.{ .ct_int = .{ .ty = expected, .w0 = @truncate(value), .w1 = @truncate(value >> 32), .w2 = @truncate(value >> 64), .w3 = @truncate(value >> 96) } });
}

fn number(text: []const u8, expected: ty.Kind) error{ Overflow, InvalidCharacter, Mismatch }!u128 {
    const suffix = std.mem.findAny(u8, text, "ui") orelse text.len;
    if (suffix != text.len and (expected != .prim or !std.mem.eql(u8, text[suffix..], @tagName(expected.prim)))) return error.Mismatch;
    const digits = text[0..suffix];
    const base: u8 = if (digits.len > 1 and digits[0] == '0') switch (digits[1]) {
        'x' => 16,
        'b' => 2,
        'o' => 8,
        else => 10,
    } else 10;
    var seen = false;
    var value: u128 = 0;
    for (digits[if (base == 10) @as(usize, 0) else 2..]) |ch| {
        if (ch == '_') continue;
        const digit = try std.fmt.charToDigit(ch, base);
        value = try std.math.add(u128, try std.math.mul(u128, value, base), digit);
        seen = true;
    }
    if (!seen) return error.InvalidCharacter;
    return value;
}

const Captures = struct {
    names: std.AutoHashMapUnmanaged(ids.Symbol, void) = .empty,
    precise: bool = false,

    fn visit(self: *Captures, q: anytype, d: Def, n: Index) Error!void {
        const src = q.source(d);
        const tr = &src.tree;
        switch (tr.get(n)) {
            .lifetime => try self.names.put(q.a, src.tokens.text[@backingInt(tr.token(n))], {}),
            .bound_outlives => |x| try self.names.put(q.a, src.tokens.text[@backingInt(x.lifetime)], {}),
            .ty_ref => |x| {
                if (x.lifetime.unwrap()) |lt| try self.names.put(q.a, src.tokens.text[@backingInt(lt)], {});
                try self.visit(q, d, x.ty);
            },
            inline .bound_use, .bound_trait, .path, .segment, .angle_args, .paren_args, .assoc_eq, .assoc_bound, .ty_path, .ty_ptr, .ty_slice, .ty_array, .ty_tuple, .ty_paren, .ty_impl, .ty_dyn, .ty_fn, .param => |x| {
                inline for (comptime std.meta.fieldNames(@TypeOf(x))) |field| {
                    const child = @field(x, field);
                    if (@TypeOf(child) == tree.List) {
                        for (tr.list(child)) |item| try self.visit(q, d, item);
                    }
                    if (@TypeOf(child) == Index and child != .none) try self.visit(q, d, child);
                }
            },
            else => {},
        }
    }

    fn has(self: Captures, name: ids.Symbol) bool {
        return self.names.contains(name);
    }
};

pub fn opaqueType(q: anytype, d: Def, c: *Context, target: Def) Error!ty.Ty {
    const src = q.source(target);
    const node = q.row(target).place.node;
    const edition = src.tokens.editionAt(@backingInt(src.tree.token(node)));
    var all = edition == .rust2024 or edition == .blaze or q.kind(d) == .assoc_fn;
    var set: Captures = .{};
    defer set.names.deinit(q.a);
    switch (src.tree.get(node)) {
        .ty_impl => |x| {
            for (src.tree.list(x.bounds)) |b| {
                if (src.tree.tag(b) == .bound_use) {
                    set.precise = true;
                    all = false;
                    try set.visit(q, target, b);
                    break;
                }
            }
            if (!all and !set.precise) try set.visit(q, target, node);
        },
        .item_fn => all = true,
        else => return q.fail(d, "opaque type source"),
    }
    const identity = try q.identity(d);
    if (all and c.regions == 0) return q.types.make(.{ .alias = .{ .kind = .opaque_, .def = target, .args = identity } });
    const original = q.types.items(identity);
    var buf: [16]ty.Arg = undefined;
    const capacity = original.len + c.regions;
    const args = if (capacity <= buf.len) buf[0..capacity] else try q.a.alloc(ty.Arg, capacity);
    defer if (capacity > buf.len) q.a.free(args);
    const inferred = !all and c.output != null and set.has(try q.symbol("'_"));
    @memcpy(args[0..original.len], original);
    if (!all) {
        for (args[0..original.len]) |*arg| {
            if (arg.sort != .region) continue;
            if (!(inferred and arg.term() == c.output.?) and !set.has(q.types.get(arg.term()).re_param.name)) arg.* = .of(.region, .re_erased);
        }
    }
    // Early parameters retain their indices. Late regions follow in binder order.
    var count = original.len;
    if (!all and c.regions != 0) {
        const g = try q.generics(d);
        var i: u32 = 0;
        var early: usize = 0;
        for (q.children(d)) |child| {
            if (q.kind(child) != .param_lifetime) continue;
            while (early < g.own.len and g.own[early].sort != .region) early += 1;
            if (early < g.own.len and g.own[early].def == child) {
                early += 1;
                continue;
            }
            if (i >= c.regions) return q.fail(d, "opaque lifetime binder");
            const region = try q.types.make(.{ .re_bound = .{ .depth = c.depth, .index = i } });
            if (set.has(q.name(child)) or (inferred and region == c.output.?)) {
                args[count] = .of(.region, region);
                count += 1;
            }
            i += 1;
        }
        if (inferred) {
            const output = q.types.get(c.output.?);
            if (output == .re_bound and output.re_bound.index >= i) {
                if (count >= args.len) return q.fail(d, "opaque elided lifetime");
                args[count] = .of(.region, c.output.?);
                count += 1;
            }
        }
    } else for (0..c.regions) |i| {
        const index: u32 = @intCast(i);
        const region = try q.types.make(.{ .re_bound = .{ .depth = c.depth, .index = index } });
        args[count] = .of(.region, region);
        count += 1;
    }
    return q.types.make(.{ .alias = .{ .kind = .opaque_, .def = target, .args = try q.types.list(args[0..count]) } });
}

test "rust.items constant radix separators suffix and overflow" {
    const t = std.testing;
    const expected: ty.Kind = .{ .prim = .usize };
    for ([_]struct { []const u8, u128 }{ .{ "0xff_usize", 255 }, .{ "0b_1_0", 2 }, .{ "012", 12 }, .{ "0o11", 9 } }) |case| try t.expectEqual(case[1], try number(case[0], expected));
    try t.expectError(error.Mismatch, number("12u64", expected));
    try t.expectError(error.Overflow, number("340282366920938463463374607431768211456", expected));
}

fn unparen(tr: *const tree.Tree, n: Index) Index {
    var i = n;
    while (i != .none and tr.tag(i) == .expr_paren) i = tr.as(.expr_paren, i).value;
    return i;
}

// Only forms whose type is fixed without contextual body inference.
pub fn inlineConstant(q: anytype, d: Def) Error!ty.Ty {
    const tr = &q.source(d).tree;
    const stmts = tr.list(q.node(d).block.stmts);
    if (stmts.len == 0) return .unit;
    const last = stmts[stmts.len - 1];
    const tail = switch (tr.get(last)) {
        .stmt_expr => |s| if (s.attrs.len != 0) return q.fail(d, "conditional inline constant tail") else if (s.semi == .yes) return .unit else unparen(tr, s.value),
        .stmt_macro => |s| if (s.semi == .yes and s.attrs.len == 0) return .unit else return q.fail(d, "inline constant macro tail"),
        .stmt_empty, .stmt_let => return .unit,
        else => return q.fail(d, "inline constant requires body inference"),
    };
    if (tail == .none) return q.fail(d, "missing inline constant tail");
    switch (tr.get(tail)) {
        .expr_cast => |x| {
            if (tr.tag(x.ty) == .ty_path) {
                const p = q.path(d, tr.as(.ty_path, x.ty).path) orelse return q.fail(d, "inline cast type");
                if (p.unresolved == 0 and p.res == .prim) return .prim(p.res.prim);
            }
        },
        .expr_tuple => |x| if (x.elems.len == 0) return .unit,
        .expr_if => |x| if (x.else_ == .none) return .unit,
        .expr_binary => |x| switch (x.op) {
            .eq, .ne, .lt, .le, .gt, .ge, .and_, .or_ => return .bool,
            .add, .sub, .mul, .div, .rem, .bit_and, .bit_or, .bit_xor, .shl, .shr => {},
        },
        .expr_call => |call| if (try arrayConstructor(q, d, tr, call)) |result| return result,
        else => {},
    }
    return q.fail(d, "inline constant requires body inference");
}

// A tuple constructor taking [T; N] fixes its sole const argument from
// the arity of the literal. The body still checks the element expressions.
fn arrayConstructor(q: anytype, d: Def, tr: *const tree.Tree, call: @FieldType(tree.Node, "expr_call")) Error!?ty.Ty {
    if (call.args.len != 1 or tr.tag(call.callee) != .expr_path) return null;
    const path = tr.as(.expr_path, call.callee).path;
    const p = q.path(d, path) orelse return null;
    if (p.unresolved != 0 or p.res != .def or q.kind(p.res.def) != .constructor) return null;
    for (tr.list(tr.as(.path, path).segments)) |seg| if (tr.as(.segment, seg).args != .none) return null;
    const arg = unparen(tr, tr.list(call.args)[0]);
    if (arg == .none or tr.tag(arg) != .expr_array) return null;
    const elems = tr.as(.expr_array, arg).elems;
    for (tr.list(elems)) |e| if (tr.tag(e) == .expr_attrs) return null;
    const owner = q.parent(p.res.def) orelse return null;
    if (q.kind(owner) != .struct_) return null;
    const g = try q.generics(owner);
    if (g.count() != 1 or g.at(0).sort != .const_ or try q.typeOf(g.at(0).def) != ty.Term.usize) return null;
    const args = q.types.items(q.types.get((try q.signature(p.res.def)).sig).sig.tys);
    if (args.len != 2) return null;
    const array = q.types.get(args[0].term());
    if (array != .array) return null;
    const n = q.types.get(array.array.len);
    if (n != .ct_param or n.ct_param.index != 0) return null;
    const len = try q.types.make(.{ .ct_int = .{ .ty = .usize, .w0 = elems.len, .w1 = 0, .w2 = 0, .w3 = 0 } });
    return try q.types.make(.{ .adt = .{ .def = owner, .args = try q.types.list(&.{.of(.const_, len)}) } });
}
