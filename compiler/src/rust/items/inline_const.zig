const tree = @import("../syntax/tree.zig");
const Def = @import("../ids.zig").Def;
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const Error = @import("query.zig").Error;
const paths = @import("paths.zig");
const lower = @import("lower.zig");
const Context = @import("context.zig").Context;
const Index = tree.Index;

fn unparen(tr: *const tree.Tree, node: Index) Index {
    var n = node;
    while (n != .none and tr.tag(n) == .expr_paren) n = tr.as(.expr_paren, n).value;
    return n;
}

fn target(q: anytype, d: Def, path: Index) ?Def {
    const p = q.path(d, path) orelse return null;
    return if (p.unresolved == 0 and p.res == .def) p.res.def else null;
}

// An escaping bound region needs a call-site replacement. Static regions
// and regions bound by a nested function pointer can be kept intact.
fn fixed(q: anytype, t: ty.Ty) bool {
    const flags = q.types.flags(t);
    return !flags.has_param and !flags.has_infer and !flags.has_placeholder and !flags.has_err and flags.outer == 0;
}

fn declared(q: anytype, d: Def, path: Index) Error!?ty.Ty {
    const def = target(q, d, path) orelse return null;
    switch (q.kind(def)) {
        .struct_, .union_, .variant, .const_, .assoc_const, .param_const, .static => {},
        .constructor => if (q.types.get(try q.typeOf(def)) == .fn_def) return null,
        else => return null,
    }
    const t = try q.typeOf(def);
    return if (fixed(q, t)) t else null;
}

pub fn infer(q: anytype, d: Def, tail: Index) Error!?ty.Ty {
    const tr = &q.source(d).tree;
    switch (tr.get(tail)) {
        .expr_path => |x| return declared(q, d, x.path),
        .expr_struct => |x| return declared(q, d, x.path),
        .expr_borrow => |x| {
            if (x.raw != .not or x.mutability != .not) return null;
            const value = unparen(tr, x.value);
            if (value == .none or tr.tag(value) != .expr_struct) return null;
            const inner = try declared(q, d, tr.as(.expr_struct, value).path) orelse return null;
            return try q.types.make(.{ .ref = .{ .region = .re_static, .mutability = .not, .ty = inner } });
        },
        .expr_call => |call| return resultType(q, d, call, true),
        .lit => {
            const tag = q.source(d).tokens.tags[@backingInt(tr.token(tail))];
            return switch (tag) {
                .kw_true, .kw_false => .bool,
                .char_lit => .prim(.char),
                .byte_lit => .prim(.u8),
                else => null,
            };
        },
        else => return null,
    }
}

fn resultType(q: anytype, d: Def, call: @FieldType(tree.Node, "expr_call"), allow_constructor: bool) Error!?ty.Ty {
    const tr = &q.source(d).tree;
    const callee = unparen(tr, call.callee);
    if (callee == .none or tr.tag(callee) != .expr_path) return null;
    const path = tr.as(.expr_path, callee).path;
    const def = target(q, d, path) orelse return null;
    switch (q.kind(def)) {
        .constructor => if (q.types.get(try q.typeOf(def)) != .fn_def) return null,
        .fn_, .assoc_fn => {},
        else => return null,
    }
    const sig = try q.signature(def);
    const terms = q.types.items(q.types.get(sig.sig).sig.tys);
    const result = terms[terms.len - 1].term();
    if (fixed(q, result)) return result;
    const segs = tr.list(tr.as(.path, path).segments);
    if (segs.len == 0) return null;
    for (segs[0 .. segs.len - 1]) |seg| if (tr.as(.segment, seg).args != .none) return null;
    const args = tr.as(.segment, segs[segs.len - 1]).args;
    if (args == .none) {
        if (!allow_constructor or q.kind(def) != .constructor or call.args.len != 1 or terms.len != 2) return null;
        return arrayConstructor(q, d, def, terms[0].term(), tr.list(call.args)[0]);
    }
    if (q.kind(def) != .fn_ or q.types.flags(result).outer != 0 or tr.tag(args) != .angle_args) return null;
    const nodes = tr.list(tr.as(.angle_args, args).args);
    if (nodes.len != (try q.generics(def)).count()) return null;
    for (nodes) |n| if (tr.tag(n) == .ty_infer) return null;
    var ctx: Context = .{};
    const actual = try paths.args(q, d, &ctx, def, args, .no_args);
    return fold.subst(q.types, result, actual) catch |err| switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        else => q.fail(d, "inline constant return type substitution"),
    };
}

// A tuple constructor taking [T; N] fixes its sole const argument from
// the array length. The body still checks the element expressions.
fn arrayConstructor(q: anytype, d: Def, def: Def, input: ty.Ty, arg: Index) Error!?ty.Ty {
    const owner = q.parent(def) orelse return null;
    if (q.kind(owner) != .struct_) return null;
    const g = try q.generics(owner);
    if (g.count() != 1 or g.at(0).sort != .const_ or try q.typeOf(g.at(0).def) != ty.Term.usize) return null;
    const array = q.types.get(input);
    if (array != .array) return null;
    const n = q.types.get(array.array.len);
    if (n != .ct_param or n.ct_param.index != 0) return null;
    const tr = &q.source(d).tree;
    const value = unparen(tr, arg);
    if (value == .none) return null;
    var ctx: Context = .{};
    const len = switch (tr.get(value)) {
        .expr_array => |x| blk: {
            for (tr.list(x.elems)) |e| if (tr.tag(e) == .expr_attrs) return null;
            break :blk try q.types.make(.{ .ct_int = .{ .ty = .usize, .w0 = x.elems.len, .w1 = 0, .w2 = 0, .w3 = 0 } });
        },
        .expr_repeat => |x| try lower.constant(q, d, &ctx, x.len, .usize),
        .expr_call => |call| blk: {
            const actual = q.types.get(try resultType(q, d, call, false) orelse return null);
            if (actual != .array) return null;
            break :blk actual.array.len;
        },
        else => return null,
    };
    return try q.types.make(.{ .adt = .{ .def = owner, .args = try q.types.list(&.{.of(.const_, len)}) } });
}
