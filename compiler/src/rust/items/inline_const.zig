const tree = @import("../syntax/tree.zig");
const Def = @import("../ids.zig").Def;
const ty = @import("../types/ty.zig");
const numbers = @import("../types/numbers.zig");
const fold = @import("../types/fold.zig");
const Error = @import("../types/query.zig").Error;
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
pub fn fixed(q: anytype, t: ty.Ty) bool {
    const flags = q.types.flags(t);
    return !flags.has_param and !flags.has_infer and !flags.has_placeholder and !flags.has_err and flags.outer == 0;
}

/// Whether each region of `t` is `'static`, erased or bound inside `t`. Any other one is
/// the enclosing body's, and is lost here.
pub fn closed(q: anytype, d: Def, t: ty.Ty) Error!bool {
    const flags = q.types.flags(t);
    if (!flags.has_region) return true;
    if (flags.has_infer or flags.has_placeholder or flags.has_err or flags.outer != 0) return false;
    if (!flags.has_param) return true;
    const without = fold.eraseFree(q.types, t) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return q.gap(d, "regions of an inline constant"),
    };
    return without == t;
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

fn infer(q: anytype, d: Def, tail: Index) Error!?ty.Ty {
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
            const tokens = &q.source(d).tokens;
            const at = @backingInt(tr.token(tail));
            const tag = tokens.tags[at];
            if (q.kind(d) == .const_ and (tag == .int_lit or tag == .float_lit)) {
                const number = @import("../names/defs.zig").number(q.text(tokens.text.at(at)), tag);
                if (number.primitive) |p| return .prim(p);
                if (number.width) |w| {
                    return try q.types.make(.{ .arbitrary_int = .{ .value = .{
                        .bits = w.bits,
                        .signed = w.signed,
                    } } });
                }
            }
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
    const terms = q.types.items(q.types.field(sig.sig, .sig, .tys));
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
    // In a const block an elided argument lifetime is inferred by its enclosing body.
    var elided = false;
    var ctx: Context = .{ .unsaid = if (q.kind(d) == .anon_const) &elided else null };
    const actual = try paths.args(q, d, &ctx, def, args, .no_args);
    if (elided) return null;
    return fold.subst(q.types, result, actual) catch |err| switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        else => q.gap(d, "inline constant return type substitution"),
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
            for (tr.list(x.elems)) |e| if (tr.tag(e) == .expr_attrs or tr.tag(e) == .expr_macro) return null;
            break :blk try numbers.integerTerm(q.types, .usize, x.elems.len);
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

// Distinct anonymous definitions can denote the same closed expression.
// Never compare path spellings: even identical tokens can resolve differently.
pub fn equivalent(q: anytype, lhs: ty.Term, rhs: ty.Term) Error!bool {
    if (lhs == rhs) return true;
    if (q.types.tag(lhs) != .ct_unevaluated or q.types.tag(rhs) != .ct_unevaluated) return false;
    const x = q.types.get(lhs).ct_unevaluated;
    const y = q.types.get(rhs).ct_unevaluated;
    if (x.args != ty.Term.no_args or y.args != ty.Term.no_args) return false;
    if (q.kind(x.def) != .anon_const or q.kind(y.def) != .anon_const) return false;
    return sameExpr(q, x.def, q.column(x.def, .place).node, y.def, q.column(y.def, .place).node, 0);
}

fn sameExpr(q: anytype, a: Def, left: Index, b: Def, right: Index, depth: usize) Error!bool {
    if (depth >= 128) return false;
    const l = &q.source(a).tree;
    const r = &q.source(b).tree;
    const i = unparen(l, left);
    const j = unparen(r, right);
    if (i == .none or j == .none or l.tag(i) != r.tag(j)) return false;
    switch (l.get(i)) {
        .block => |x| {
            const y = r.as(.block, j);
            if (x.kind != .plain or y.kind != .plain or x.attrs.len != 0 or y.attrs.len != 0 or
                x.stmts.len != 1 or y.stmts.len != 1) return false;
            return sameExpr(q, a, l.list(x.stmts)[0], b, r.list(y.stmts)[0], depth + 1);
        },
        .stmt_expr => |x| {
            const y = r.as(.stmt_expr, j);
            if (x.attrs.len != 0 or y.attrs.len != 0 or x.semi != .no or y.semi != .no) return false;
            return sameExpr(q, a, x.value, b, y.value, depth + 1);
        },
        .lit => {
            const u = @backingInt(l.token(i));
            const v = @backingInt(r.token(j));
            return q.source(a).tokens.tags[u] == q.source(b).tokens.tags[v] and
                q.source(a).tokens.text.at(u) == q.source(b).tokens.text.at(v);
        },
        .expr_binary => |x| {
            const y = r.as(.expr_binary, j);
            return x.op == y.op and try sameExpr(q, a, x.lhs, b, y.lhs, depth + 1) and
                try sameExpr(q, a, x.rhs, b, y.rhs, depth + 1);
        },
        .expr_call => |x| {
            const y = r.as(.expr_call, j);
            if (x.args.len != y.args.len or !try sameExpr(q, a, x.callee, b, y.callee, depth + 1)) return false;
            for (l.list(x.args), r.list(y.args)) |u, v| {
                if (!try sameExpr(q, a, u, b, v, depth + 1)) return false;
            }
            return true;
        },
        .expr_path => |x| {
            const p = x.path;
            const t = r.as(.expr_path, j).path;
            const def = target(q, a, p) orelse return false;
            if (target(q, b, t) != def or (q.kind(def) != .fn_ and q.kind(def) != .const_)) return false;
            const lhs = try groundArgs(q, a, def, p) orelse return false;
            const rhs = try groundArgs(q, b, def, t) orelse return false;
            return lhs == rhs;
        },
        else => return false,
    }
}

fn groundArgs(q: anytype, d: Def, def: Def, path: Index) Error!?ty.List {
    const tr = &q.source(d).tree;
    const p = tr.as(.path, path);
    if (p.qself != .none or p.segments.len == 0) return null;
    const segments = tr.list(p.segments);
    for (segments[0 .. segments.len - 1]) |seg| if (tr.as(.segment, seg).args != .none) return null;
    const args = tr.as(.segment, segments[segments.len - 1]).args;
    const count = (try q.generics(def)).count();
    if (args == .none) return if (count == 0) ty.Term.no_args else null;
    if (tr.tag(args) != .angle_args) return null;
    const nodes = tr.list(tr.as(.angle_args, args).args);
    if (nodes.len != count) return null;
    for (nodes) |n| if (tr.tag(n) != .ty_path) return null;
    var ctx: Context = .{};
    const actual = try paths.args(q, d, &ctx, def, args, .no_args);
    return if (fixed(q, actual)) actual else null;
}

/// A named constant has no enclosing body to supply an expected type.
/// Its signature reads the initializer as well as the declaration. The
/// body is still checked and evaluated against that signature as usual.
pub fn named(q: anytype, d: Def) Error!ty.Ty {
    q.read(d, .body);
    const value = q.node(d).item_const.value;
    const before = q.mark();
    const inferred = tailType(q, d, value, 0) catch |err| {
        if (err != error.Cycle) return err;
        // An alias loop has no starting type. Report the first declaration
        // in source order regardless of which worker discovered the cycle.
        const fault = q.behind(err) orelse return err;
        if (fault.path.len == 0) return err;
        var first = fault.path[0].def;
        for (fault.path) |step| {
            if (step.topic != .typeOf or q.kind(step.def) != .const_ or q.node(step.def).item_const.ty != .none) {
                return err;
            }
            if (step.def.raw() < first.raw()) first = step.def;
        }
        q.forget(before);
        return q.failAt(first, q.node(first).item_const.value, "E0391 ConstantCycle");
    };
    if (inferred) |t| {
        if (fixed(q, t)) return t;
    }
    return q.failAt(d, value, "E0282");
}

// Only forms whose type is fixed without contextual body inference.
pub fn inlineConstant(q: anytype, d: Def) Error!?ty.Ty {
    return blockType(q, d, q.column(d, .place).node, 0);
}

fn expandedType(q: anytype, d: Def, n: Index, depth: u32) Error!?ty.Ty {
    if (depth >= 128) return q.gap(d, "inline constant expansion depth");
    const out = q.fact(d, .body).output(.{ .buffer = q.bufferOf(d), .node = n }) orelse
        return q.gap(d, "inline constant macro tail");
    const saved = q.expansion;
    defer q.expansion = saved;
    q.expansion = .{ .owner = d, .depth = q.stack.items.len, .buffer = out.buffer };
    return tailType(q, d, out.node, depth + 1);
}

fn blockType(q: anytype, d: Def, n: Index, depth: u32) Error!?ty.Ty {
    const tr = &q.source(d).tree;
    const stmts = tr.list(tr.as(.block, n).stmts);
    if (stmts.len == 0) return .unit;
    const last = stmts[stmts.len - 1];
    const tail = switch (tr.get(last)) {
        .stmt_expr => |s| if (s.attrs.len != 0)
            return q.gap(d, "conditional inline constant tail")
        else if (s.semi == .yes)
            return .unit
        else
            unparen(tr, s.value),
        .stmt_macro => |s| if (s.attrs.len != 0)
            return q.gap(d, "conditional inline constant tail")
        else if (s.semi == .yes)
            return .unit
        else
            return expandedType(q, d, last, depth),
        .stmt_empty, .stmt_let => return .unit,
        else => return null,
    };
    return tailType(q, d, tail, depth);
}

fn tailType(q: anytype, d: Def, n: Index, depth: u32) Error!?ty.Ty {
    const tr = &q.source(d).tree;
    const tail = unparen(tr, n);
    if (tail == .none) return q.gap(d, "missing inline constant tail");
    switch (tr.get(tail)) {
        .block => |b| if (b.kind == .plain and b.attrs.len == 0 and b.label.unwrap() == null) {
            if (depth >= 128) return q.gap(d, "inline constant block depth");
            return blockType(q, d, tail, depth + 1);
        },
        .expr_assign, .expr_assign_op, .expr_while, .expr_for => return .unit,
        .expr_builtin => {
            const cr = q.fact(d, .body);
            if (comptime @hasField(@TypeOf(cr.*), "builtins")) {
                if (cr.builtins.offsets.contains(.{ .buffer = q.bufferOf(d), .node = tail })) return .usize;
            }
        },
        .expr_macro => return expandedType(q, d, tail, depth),
        .expr_cast => |x| {
            if (tr.tag(x.ty) == .ty_path) {
                const p = q.path(d, tr.as(.ty_path, x.ty).path) orelse return q.gap(d, "inline cast type");
                if (p.unresolved == 0 and p.res == .prim) return .prim(p.res.prim);
            }
        },
        .expr_tuple => |x| if (x.elems.len == 0) return .unit,
        .expr_if => |x| if (x.else_ == .none) return .unit,
        .expr_binary => |x| switch (x.op) {
            .eq, .ne, .lt, .le, .gt, .ge, .and_, .or_ => return .bool,
            .add, .sub, .mul, .div, .rem, .bit_and, .bit_or, .bit_xor, .shl, .shr => {},
        },
        else => {},
    }
    if (try infer(q, d, tail)) |result| return result;
    return null;
}
