const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const numbers = @import("../types/numbers.zig");
const fold = @import("../types/fold.zig");
const paths = @import("paths.zig");
const params = @import("generics.zig");
const Context = @import("context.zig").Context;
const query = @import("../types/query.zig");
const Error = query.Error;
const Def = ids.Def;
const Index = tree.Index;
const math = std.math;
const mem = std.mem;
const testing = std.testing;

const mismatched_types = "E0308";

pub fn typeOf(q: anytype, d: Def) Error!ty.Ty {
    var c: Context = .{};
    var header: u32 = 0;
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
            const owner = query.definer(q, d) orelse return q.fail(d, "opaque without parent");
            if (q.kind(owner) == .fn_ or q.kind(owner) == .assoc_fn) {
                const sig = try q.outline(owner);
                c.regions = sig.regions;
                const terms = q.types.items(q.types.field(sig.sig, .sig, .tys));
                const ret = terms[terms.len - 1].term();
                const k = q.types.get(ret);
                if (k == .alias and k.alias.def == d) return ret;
                // `'_` in a bound counts as a capture, as it does where the signature names this type.
                c.output = sig.elided;
            }
            return opaqueType(q, owner, &c, d);
        },
        .static, .const_, .assoc_const => c.output = .re_static,
        .impl => {
            c.impl_region = &header;
            c.shown = true;
        },
        .field => if (try params.fieldOwner(q, d)) |owner| {
            const g = try q.generics(owner);
            if (g.count() != 0 and g.at(0).synthetic and g.at(0).sort == .region)
                c.output = try q.types.make(.{ .re_param = .{ .index = 0, .name = .empty } });
        },
        .type_alias => {},
        .param_const, .assoc_type => c.named = true,
        else => return q.fail(d, "definition has no declared type"),
    }
    const n = switch (q.node(d)) {
        inline .item_const, .item_static, .field, .param_const, .item_type => |x| x.ty,
        .item_impl => |x| x.self,
        else => return q.fail(d, "missing type syntax"),
    };
    if (n == .none) {
        if (q.kind(d) == .const_) return @import("inline_const.zig").named(q, d);
        if (q.kind(d) == .assoc_type) {
            return q.types.make(.{ .alias = .{ .def = d, .args = try q.identity(d), .kind = .projection } });
        }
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
    return noted(q, d, c, t, false);
}

/// Whether `d` is an `async fn` or one that yields, with a body: see `Context.shown`.
pub fn shows(q: anytype, d: Def) bool {
    const n = q.node(d);
    return n == .item_fn and n.item_fn.flags.suspends() and n.item_fn.body != .none;
}

/// The lifetime that a path does not show: `R` for `R<'_>`.
pub fn hidden(q: anytype, d: Def, c: *Context) Error!ty.Region {
    return noted(q, d, c, .none, true);
}

fn noted(q: anytype, d: Def, c: *Context, t: tree.OptToken, unseen: bool) Error!ty.Region {
    const r = try resolve(q, d, c, t, unseen);
    if (c.said) |said| try said.add(q, r, c.said_depth);
    return r;
}

fn resolve(q: anytype, d: Def, c: *Context, t: tree.OptToken, unseen: bool) Error!ty.Region {
    if (t.unwrap()) |tok| {
        const src = q.source(d);
        const name = src.tokens.text.at(@backingInt(tok));
        const text = q.text(name);
        if (mem.eql(u8, text, "'static")) return .re_static;
        if (!mem.eql(u8, text, "'_")) {
            var at: ?*const Context = c;
            var depth: u32 = 0;
            while (at) |inner| : ({
                at = inner.around;
                depth += 1;
            }) {
                if (inner.binder.names.len == 0) continue;
                const of = q.src(d, .{ .buffer = inner.binder.buffer, .node = .none });
                for (of.tree.list(inner.binder.names), 0..) |param, i| {
                    if (of.tree.tag(param) != .param_lifetime) return q.fail(d, "non-region binder");
                    if (of.tokens.text.at(@backingInt(of.tree.as(.param_lifetime, param).name)) == name)
                        return q.types.make(.{ .re_bound = .{ .depth = depth, .index = @intCast(i) } });
                }
            }
            var g = c.generics orelse try q.generics(d);
            while (true) {
                for (g.own, 0..) |p, i| {
                    if (p.sort == .region and p.name == name)
                        return q.types.make(.{ .re_param = .{
                            .index = g.start + @as(u32, @intCast(i)),
                            .name = name,
                        } });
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
    if (unseen and c.shown and (c.impl_region != null or c.input)) return q.fail(d, "E0726");
    if (c.impl_region) |next| {
        const i = next.*;
        const g = try q.generics(if (q.kind(d) == .param_impl)
            q.parent(d) orelse return q.fail(d, "argument owner")
        else
            d);
        if (i >= g.own.len or !g.own[i].synthetic or g.own[i].sort != .region) return q.fail(d, "E0106");
        next.* = i + 1;
        return q.types.make(.{ .re_param = .{ .index = g.start + i, .name = .empty } });
    }
    if (!c.input) {
        if (c.unsaid) |found| {
            found.* = true;
            return .re_erased;
        }
        if (c.output) |r| return r;
        const around = if (c.shut) null else c.around;
        if (around == null) return q.fail(d, if (c.named and !c.shut and !unseen) "E0637" else "E0106");
        // The object's binder lies between this place and the elided region's.
        return fold.shift(q.types, try noted(q, d, around.?, .none, unseen), 1) catch |err| switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            else => q.fail(d, "elided region binder"),
        };
    }
    const index = c.regions;
    c.regions = math.add(u32, index, 1) catch return q.gap(d, "region count overflow");
    return q.types.make(.{ .re_bound = .{ .depth = 0, .index = index } });
}

pub fn reference(
    q: anytype,
    d: Def,
    c: *Context,
    inner: Index,
    token: tree.OptToken,
    mutability: ty.Mutability,
) Error!ty.Ty {
    const region = try lifetime(q, d, c, token);
    const saved = c.object;
    defer c.object = saved;
    c.object = region;
    return q.types.make(.{ .ref = .{ .region = region, .ty = try lower(q, d, c, inner), .mutability = mutability } });
}

fn placeholder(q: anytype, d: Def, c: *Context, n: Index, sort: ty.Sort) Error!ty.Term {
    if (c.holes != null or !try q.anonParams(d)) return c.hole(q, d, n, sort);
    if (q.kind(d) == .fn_ or q.kind(d) == .assoc_fn or q.kind(d) == .impl) {
        const g = c.generics orelse try q.generics(d);
        const buffer = q.bufferOf(d);
        for (g.own, g.start..) |p, i| {
            const at = p.hole orelse continue;
            if (at.node == n and at.buffer == buffer and p.sort == sort) return p.term(q.types, @intCast(i));
        }
    }
    if (!c.input and (q.kind(d) == .fn_ or q.kind(d) == .assoc_fn)) return c.hole(q, d, n, sort);
    return q.fail(d, "E0121: an anonymous parameter requires a function input or an impl header");
}

pub const Column = struct {
    name: []const u8,
    value: ty.Ty,
    index: usize,

    fn before(_: void, a: Column, b: Column) bool {
        const order = mem.order(u8, a.name, b.name);
        return if (order == .eq) a.index < b.index else order == .lt;
    }
};

/// A leading comma distinguishes an empty record from the unit tuple.
/// Field names are identifiers and therefore never contain commas.
pub fn recordType(q: anytype, d: Def, columns: []Column, path: []const u8) Error!ty.Ty {
    mem.sort(Column, columns, {}, Column.before);
    var names: std.ArrayList(u8) = .empty;
    defer names.deinit(q.a);
    const values = try q.a.alloc(ty.Arg, columns.len);
    defer q.a.free(values);
    try names.append(q.a, ',');
    for (columns, values, 0..) |column, *arg, i| {
        if (i != 0) {
            if (mem.eql(u8, column.name, columns[i - 1].name)) {
                const msg = try std.fmt.allocPrint(q.a, "E0124 {s}Record[{d}].name: duplicate field `{s}`", .{
                    path,
                    column.index,
                    column.name,
                });
                defer q.a.free(msg);
                return q.fail(d, msg);
            }
            try names.append(q.a, ',');
        }
        try names.appendSlice(q.a, column.name);
        arg.* = .of(.ty, column.value);
    }
    return q.types.make(.{ .tuple = .{ .elems = try q.types.list(values), .names = try q.symbol(names.items) } });
}

pub fn lower(q: anytype, d: Def, c: *Context, n: Index) Error!ty.Ty {
    const tr = &q.source(d).tree;
    const object = c.object;
    defer c.object = object;
    if (paths.object(q, d, &n)) |nodes| return @import("bounds.zig").dynamic(q, d, c, nodes);
    // Only the directly enclosing type contributes an object lifetime.
    if (tr.tag(n) != .ty_paren) c.object = null;
    switch (tr.get(n)) {
        .ty_path => |x| return paths.path(q, d, c, x.path),
        .ty_self_implicit => return selfType(q, d),
        .ty_ref => |x| return reference(q, d, c, x.ty, x.lifetime, if (x.mutability == .mut) .mut else .not),
        .ty_ptr => |x| return q.types.make(.{ .ptr = .{
            .ty = try lower(q, d, c, x.ty),
            .mutability = if (x.mutability == .mut) .mut else .not,
        } }),
        .ty_slice => |x| return q.types.make(.{ .slice = .{ .elem = try lower(q, d, c, x.elem) } }),
        .ty_array => |x| {
            const elem = try lower(q, d, c, x.elem);
            if (tr.lengthPath(n)) |path| {
                if (q.path(d, path)) |r| {
                    if (r.res == .local) return q.types.make(.{ .slice = .{ .elem = elem } });
                }
            }
            return q.types.make(.{ .array = .{ .elem = elem, .len = try constant(q, d, c, x.len, .usize) } });
        },
        .ty_union => |x| return @import("unions.zig").lower(q, d, c, x.elems),
        .ty_fails => |x| {
            const ok: ty.Ty = if (x.ok == .none) .unit else try lower(q, d, c, x.ok);
            const err = try lower(q, d, c, x.err);
            const def = @import("error_set.zig").result(q) orelse
                return q.failAt(d, n, "`T ! E` needs a library whose enum has the language items `Ok` and `Err`");
            return q.types.make(.{ .adt = .{
                .def = def,
                .args = try q.types.list(&.{ .of(.ty, ok), .of(.ty, err) }),
            } });
        },
        .ty_maybe => |x| {
            const inner = try lower(q, d, c, x.ty);
            const def = @import("error_set.zig").option(q) orelse
                return q.failAt(d, n, "`T?` needs a library whose enum has the language items `Some` and `None`");
            return q.types.make(.{ .adt = .{ .def = def, .args = try q.types.list(&.{.of(.ty, inner)}) } });
        },
        .ty_record => |x| {
            const fields = try q.a.alloc(Column, x.elems.len);
            defer q.a.free(fields);
            for (tr.list(x.elems), fields, 0..) |child, *field, i| {
                const name = q.source(d).tokens.text.at(@backingInt(tr.token(child)));
                const member = tr.as(.field, child);
                const value = try lower(q, d, c, member.ty);
                if (member.default != .none) {
                    if (!c.input and q.kind(d) != .type_alias) {
                        return q.fail(d, "record defaults require a parameter or type alias");
                    }
                    try q.expectConst(d, member.default, value);
                }
                field.* = .{ .name = q.text(name), .value = value, .index = i };
            }
            return recordType(q, d, fields, "");
        },
        .ty_tuple => |x| {
            if (x.elems.len == 0) return .unit;
            var buf: [12]ty.Arg = undefined;
            const elems = if (x.elems.len <= buf.len) buf[0..x.elems.len] else try q.a.alloc(ty.Arg, x.elems.len);
            for (tr.list(x.elems), elems) |child, *arg| arg.* = .of(.ty, try lower(q, d, c, child));
            return q.types.make(.{ .tuple = .{ .elems = try q.types.list(elems) } });
        },
        .ty_paren => |x| return lower(q, d, c, x.ty),
        .ty_never => return .never,
        .ty_infer => return if (c.errors != .none and c.errors == n) .never else placeholder(q, d, c, n, .ty),
        .ty_impl => {
            const target = q.find(d, n) orelse return q.fail(d, "E0562");
            return switch (q.kind(target)) {
                .param_impl => q.param(target),
                .opaque_type => blk: {
                    if (q.kind(d) != .opaque_type) break :blk opaqueType(q, d, c, target);
                    // One in a bound of another captures from the signature that has both, not from the binder of the
                    // bound.
                    const owner = query.definer(q, target) orelse return q.fail(d, "opaque without parent");
                    var outer = c.*;
                    outer.regions = if (q.kind(owner) == .fn_ or q.kind(owner) == .assoc_fn)
                        (try q.outline(owner)).regions
                    else
                        0;
                    break :blk opaqueType(q, owner, &outer, target);
                },
                else => q.fail(d, "E0562"),
            };
        },
        .ty_dyn => unreachable, // `object` answers it
        .ty_fn => return @import("signature.zig").pointer(q, d, c, n),
        .ty_macro => return q.macroType(d, n, c),
        .ty_const => |x| {
            const desc = q.lang(.blaze_type_desc) orelse return q.failAt(d, n, "expected a TypeDesc language item");
            const above = q.db.above orelse return q.gap(d, "constant type evaluation");
            const term = try constant(q, d, c, x.value, try q.typeOf(desc));
            const value = q.types.get(term);
            if (value != .ct_unevaluated) return q.failAt(d, n, "expected a TypeDesc block");
            const call = value.ct_unevaluated;
            const flags = q.types.flags(call.args);
            if (flags.has_param or flags.has_placeholder or flags.has_infer) {
                const projection_trait = q.lang(.blaze_described) orelse
                    return q.gap(d, "missing description projection");
                const members = (try q.trait(projection_trait)).items;
                if (members.len != 1 or q.kind(members[0]) != .assoc_type) {
                    return q.failAt(d, n, "expected one associated type for descriptions");
                }
                const inputs = try q.types.list(&.{ .of(.ty, try q.typeOf(desc)), .of(.const_, term) });
                return q.types.make(.{ .alias = .{ .kind = .projection, .def = members[0], .args = inputs } });
            }
            const args = fold.erase(q.types, call.args) catch |err| return q.failed(d, err);
            return above.described(q, call.def, args);
        },
        .ty_typeof => return q.fail(d, "E0516"),
        .ty_unsafe_binder => return q.gap(d, "unsafe type binder"),
        .ty_pattern => |x| {
            // The inequality belongs to the binding. Its value travels as a count.
            if (tr.measure(n) != null) {
                const first = q.source(d).tokens.text.at(@backingInt(tr.token(n)));
                if (!mem.eql(u8, q.text(first), "0")) return q.fail(d, "start a measured count range at 0");
                return .usize;
            }
            // A count, unless it starts below zero.
            const below = x.ty == .none and
                tr.tag(x.pat) == .pat_range and
                q.source(d).tokens.tags[@backingInt(tr.token(x.pat))] == .minus;
            const base: ty.Ty = if (below)
                ty.Term.prim(.i32)
            else if (x.ty == .none)
                .usize
            else
                try lower(q, d, c, x.ty);
            if (x.non_null.unwrap() != null) {
                // A parameter gets its pointer from the instance: layout checks it there.
                switch (q.types.tag(base)) {
                    .ptr, .param => {},
                    else => return q.fail(d, "non-null pattern requires pointer"),
                }
                return q.types.make(.{ .pattern = .{ .ty = base, .kind = .non_null } });
            }
            const refined = try pattern(q, d, c, x.pat, base);
            return if (x.bound != .none) base else refined;
        },
        else => return q.fail(d, "expected type syntax"),
    }
}

fn pattern(q: anytype, d: Def, c: *Context, n: Index, base: ty.Ty) Error!ty.Ty {
    const tr = &q.source(d).tree;
    switch (tr.get(n)) {
        .pat_paren => |p| return pattern(q, d, c, p.pat, base),
        .pat_or => |p| {
            const alts = tr.list(p.alts);
            if (alts.len == 1) return pattern(q, d, c, alts[0], base);
            var buf: [8]ty.Arg = undefined;
            const args = if (alts.len <= buf.len) buf[0..alts.len] else try q.a.alloc(ty.Arg, alts.len);
            for (alts, args) |alt, *arg| arg.* = .of(.ty, try pattern(q, d, c, alt, base));
            return q.types.make(.{ .pattern = .{
                .ty = base,
                .kind = .alternatives,
                .alternatives = try q.types.list(args),
            } });
        },
        .pat_range => |p| {
            const k = q.types.get(base);
            if (k != .prim) return q.fail(d, "non-primitive range pattern type");
            switch (k.prim) {
                .char, .i8, .i16, .i32, .i64, .i128, .isize, .u8, .u16, .u32, .u64, .u128, .usize => {},
                .never, .str, .bool, .f16, .f32, .f64, .f128 => return q.fail(d, "range pattern base type"),
            }
            return q.types.make(.{ .pattern = .{
                .ty = base,
                .kind = if (p.kind == .half_open) .half_open else .closed,
                .start = try endpoint(q, d, c, p.start, base),
                .end = try endpoint(q, d, c, p.end, base),
            } });
        },
        else => return q.gap(d, "unsupported type pattern"),
    }
}

fn endpoint(q: anytype, d: Def, c: *Context, n: Index, base: ty.Ty) Error!ty.Const {
    if (n == .none) return .no_args;
    const src = q.source(d);
    const tr = &src.tree;
    if (tr.tag(n) == .pat_lit) {
        const value = tr.as(.pat_lit, n).value;
        if (tr.tag(value) == .block) return constant(q, d, c, value, base);
        // Nothing evaluates a bound, so it says here what the evaluation of a constant would say.
        return switch (try literal(q, d, value, base)) {
            .term => |term| term,
            .refused => |why| switch (why) {
                error.TooLarge => q.gap(d, "range bound that is too large for its type"),
                error.NoMinus => q.fail(d, "E0600"),
                error.Mismatch => q.fail(d, mismatched_types),
            },
        };
    }
    if (tr.tag(n) != .pat_path) return q.gap(d, "range pattern endpoint");
    const path = tr.as(.pat_path, n).path;
    const p = try paths.resolved(q, d, path, "unresolved range pattern endpoint");
    if (p.unresolved == 0 and p.res == .def and q.kind(p.res.def) == .const_) {
        if (try q.typeOf(p.res.def) != base) return q.fail(d, mismatched_types);
        return constant(q, d, c, path, base);
    }
    if (p.unresolved != 1 or p.res != .prim or !q.db.indexed) return q.gap(d, "associated range pattern endpoint");
    const segments = tr.list(tr.as(.path, path).segments);
    for (segments) |seg| if (tr.as(.segment, seg).args != .none) return q.gap(d, "generic range pattern endpoint");
    const name = src.tokens.text.at(@backingInt(tr.token(segments[segments.len - 1])));
    var found: ?Def = null;
    for (q.inherentItems(.{ .prim = p.res.prim }, name)) |item| {
        if (q.kind(item) != .assoc_const or try q.typeOf(q.parent(item).?) != ty.Term.prim(p.res.prim)) continue;
        if (found != null) return q.fail(d, "E0034");
        found = item;
    }
    const target = found orelse return q.fail(d, "unresolved associated range pattern endpoint");
    if ((try q.generics(target)).count() != 0) return q.gap(d, "generic associated range pattern endpoint");
    if (try q.typeOf(target) != base) return q.fail(d, mismatched_types);
    return q.types.make(.{ .ct_unevaluated = .{ .def = target, .args = .no_args } });
}

pub fn constant(q: anytype, d: Def, c: *Context, n: Index, expected: ty.Ty) Error!ty.Const {
    const src = q.source(d);
    const tr = &src.tree;
    const outer = if (tr.tag(n) == .arg_const) tr.as(.arg_const, n).value else n;
    try q.expectConst(d, outer, expected);
    if (n != outer) try q.expectConst(d, n, expected);
    const value = braced(q, d, unparen(tr, outer));
    switch (tr.get(value)) {
        .ty_infer, .expr_infer => return placeholder(q, d, c, value, .const_),
        .lit => if ((try literal(q, d, value, expected)).kept()) |term| return term,
        .expr_unary => |x| if (x.op == .neg and tr.tag(x.value) == .lit) {
            if ((try literal(q, d, value, expected)).kept()) |term| return term;
        },
        .ty_path, .expr_path, .path => {
            const p = switch (tr.get(value)) {
                inline .ty_path, .expr_path => |x| x.path,
                else => value,
            };
            const partial = try paths.resolved(q, d, p, "unresolved const path");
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
                        return q.types.make(.{ .ct_unevaluated = .{
                            .def = target,
                            .args = try paths.args(q, d, c, target, arguments, .no_args),
                        } });
                    },
                    else => {},
                }
            }
        },
        else => {},
    }
    const target = q.find(d, outer) orelse q.find(d, n) orelse return q.fail(d, "unindexed constant expression");
    if (q.kind(target) != .anon_const) return q.fail(d, "constant expression definition");
    // The default of a parameter can name only the ones before it.
    const args = if (c.generics) |g| try params.parameters(q, g) else try q.identity(d);
    return q.types.make(.{ .ct_unevaluated = .{ .def = target, .args = args } });
}

/// `{ N }` for a parameter is the parameter. Any other block is a constant of its own.
fn braced(q: anytype, d: Def, n: Index) Index {
    const tr = &q.source(d).tree;
    if (n == .none or tr.tag(n) != .block) return n;
    const block = tr.as(.block, n);
    const stmts = tr.list(block.stmts);
    if (block.kind != .plain or block.label != .none or stmts.len != 1 or tr.tag(stmts[0]) != .stmt_expr) return n;
    const tail = tr.as(.stmt_expr, stmts[0]);
    if (tail.semi == .yes or tr.tag(tail.value) != .expr_path) return n;
    const r = q.path(d, tr.as(.expr_path, tail.value).path) orelse return n;
    return if (r.res == .def and r.unresolved == 0 and q.kind(r.res.def) == .param_const) tail.value else n;
}

/// Why a type refuses a literal. `NoMinus` is a minus for a type without one, or before what is no number.
const Refused = error{ TooLarge, NoMinus, Mismatch };

/// What a type makes of a literal, or of one behind a minus.
const Literal = union(enum) {
    term: ty.Const,
    refused: Refused,

    /// Null if the type refuses it. Then the evaluation of the constant says why, and hears the lint
    /// `overflowing_literals`.
    fn kept(l: Literal) ?ty.Const {
        return switch (l) {
            .term => |term| term,
            .refused => null,
        };
    }
};

fn literal(q: anytype, d: Def, n: Index, expected: ty.Ty) Error!Literal {
    const found = bits(q, d, n, expected) catch |err| return switch (err) {
        error.TooLarge, error.NoMinus, error.Mismatch => |why| .{ .refused = why },
        error.Overflow => q.fail(d, "overflowing integer constant"),
        error.InvalidCharacter => q.fail(d, "invalid integer constant"),
        error.InvalidLiteral => q.fail(d, "invalid character literal"),
        error.Untyped => q.fail(d, "unresolved integer constant type"),
        error.NotScalar => q.gap(d, "non-scalar const literal"),
    };
    return .{ .term = try numbers.integerTerm(q.types, expected, found) };
}

/// Whether `d` is a literal that its type refuses. False too for a text that `literal` refuses, and so its use.
pub fn refused(q: anytype, d: Def) Error!bool {
    return if (bits(q, d, q.column(d, .place).node, try q.typeOf(d))) |_| false else |err| switch (err) {
        error.TooLarge, error.NoMinus, error.Mismatch => true,
        else => false,
    };
}

/// What `literal` puts in the type.
fn bits(
    q: anytype,
    d: Def,
    n: Index,
    expected: ty.Ty,
) (Refused || error{ Overflow, InvalidCharacter, InvalidLiteral, Untyped, NotScalar })!u128 {
    const scalar = q.types.tag(expected) == .prim;
    const src = q.source(d);
    const negative = src.tree.tag(n) == .expr_unary;
    const tok = @backingInt(src.tree.token(if (negative) src.tree.as(.expr_unary, n).value else n));
    const text = q.text(src.tokens.text.at(tok));
    const tag = src.tokens.tags[tok];
    if (try magnitude(tag, text, q.types.get(expected))) |value| {
        if (!scalar) return error.Untyped;
        const int = numbers.integer(q.types, expected) orelse return error.Mismatch;
        if (negative and !int.signed) return error.NoMinus;
        if (!int.fits(value, negative)) return error.TooLarge;
        return if (negative) 0 -% value else value;
    }
    if (negative and tag != .float_lit) return error.NoMinus;
    const own: ty.Prim = switch (tag) {
        .kw_true, .kw_false => .bool,
        .char_lit => .char,
        .byte_lit => .u8,
        else => return if (scalar) error.Mismatch else error.NotScalar,
    };
    if (expected != ty.Term.prim(own)) return error.Mismatch;
    return switch (tag) {
        .kw_true => 1,
        .kw_false => 0,
        else => @import("../syntax/lexer.zig").charValue(text) orelse error.InvalidLiteral,
    };
}

/// The number that the text of a literal says, before a minus. Null for a literal that is no integer.
fn magnitude(
    tag: @import("../syntax/tokens.zig").Tag,
    text: []const u8,
    expected: ty.Kind,
) error{ Overflow, InvalidCharacter, Mismatch }!?u128 {
    if (tag != .int_lit and tag != .float_lit) return null;
    if (@import("../syntax/scale.zig").parse(text) catch return error.InvalidCharacter) |n| return n;
    return if (tag == .int_lit) try number(text, expected) else null;
}

fn number(text: []const u8, expected: ty.Kind) error{ Overflow, InvalidCharacter, Mismatch }!u128 {
    const suffix = mem.findAny(u8, text, "ui") orelse text.len;
    if (suffix != text.len and (expected != .prim or !mem.eql(u8, text[suffix..], @tagName(expected.prim)))) {
        return error.Mismatch;
    }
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
        value = try math.add(u128, try math.mul(u128, value, base), digit);
        seen = true;
    }
    if (!seen) return error.InvalidCharacter;
    return value;
}

const Captures = struct {
    names: IdMap(ids.Symbol, void) = .empty,
    precise: bool = false,
    /// Inside `Fn(&T)` or `fn(&T)`, which name what they leave out themselves.
    binds: bool = false,

    fn visit(self: *Captures, q: anytype, d: Def, n: Index) Error!void {
        const src = q.source(d);
        const tr = &src.tree;
        switch (tr.get(n)) {
            .lifetime => try self.add(q, src.tokens.text.at(@backingInt(tr.token(n)))),
            .bound_outlives => |x| try self.add(q, src.tokens.text.at(@backingInt(x.lifetime))),
            .ty_ref => |x| {
                try self.add(
                    q,
                    if (x.lifetime.unwrap()) |lt| src.tokens.text.at(@backingInt(lt)) else try q.symbol("'_"),
                );
                try self.visit(q, d, x.ty);
            },
            inline .bound_use,
            .bound_trait,
            .path,
            .segment,
            .angle_args,
            .paren_args,
            .assoc_eq,
            .assoc_bound,
            .ty_path,
            .ty_ptr,
            .ty_slice,
            .ty_array,
            .ty_union,
            .ty_fails,
            .ty_maybe,
            .ty_record,
            .field,
            .ty_tuple,
            .ty_paren,
            .ty_impl,
            .ty_dyn,
            .ty_fn,
            .param,
            => |x, tag| {
                const binds = self.binds;
                defer self.binds = binds;
                if (tag == .path and params.omitted(q, d, n) != 0) try self.add(q, try q.symbol("'_"));
                if (tag == .paren_args or tag == .ty_fn) self.binds = true;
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

    fn add(self: *Captures, q: anytype, text: ids.Symbol) Error!void {
        if (self.binds and text == try q.symbol("'_")) return;
        try self.names.put(q.a, text, {});
    }

    fn has(self: Captures, name: ids.Symbol) bool {
        return self.names.contains(name);
    }
};

/// A method that a trait declares or an impl gives to one.
pub fn ofTrait(q: anytype, d: Def) bool {
    const owner = q.parent(d) orelse return false;
    return q.kind(owner) == .trait or q.kind(owner) == .impl and q.node(owner).item_impl.trait != .none;
}

/// Whether an `impl Trait` in the header of `d`, without `use<..>`, names every lifetime in scope.
pub fn capturesAll(q: anytype, d: Def, src: anytype, node: tree.Index) bool {
    const edition = src.tokens.editionAt(@backingInt(src.tree.token(node)));
    // The value of an alias or of an associated type may name each lifetime declared there, in every edition.
    return edition == .rust2024 or edition.isBlaze() or switch (q.kind(d)) {
        .type_alias, .assoc_type => true,
        .assoc_fn => ofTrait(q, d),
        else => false,
    };
}

pub fn opaqueType(q: anytype, d: Def, c: *Context, target: Def) Error!ty.Ty {
    const src = q.source(target);
    const node = q.column(target, .place).node;
    var all = capturesAll(q, d, src, node);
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
        else => return q.gap(d, "opaque type source"),
    }
    const identity = try q.identity(d);
    if (all and c.regions == 0) {
        return q.types.make(.{ .alias = .{ .kind = .opaque_, .def = target, .args = identity } });
    }
    const original = q.types.items(identity);
    var buf: [16]ty.Arg = undefined;
    const capacity = original.len + c.regions;
    const args = if (capacity <= buf.len) buf[0..capacity] else try q.a.alloc(ty.Arg, capacity);
    defer if (capacity > buf.len) q.a.free(args);
    const inferred = !all and c.output != null and set.has(try q.symbol("'_"));
    @memcpy(args[0..original.len], original);
    if (!all) {
        // An impl is chosen by all that the trait's header has, so such a type always names it.
        const header = if (q.parent(d)) |p| if (q.kind(p) == .trait) (try q.generics(d)).start else 0 else 0;
        for (args[header..original.len]) |*arg| {
            if (arg.sort != .region) continue;
            if (!(inferred and arg.term() == c.output.?) and !set.has(q.types.field(arg.term(), .re_param, .name))) {
                arg.* = .of(.region, .re_static);
            }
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
            if (i >= c.regions) return q.gap(d, "opaque lifetime binder");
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
    const t = testing;
    const expected: ty.Kind = .{ .prim = .usize };
    for ([_]struct { []const u8, u128 }{
        .{ "0xff_usize", 255 },
        .{ "0b_1_0", 2 },
        .{ "012", 12 },
        .{ "0o11", 9 },
    }) |case| {
        try t.expectEqual(case[1], try number(case[0], expected));
    }
    try t.expectError(error.Mismatch, number("12u64", expected));
    try t.expectError(error.Overflow, number("340282366920938463463374607431768211456", expected));
}

fn unparen(tr: *const tree.Tree, n: Index) Index {
    var i = n;
    while (i != .none and tr.tag(i) == .expr_paren) i = tr.as(.expr_paren, i).value;
    return i;
}

test "rust.items range pattern endpoints and alternatives" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fixture = @import("fixture.zig");
    const symbols = try a.create(@import("../symbols.zig").Symbols);
    try symbols.init(a);
    const global = try a.create(ty.Global);
    try global.init(a);
    const crate = try fixture.parse(a, symbols,
        \\const LIMIT: u32 = 40;
        \\impl u32 { const LAST: u32 = 41; }
        \\type A = u32 is 0..=LIMIT;
        \\type B = u32 is 0..u32::LAST;
        \\type C = i8 is (..-1 | 0..);
        \\type D = char is '\u{1}'..='\u{10ffff}';
        \\type E = u8 is 0..=256;
        \\type F = *const u8 is !null;
        \\struct G<T>(T is !null);
        \\type H = u8 is !null;
    );
    var db = try @import("mod.zig").Database(fixture.Crate).init(
        a,
        symbols,
        global,
        &.{&crate},
        &.{crate.count()},
        1,
        null,
    );
    var q = db.worker(a, 0);
    try q.buildIndex();
    const ts = q.types;
    for ([_][]const u8{ "A", "B" }, [_][]const u8{ "LIMIT", "LAST" }, [_]ty.PatternKind{
        .closed,
        .half_open,
    }) |alias, bound, kind| {
        const p = ts.get(try q.typeOf(crate.named(alias))).pattern;
        try testing.expectEqual(kind, p.kind);
        try testing.expectEqual(crate.named(bound), ts.field(p.end, .ct_unevaluated, .def));
    }
    const union_ty = ts.get(try q.typeOf(crate.named("C"))).pattern;
    try testing.expectEqual(.alternatives, union_ty.kind);
    const ranges = ts.items(union_ty.alternatives);
    try testing.expectEqual(2, ranges.len);
    const left = ts.get(ranges[0].term()).pattern;
    const right = ts.get(ranges[1].term()).pattern;
    try testing.expectEqual(ty.Term.no_args, left.start);
    try testing.expectEqual(math.maxInt(u32), ts.field(left.end, .ct_int, .w3));
    try testing.expectEqual(0, ts.field(right.start, .ct_int, .w0));
    try testing.expectEqual(ty.Term.no_args, right.end);
    const chars = ts.get(try q.typeOf(crate.named("D"))).pattern;
    try testing.expectEqual(0x10ffff, ts.field(chars.end, .ct_int, .w0));
    try testing.expectError(error.Reported, q.typeOf(crate.named("E")));
    try testing.expectEqual(.non_null, ts.field(try q.typeOf(crate.named("F")), .pattern, .kind));
    try testing.expectEqual(.param, ts.tag(ts.field(try q.typeOf(crate.first(.field)), .pattern, .ty)));
    try testing.expectError(error.Reported, q.typeOf(crate.named("H")));
}
