const std = @import("std");
const h = @import("../hir.zig");
const t = @import("../../syntax/tree.zig");
const ids = @import("../../ids.zig");
const defs = @import("../../names/defs.zig");
const Symbols = @import("../../symbols.zig").Symbols;
const I = t.Index;
const A = std.mem.Allocator;
const Place = defs.Place;
const E = h.Expr;
const P = h.Pat;
const List = std.ArrayList;

pub const Error = @import("builtin.zig").Error || A.Error || error{
    BodyOwner,
    MissingBody,
    LazyBody,
    CoroutineFunction,
    VariadicParameter,
    BodyDepth,
    BodyTooLarge,
    UnresolvedPath,
    MissingBinding,
    MissingDefinition,
    QualifiedPath,
    GenericArguments,
    UnexpandedMacro,
    ExpansionRoot,
    StatementExpansion,
    InvalidLiteral,
    UnknownParameter,
    PatternSyntax,
    ExpressionSyntax,
    BuiltinExpression,
    YeetExpression,
    TryBlock,
    ForAwait,
    LoopTarget,
    ClosureBinder,
    ClosureFlags,
    InvalidField,
    AssignmentPattern,
    Await,
    RangeExpression,
    CoroutineBlock,
};

pub fn lower(a: A, names: anytype, owner: ids.Def, symbols: *Symbols) Error!h.Body {
    const place = names.row(owner).place;
    var b: Builder(@TypeOf(names)) = .{ .a = a, .names = names, .symbols = symbols, .buffer = place.buffer, .owner = owner };
    const tr = b.tree();
    var params: []P = &.{};
    const n = switch (tr.get(place.node)) {
        .item_fn => |x| blk: {
            if (x.flags.is_async or x.flags.is_gen) return error.CoroutineFunction;
            if (x.flags.variadic) return error.VariadicParameter;
            params = try a.alloc(P, x.params.len);
            for (tr.list(x.params), params) |param, *dest| {
                dest.* = switch (tr.get(param)) {
                    .param => |p| try b.pat(p.pat.unwrap() orelse return error.UnknownParameter, true),
                    .param_self => |p| try b.bindSelf(param, p.by_ref == .no and p.mutability == .mut),
                    else => return error.UnknownParameter,
                };
            }
            break :blk x.body;
        },
        .item_static => |x| x.value,
        .item_const => |x| x.value,
        .expr_builtin => if (names.row(owner).kind == .global_asm) place.node else return error.BodyOwner,
        else => return error.BodyOwner,
    };
    const value = try b.expr(n.unwrap() orelse return error.MissingBody);
    return .{ .owner = owner, .params = params, .value = value, .exprs = b.exprs.items, .expr_origins = b.origins.items, .pats = b.pats.items, .pat_origins = b.pat_origins.items, .ty_nodes = b.types.items, .locals = b.locals.items, .arms = b.arms.items, .stmts = b.stmts.items, .field_inits = b.fields.items, .field_pats = b.pattern_fields.items, .extra = b.words.items };
}

fn reserve(comptime T: type, a: A, items: *List(T), count: u32) Error!u32 {
    const start = items.items.len;
    if (start > std.math.maxInt(u32) - count) return error.BodyTooLarge;
    try items.resize(a, start + count);
    return @intCast(start);
}
fn Builder(comptime Names: type) type {
    return struct {
        const B = @This();
        a: A,
        names: Names,
        symbols: *Symbols,
        owner: ids.Def,
        buffer: ids.Buffer,
        depth: u16 = 0,
        target: ?E = null,
        exprs: List(h.Node) = .empty,
        origins: List(h.Origin) = .empty,
        pats: List(h.PatNode) = .empty,
        pat_origins: List(h.Origin) = .empty,
        types: List(h.Origin) = .empty,
        locals: List(h.LocalInfo) = .empty,
        arms: List(h.Arm) = .empty,
        stmts: List(h.Stmt) = .empty,
        fields: List(h.FieldInit) = .empty,
        pattern_fields: List(h.FieldPat) = .empty,
        words: List(u32) = .empty,
        bindings: std.AutoHashMapUnmanaged(Place, h.Local) = .empty,
        labels: std.AutoHashMapUnmanaged(Place, E) = .empty,
        children: std.AutoHashMapUnmanaged(Place, ids.Def) = .empty,
        indexed: bool = false,
        closures: []h.Closure = &.{},
        paths: []h.Path = &.{},

        fn source(b: *B) *const defs.Source {
            return &b.names.sources()[@backingInt(b.buffer)];
        }
        fn tree(b: *B) *const t.Tree {
            return &b.source().tree;
        }
        fn placeOf(b: *B, i: I) Place {
            return .{ .buffer = b.buffer, .node = i };
        }
        fn origin(b: *B, i: I) h.Origin {
            return .{ .place = b.placeOf(i), .token = b.tree().token(i) };
        }
        fn text(b: *B, tok: t.Token) ids.Symbol {
            return b.source().tokens.text[@backingInt(tok)];
        }
        fn child(b: *B, i: I) Error!ids.Def {
            if (!b.indexed) {
                for (b.names.children(b.owner)) |d| try b.children.put(b.a, b.names.row(d).place, d);
                b.indexed = true;
            }
            return b.children.get(b.placeOf(i)) orelse error.MissingDefinition;
        }
        fn push(b: *B, i: I, node: h.Node) Error!E {
            const id = try reserve(h.Node, b.a, &b.exprs, 1);
            b.exprs.items[id] = node;
            try b.origins.append(b.a, b.origin(i));
            return @fromBackingInt(id);
        }
        fn pushPat(b: *B, i: I, node: h.PatNode) Error!P {
            const id = try reserve(h.PatNode, b.a, &b.pats, 1);
            b.pats.items[id] = node;
            try b.pat_origins.append(b.a, b.origin(i));
            return @fromBackingInt(id);
        }
        fn tyNode(b: *B, i: I) Error!h.TyNode {
            const id = try reserve(h.Origin, b.a, &b.types, 1);
            b.types.items[id] = b.origin(i);
            return @fromBackingInt(id);
        }
        fn optType(b: *B, i: I) Error!h.Opt(h.TyNode) {
            return if (i == .none) .none else .of(try b.tyNode(i));
        }
        fn opt(b: *B, i: I) Error!h.Opt(E) {
            return if (i == .none) .none else .of(try b.expr(i));
        }
        fn pathStore(b: *B, data: h.Path) Error!*const h.Path {
            if (b.paths.len == 0) b.paths = try b.a.alloc(h.Path, 16);
            const p = &b.paths[0];
            b.paths = b.paths[1..];
            p.* = data;
            return p;
        }
        fn lookup(b: *B, i: I) Error!defs.Partial {
            const p = b.names.path(b.placeOf(i)) orelse return error.UnresolvedPath;
            if (p.res == .err) return error.UnresolvedPath;
            return p;
        }
        fn pathExpr(b: *B, i: I) Error!h.Node {
            const p = try b.lookup(i);
            if (p.res == .local and p.unresolved == 0) return .{ .local = b.bindings.get(p.res.local) orelse return error.MissingBinding };
            return .{ .path = try b.path(i, p) };
        }
        fn path(b: *B, i: I, res: defs.Partial) Error!*const h.Path {
            const tr = b.tree();
            const x = tr.as(.path, i);
            if (x.qself != .none) return error.QualifiedPath;
            const segs = tr.list(x.segments);
            if (res.unresolved > segs.len) return error.UnresolvedPath;
            for (segs) |seg| if (tr.as(.segment, seg).args != .none) return error.GenericArguments;
            const rest = try b.a.alloc(ids.Symbol, res.unresolved);
            for (segs[segs.len - rest.len ..], rest) |seg, *dest| dest.* = b.text(tr.token(seg));
            return b.pathStore(.{ .base = .{ .res = res.res }, .args = &.{}, .rest = rest });
        }
        fn addLocal(b: *B, i: I, name: ids.Symbol, kind: @FieldType(h.LocalInfo, "kind")) Error!h.Local {
            const id = try reserve(h.LocalInfo, b.a, &b.locals, 1);
            b.locals.items[id] = .{ .name = name, .origin = b.origin(i), .kind = kind };
            return @fromBackingInt(id);
        }
        fn bindSelf(b: *B, i: I, mutable: bool) Error!P {
            const l = try b.addLocal(i, @import("../../symbols.zig").known("self"), .self);
            try b.bindings.put(b.a, b.placeOf(i), l);
            return b.pushPat(i, .{ .bind = .{ .local = l, .mode = .{ .is_mut = mutable }, .sub = .none } });
        }
        fn expand(b: *B, i: I) Error!I {
            if (comptime @hasDecl(@TypeOf(b.names.*), "output")) {
                const out = b.names.output(b.placeOf(i)) orelse return error.UnexpandedMacro;
                b.buffer = out.buffer;
                return out.node;
            }
            return error.ExpansionRoot;
        }
        fn active(b: *B, list: t.List) Error![]const I {
            const nodes = b.tree().list(list);
            if (comptime !@hasDecl(@TypeOf(b.names.*), "active")) return nodes;
            for (nodes, 0..) |n, i| {
                if (b.names.active(b.placeOf(n))) continue;
                var result: List(I) = .empty;
                try result.appendSlice(b.a, nodes[0..i]);
                for (nodes[i + 1 ..]) |entry| if (b.names.active(b.placeOf(entry))) {
                    try result.append(b.a, entry);
                };
                return result.items;
            }
            return nodes;
        }
        fn sequence(b: *B, comptime T: type, list: t.List, param: bool) Error!h.Range(T) {
            const nodes = try b.active(list);
            const start = try reserve(u32, b.a, &b.words, @intCast(nodes.len));
            for (nodes, start..) |n, j| {
                const v = if (T == P) try b.pat(n, param) else try b.expr(n);
                b.words.items[j] = @backingInt(v);
            }
            return .{ .start = start, .len = @intCast(nodes.len) };
        }
        fn endpoint(b: *B, i: I) Error!h.Opt(E) {
            if (i == .none) return .none;
            return .of(switch (b.tree().get(i)) {
                .pat_lit => |x| try b.expr(x.value),
                .pat_path => |x| try b.push(i, try b.pathExpr(x.path)),
                else => return error.PatternSyntax,
            });
        }
        fn pat(b: *B, i: I, param: bool) Error!P {
            if (b.depth >= 256) return error.BodyDepth;
            b.depth += 1;
            defer b.depth -= 1;
            const tr = b.tree();
            const node: h.PatNode = switch (tr.get(i)) {
                .pat_macro => {
                    const saved = b.buffer;
                    defer b.buffer = saved;
                    return b.pat(try b.expand(i), param);
                },
                .pat_paren => |x| return b.pat(x.pat, param),
                .pat_wild => .wild,
                .pat_rest => .rest,
                .pat_never => .never,
                .pat_bind => |x| blk: {
                    const r = try b.lookup(i);
                    if (r.res != .local) break :blk .{ .path = try b.pathStore(.{ .base = .{ .res = r.res }, .args = &.{}, .rest = &.{} }) };
                    const entry = try b.bindings.getOrPut(b.a, r.res.local);
                    if (!entry.found_existing) entry.value_ptr.* = try b.addLocal(i, b.text(x.name), if (param) .param else .binding);
                    const local = entry.value_ptr.*;
                    break :blk .{ .bind = .{ .local = local, .mode = x.flags, .sub = if (x.sub == .none) .none else .of(try b.pat(x.sub, param)) } };
                },
                .pat_path => |x| .{ .path = try b.path(x.path, try b.lookup(x.path)) },
                .pat_lit => |x| .{ .value = try b.expr(x.value) },
                .pat_range => |x| .{ .range = .{ .start = try b.endpoint(x.start), .end = try b.endpoint(x.end), .closed = x.kind == .closed } },
                .pat_ref => |x| .{ .ref = .{ .mutability = @fromBackingInt(@backingInt(x.mutability)), .pat = try b.pat(x.pat, param) } },
                .pat_deref => |x| .{ .deref = try b.pat(x.pat, param) },
                .pat_box => |x| .{ .box = try b.pat(x.pat, param) },
                .pat_tuple => |x| .{ .tuple = try b.sequence(P, x.elems, param) },
                .pat_slice => |x| .{ .slice = try b.sequence(P, x.elems, param) },
                .pat_or => |x| .{ .or_ = try b.sequence(P, x.alts, param) },
                .pat_guard => |x| .{ .guard = .{ .pat = try b.pat(x.pat, param), .cond = try b.expr(x.cond) } },
                .pat_tuple_struct => |x| .{ .tuple_struct = .{ .path = try b.path(x.path, try b.lookup(x.path)), .elems = try b.sequence(P, x.elems, param) } },
                .pat_struct => |x| blk: {
                    const enabled = try b.active(x.fields);
                    const start = try reserve(h.FieldPat, b.a, &b.pattern_fields, @intCast(enabled.len));
                    for (enabled, start..) |n, j| {
                        const f = tr.as(.pat_field, n);
                        const v = try b.pat(f.pat, param);
                        b.pattern_fields.items[j] = .{ .name = b.text(f.name), .pat = v };
                    }
                    break :blk .{ .struct_ = .{ .path = try b.path(x.path, try b.lookup(x.path)), .fields = .{ .start = start, .len = @intCast(enabled.len) }, .rest = x.rest == .yes } };
                },
                else => return error.PatternSyntax,
            };
            return b.pushPat(i, node);
        }

        fn block(b: *B, i: I, x: @FieldType(t.Node, "block")) Error!E {
            switch (x.kind) {
                .plain, .unsafe_ => {},
                .const_ => return b.push(i, .{ .const_block = try b.child(i) }),
                .try_ => return error.TryBlock,
                else => return error.CoroutineBlock,
            }
            const tr = b.tree();
            const id = try b.push(i, .err);
            if (x.label != .none) try b.labels.put(b.a, b.placeOf(i), id);
            const stmts = try b.active(x.stmts);
            var count: u32 = @intCast(stmts.len);
            for (stmts, 0..) |n, j| {
                const last = j + 1 == stmts.len;
                const omit = switch (tr.tag(n)) {
                    .stmt_empty => true,
                    .stmt_expr => last and tr.as(.stmt_expr, n).semi == .no,
                    .stmt_macro => last and tr.as(.stmt_macro, n).semi == .no,
                    else => false,
                };
                count -= @intFromBool(omit);
            }
            const start = try reserve(h.Stmt, b.a, &b.stmts, count);
            var len: u32 = 0;
            var tail: h.Opt(E) = .none;
            for (stmts, 0..) |n, j| {
                const stmt: h.Stmt = switch (tr.get(n)) {
                    .stmt_empty => continue,
                    .stmt_let => |s| blk: {
                        var init = try b.opt(s.init);
                        if (s.is_super == .yes) if (init.unwrap()) |v| {
                            init = .of(try b.push(n, .{ .use_temp = v }));
                        };
                        break :blk .{ .let = .{ .pat = try b.pat(s.pat, false), .ty = try b.optType(s.ty), .init = init, .else_ = try b.opt(s.else_) } };
                    },
                    .stmt_expr, .stmt_macro => blk: {
                        const is_macro = tr.tag(n) == .stmt_macro;
                        const semi = if (is_macro) tr.as(.stmt_macro, n).semi == .yes else tr.as(.stmt_expr, n).semi == .yes;
                        const v = try b.expr(if (is_macro) n else tr.as(.stmt_expr, n).value);
                        if (!semi and j + 1 == stmts.len) {
                            tail = .of(v);
                            continue;
                        }
                        break :blk .{ .expr = .{ .value = v, .semi = semi } };
                    },
                    else => .{ .item = try b.child(n) },
                };
                b.stmts.items[start + len] = stmt;
                len += 1;
            }
            b.exprs.items[@backingInt(id)] = .{ .block = .{ .stmts = .{ .start = start, .len = len }, .tail = tail, .is_unsafe = x.kind == .unsafe_, .labelled = x.label != .none } };
            return id;
        }
        fn label(b: *B, i: I, tok: t.OptToken) Error!E {
            if (tok == .none) return b.target orelse error.LoopTarget;
            const r = try b.lookup(i);
            if (r.res != .label) return error.LoopTarget;
            return b.labels.get(r.res.label) orelse error.LoopTarget;
        }
        const Lang = @import("../../items/query.zig").LangItem;

        fn lang(b: *B, item: Lang) Error!*const h.Path {
            return b.pathStore(.{ .base = .{ .lang = item }, .args = &.{}, .rest = &.{} });
        }
        fn call(b: *B, i: I, item: Lang, v: E) Error!E {
            const start = try reserve(u32, b.a, &b.words, 1);
            b.words.items[start] = @backingInt(v);
            return b.push(i, .{ .call = .{ .callee = try b.push(i, .{ .path = try b.lang(item) }), .args = .{ .start = start, .len = 1 } } });
        }
        fn variant(b: *B, i: I, item: Lang, v: P) Error!P {
            const start = try reserve(u32, b.a, &b.words, 1);
            b.words.items[start] = @backingInt(v);
            return b.pushPat(i, .{ .tuple_struct = .{ .path = try b.lang(item), .elems = .{ .start = start, .len = 1 } } });
        }
        fn twoArms(b: *B, yes: P, a: E, no: P, c: E) Error!h.Range(h.Arm) {
            const start = try reserve(h.Arm, b.a, &b.arms, 2);
            b.arms.items[start] = .{ .pat = yes, .guard = .none, .body = a };
            b.arms.items[start + 1] = .{ .pat = no, .guard = .none, .body = c };
            return .{ .start = start, .len = 2 };
        }
        const Temp = struct { pat_id: P, value: E };
        fn temp(b: *B, i: I, mutable: bool) Error!Temp {
            const l = try b.addLocal(i, .empty, .temp);
            return .{ .pat_id = try b.pushPat(i, .{ .bind = .{ .local = l, .mode = .{ .is_mut = mutable }, .sub = .none } }), .value = try b.push(i, .{ .local = l }) };
        }
        fn question(b: *B, i: I, value: I) Error!h.Node {
            const input = try b.call(i, .branch, try b.expr(value));
            const success = try b.temp(i, false);
            const residual = try b.temp(i, false);
            const ret = try b.push(i, .{ .return_ = .of(try b.call(i, .from_residual, residual.value)) });
            const arms = try b.twoArms(try b.variant(i, .Continue, success.pat_id), success.value, try b.variant(i, .Break, residual.pat_id), ret);
            return .{ .match = .{ .value = input, .arms = arms, .source = .question } };
        }
        fn forLoop(b: *B, i: I, x: @FieldType(t.Node, "expr_for")) Error!h.Node {
            if (x.is_await == .yes) return error.ForAwait;
            const input = try b.call(i, .into_iter, try b.push(i, .{ .use_temp = try b.expr(x.iter) }));
            const iter = try b.temp(i, true);
            const id = try b.push(i, .err);
            if (x.label != .none) try b.labels.put(b.a, b.placeOf(i), id);
            const old = b.target;
            b.target = id;
            defer b.target = old;
            const next = try b.call(i, .next, try b.push(i, .{ .borrow = .{ .value = iter.value, .raw = false, .mutability = .mut } }));
            const yes = try b.variant(i, .Some, try b.pat(x.pat, false));
            const no = try b.pushPat(i, .{ .path = try b.lang(.None) });
            const exit = try b.push(i, .{ .break_ = .{ .label = id, .value = .none } });
            const arms = try b.twoArms(yes, try b.expr(x.body), no, exit);
            const body = try b.push(i, .{ .match = .{ .value = next, .arms = arms, .source = .for_ } });
            b.exprs.items[@backingInt(id)] = .{ .loop = .{ .body = body, .source = .for_ } };
            const start = try reserve(h.Arm, b.a, &b.arms, 1);
            b.arms.items[start] = .{ .pat = iter.pat_id, .guard = .none, .body = id };
            return .{ .match = .{ .value = input, .arms = .{ .start = start, .len = 1 }, .source = .for_ } };
        }
        fn rangeExpr(b: *B, x: @FieldType(t.Node, "expr_range")) Error!h.Node {
            const left = x.start != .none;
            const right = x.end != .none;
            if (!right and x.kind == .closed) return error.RangeExpression;
            if (left and right and x.kind == .closed) {
                const args = try reserve(u32, b.a, &b.words, 2);
                const lo = try b.expr(x.start);
                const hi = try b.expr(x.end);
                b.words.items[args] = @backingInt(lo);
                b.words.items[args + 1] = @backingInt(hi);
                return .{ .call = .{ .callee = try b.push(x.start, .{ .path = try b.lang(.range_inclusive_new) }), .args = .{ .start = args, .len = 2 } } };
            }
            const which: Lang = if (left) (if (right) .Range else .RangeFrom) else if (!right) .RangeFull else if (x.kind == .closed) .RangeToInclusive else .RangeTo;
            const len = @as(u32, @intFromBool(left)) + @intFromBool(right);
            const start = try reserve(h.FieldInit, b.a, &b.fields, len);
            if (left) {
                const v = try b.expr(x.start);
                b.fields.items[start] = .{ .name = try b.symbols.intern("start"), .value = v };
            }
            if (right) {
                const v = try b.expr(x.end);
                b.fields.items[start + len - 1] = .{ .name = try b.symbols.intern("end"), .value = v };
            }
            return .{ .struct_ = .{ .path = try b.lang(which), .fields = .{ .start = start, .len = len }, .base = .none } };
        }
        fn closure(b: *B, i: I, x: @FieldType(t.Node, "expr_closure")) Error!h.Node {
            if (x.binder.len != 0) return error.ClosureBinder;
            if (x.flags.is_static or x.flags.is_const or x.flags.is_gen) return error.ClosureFlags;
            const def = try b.child(i);
            const saved = b.target;
            b.target = null;
            defer b.target = saved;
            const params = try b.a.alloc(std.meta.Child(@FieldType(h.Closure, "params")), x.params.len);
            for (b.tree().list(x.params), params) |n, *out| {
                const p = b.tree().as(.param, n);
                out.* = .{ .pat = try b.pat(p.pat, true), .ty = try b.optType(p.ty) };
            }
            if (b.closures.len == 0) b.closures = try b.a.alloc(h.Closure, 8);
            const c = &b.closures[0];
            b.closures = b.closures[1..];
            c.* = .{ .def = def, .params = params, .ret = try b.optType(x.ret), .body = try b.expr(x.body), .by_move = x.flags.is_move, .kind = if (x.flags.is_async) .async_closure else .closure };
            return .{ .closure = c };
        }
        fn expr(b: *B, i: I) Error!E {
            if (b.depth >= 256) return error.BodyDepth;
            b.depth += 1;
            defer b.depth -= 1;
            const tr = b.tree();
            const node: h.Node = switch (tr.get(i)) {
                .lazy_body => return error.LazyBody,
                .block => |x| return b.block(i, x),
                .expr_macro, .stmt_macro => {
                    const saved = b.buffer;
                    defer b.buffer = saved;
                    const n = try b.expand(i);
                    if (tr.tag(i) == .stmt_macro and b.tree().tag(n) == .block) {
                        const stmts = b.tree().list(b.tree().as(.block, n).stmts);
                        if (stmts.len != 1 or b.tree().tag(stmts[0]) != .stmt_expr) return error.StatementExpansion;
                        const stmt = b.tree().as(.stmt_expr, stmts[0]);
                        if (stmt.semi == .yes) return error.StatementExpansion;
                        return b.expr(stmt.value);
                    }
                    return b.expr(n);
                },
                .expr_paren => |x| return b.expr(x.value),
                .expr_attrs => |x| return b.expr(x.value),
                .expr_path => |x| try b.pathExpr(x.path),
                .lit => .{ .lit = try literal(b.a, b.symbols, b.source(), tr.token(i)) },
                .expr_binary => |x| .{ .binary = .{ .lhs = try b.expr(x.lhs), .rhs = try b.expr(x.rhs), .op = x.op } },
                .expr_unary => |x| .{ .unary = .{ .value = try b.expr(x.value), .op = x.op } },
                .expr_assign => |x| .{ .assign = .{ .lhs = try b.expr(x.lhs), .rhs = try b.expr(x.rhs) } },
                .expr_assign_op => |x| .{ .assign_op = .{ .lhs = try b.expr(x.lhs), .rhs = try b.expr(x.rhs), .op = x.op } },
                .expr_borrow => |x| .{ .borrow = .{ .value = try b.expr(x.value), .raw = x.raw != .not, .mutability = if (x.raw == .raw_mut or x.mutability == .mut) .mut else .not } },
                .expr_cast => |x| .{ .cast = .{ .value = try b.expr(x.value), .ty = try b.tyNode(x.ty) } },
                .expr_call => |x| .{ .call = .{ .callee = try b.expr(x.callee), .args = try b.sequence(E, x.args, false) } },
                .expr_method => |x| .{ .method = .{ .receiver = try b.expr(x.receiver), .name = b.text(x.name), .args_generic = if (x.generics == .none) null else return error.GenericArguments, .args = try b.sequence(E, x.args, false) } },
                .expr_field => |x| .{ .field = .{ .value = try b.expr(x.value), .name = if (x.part == .whole) b.text(x.name) else return error.InvalidField } },
                .expr_index => |x| .{ .index = .{ .value = try b.expr(x.value), .index = try b.expr(x.index) } },
                .expr_if => |x| .{ .if_ = .{ .cond = try b.expr(x.cond), .then = try b.expr(x.then), .else_ = try b.opt(x.else_) } },
                .expr_let => |x| .{ .let_ = .{ .pat = try b.pat(x.pat, false), .value = try b.expr(x.value) } },
                .expr_match => |x| blk: {
                    const value = try b.expr(x.value);
                    const enabled = try b.active(x.arms);
                    const start = try reserve(h.Arm, b.a, &b.arms, @intCast(enabled.len));
                    for (enabled, start..) |n, j| {
                        const arm = tr.as(.arm, n);
                        const v: h.Arm = .{ .pat = try b.pat(arm.pat, false), .guard = try b.opt(arm.guard), .body = try b.expr(arm.body) };
                        b.arms.items[j] = v;
                    }
                    break :blk .{ .match = .{ .value = value, .arms = .{ .start = start, .len = @intCast(enabled.len) }, .source = .match } };
                },
                inline .expr_loop, .expr_while => |x, tag| {
                    const id = try b.push(i, .err);
                    if (x.label != .none) try b.labels.put(b.a, b.placeOf(i), id);
                    const old = b.target;
                    b.target = id;
                    defer b.target = old;
                    const body = if (tag == .expr_loop) try b.expr(x.body) else try b.push(i, .{ .if_ = .{ .cond = try b.expr(x.cond), .then = try b.expr(x.body), .else_ = .of(try b.push(i, .{ .break_ = .{ .label = id, .value = .none } })) } });
                    b.exprs.items[@backingInt(id)] = .{ .loop = .{ .body = body, .source = if (tag == .expr_loop) .loop else .while_ } };
                    return id;
                },
                .expr_return => |x| .{ .return_ = try b.opt(x.value) },
                .expr_continue => |x| .{ .continue_ = try b.label(i, x.label) },
                .expr_break => |x| .{ .break_ = .{ .label = try b.label(i, x.label), .value = try b.opt(x.value) } },
                .expr_become => |x| .{ .become_ = try b.expr(x.value) },
                .expr_yield => |x| .{ .yield_ = try b.opt(x.value) },
                .expr_tuple => |x| .{ .tuple = try b.sequence(E, x.elems, false) },
                .expr_array => |x| .{ .array = try b.sequence(E, x.elems, false) },
                .expr_repeat => |x| .{ .repeat = .{ .value = try b.expr(x.value), .len = try b.child(x.len) } },
                .expr_struct => |x| blk: {
                    const enabled = try b.active(x.fields);
                    const start = try reserve(h.FieldInit, b.a, &b.fields, @intCast(enabled.len));
                    for (enabled, start..) |n, j| {
                        const f = tr.as(.expr_struct_field, n);
                        const v = try b.expr(f.value);
                        b.fields.items[j] = .{ .name = b.text(f.name), .value = v };
                    }
                    break :blk .{ .struct_ = .{ .path = try b.path(x.path, try b.lookup(x.path)), .fields = .{ .start = start, .len = @intCast(enabled.len) }, .base = if (x.base != .none) .{ .value = try b.expr(x.base) } else if (x.rest == .yes) .rest else .none } };
                },
                .expr_yeet => return error.YeetExpression,
                .expr_for => |x| try b.forLoop(i, x),
                .expr_try => |x| try b.question(i, x.value),
                .expr_await => return error.Await,
                .expr_builtin => |x| try @import("builtin.zig").lower(b, i, x.name, B.expr, B.pathExpr, B.tyNode),
                .expr_infer => return error.AssignmentPattern,
                .expr_range => |x| try b.rangeExpr(x),
                .expr_closure => |x| try b.closure(i, x),
                else => return error.ExpressionSyntax,
            };
            return b.push(i, node);
        }
    };
}

fn literal(a: A, symbols: *Symbols, src: *const defs.Source, tok: t.Token) Error!h.Lit {
    const lexer = @import("../../../front/lexer.zig");
    const tag = src.tokens.tags[@backingInt(tok)];
    const sym = src.tokens.text[@backingInt(tok)];
    const raw = symbols.get(sym);
    switch (tag) {
        .kw_true, .kw_false => return .{ .bool = tag == .kw_true },
        .byte_lit => return .{ .byte = std.math.cast(u8, lexer.charValue(raw) orelse return error.InvalidLiteral) orelse return error.InvalidLiteral },
        .char_lit => return .{ .char = std.math.cast(u21, lexer.charValue(raw) orelse return error.InvalidLiteral) orelse return error.InvalidLiteral },
        .int_lit, .float_lit => {
            const ty = @import("../../types/ty.zig");
            const base: u8 = if (raw.len >= 2 and raw[0] == '0') switch (raw[1]) {
                'x' => 16,
                'o' => 8,
                'b' => 2,
                else => 10,
            } else 10;
            var suffix: ?ty.Prim = null;
            var end = raw.len;
            inline for (comptime std.meta.fieldNames(ty.Prim)) |s| {
                if ((s[0] == 'i' or s[0] == 'u' or (s[0] == 'f' and base == 10)) and std.mem.endsWith(u8, raw, s)) {
                    suffix = @field(ty.Prim, s);
                    end = raw.len - s.len;
                }
            }
            if (tag == .float_lit or (suffix != null and @tagName(suffix.?)[0] == 'f')) return .{ .float = .{ .text = if (end == raw.len) sym else try symbols.intern(raw[0..end]), .suffix = suffix } };
            var value: u128 = 0;
            var any = false;
            for (raw[if (base == 10) @as(usize, 0) else 2..end]) |ch| {
                if (ch == '_') continue;
                const d = std.fmt.charToDigit(ch, base) catch return error.InvalidLiteral;
                value = std.math.mul(u128, value, base) catch return error.InvalidLiteral;
                value = std.math.add(u128, value, d) catch return error.InvalidLiteral;
                any = true;
            }
            if (!any) return error.InvalidLiteral;
            return .{ .int = .{ .value = value, .suffix = suffix } };
        },
        .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit, .c_str_lit, .raw_c_str_lit => {
            const bytes = try lexer.unescapeStringLit(a, raw, @fromBackingInt(@backingInt(tag)));
            const s = try symbols.intern(bytes);
            return switch (tag) {
                .str_lit, .raw_str_lit => .{ .str = s },
                .byte_str_lit, .raw_byte_str_lit => .{ .byte_str = s },
                else => .{ .c_str = s },
            };
        },
        else => return error.InvalidLiteral,
    }
}

test "rust.body loop and question sugar preserve origins and nested ranges" {
    const Fixture = struct {
        src: defs.Source,
        root: I,
        pub fn sources(self: *const @This()) []const defs.Source {
            return @as(*const [1]defs.Source, @ptrCast(&self.src));
        }
        pub fn row(self: *const @This(), _: ids.Def) defs.Row {
            return .{ .name = .empty, .kind = .fn_, .place = .{ .node = self.root, .buffer = @fromBackingInt(0) }, .parent = .none, .vis = .public };
        }
        pub fn children(_: *const @This(), _: ids.Def) []const ids.Def {
            return &.{};
        }
        pub fn path(_: *const @This(), _: Place) ?defs.Partial {
            return null;
        }
        pub fn expansion(_: *const @This(), _: Place) ?ids.Buffer {
            return null;
        }
    };
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const tokens = try @import("../../syntax/source.zig").lex(a, symbols, "fn f() { for _ in 0..3 { while true { break; } } (1?, 0xff_u8) }", .rust2024);
    const parsed = try @import("../../syntax/parse.zig").parseFull(a, &tokens);
    const tr = &parsed.tree;
    try testing.expectEqual(0, tr.errors.items.len);
    const names = Fixture{ .src = .{ .tokens = tokens, .tree = tr.*, .from = .{ .file = "lower.rs" } }, .root = tr.list(tr.as(.root, .none).items)[0] };
    const body = try lower(a, &names, ids.Def.fromRaw(0), symbols);
    try testing.expectEqual(body.exprs.len, body.expr_origins.len);
    try testing.expectEqual(body.pats.len, body.pat_origins.len);
    const block = body.exprs[@backingInt(body.value)].block;
    try testing.expectEqual(1, block.stmts.len);
    const outer = body.exprs[@backingInt(body.list(block.stmts)[0].expr.value)].match;
    try testing.expectEqual(h.MatchSource.for_, outer.source);
    try testing.expectEqual(h.LoopSource.for_, body.exprs[@backingInt(body.list(outer.arms)[0].body)].loop.source);
    const pair = body.list(body.exprs[@backingInt(block.tail.unwrap().?)].tuple);
    try testing.expectEqual(h.MatchSource.question, body.exprs[@backingInt(pair[0])].match.source);
    try testing.expectEqual(255, body.exprs[@backingInt(pair[1])].lit.int.value);
}
