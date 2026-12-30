const std = @import("std");
const nesting = @import("../../nesting.zig");
const IdMap = @import("../../map.zig").Map;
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
const sugar = @import("sugar.zig");
const builtin = @import("builtin.zig");
const overflow = @import("../overflowing.zig");
const crate = @import("../../names/crate.zig");
const mem = std.mem;

pub const Error = A.Error || error{
    BodyOwner,
    MissingBody,
    LazyBody,
    CoroutineFunction,
    BodyDepth,
    BodyTooLarge,
    DuplicateRecordField,
    UnresolvedPath,
    /// The names step already refused it.
    RefusedName,
    MissingBinding,
    MissingDefinition,
    InvalidLegacyConsts,
    QualifiedPath,
    GenericArguments,
    UnexpandedMacro,
    ExpansionRoot,
    InvalidLiteral,
    UnknownParameter,
    PatternSyntax,
    @"remove `ref` or `ref mut` because the pattern already borrows this binding",
    ExpressionSyntax,
    BuiltinExpression,
    BuiltinOperands,
    AssemblyConstant,
    AssemblySymbol,
    YeetExpression,
    ForAwait,
    LoopTarget,
    ClosureBinder,
    ClosureFlags,
    InvalidField,
    AssignmentPattern,
    RangeExpression,
    CoroutineBlock,
};

pub fn lower(a: A, names: anytype, owner: ids.Def, symbols: *Symbols) Error!h.Body {
    return lowerWithChoices(a, names, owner, symbols, null);
}

pub const Choices = struct {
    const Site = struct { literal: Place, operands: Place };
    pending: IdMap(E, Site) = .empty,
    borrowed: IdMap(Place, Place) = .empty,
    widen: IdMap(Place, void) = .empty,
    constructors: IdMap(Place, void) = .empty,
    update_fields: IdMap(Place, ids.Symbol) = .empty,
    rest_fields: IdMap(Place, ids.Symbol) = .empty,
    methods: IdMap(Place, ids.Def) = .empty,
};

pub fn lowerWithChoices(a: A, names: anytype, owner: ids.Def, symbols: *Symbols, choices: ?*Choices) Error!h.Body {
    const row = names.row(owner);
    const place = row.place;
    var b: Builder(@TypeOf(names)) = .{
        .a = a,
        .names = names,
        .symbols = symbols,
        .buffer = place.buffer,
        .root = owner,
        .scope = .{ .owner = owner },
    };
    b.choices = choices;
    b.function_name = row.name;
    const tr = b.tree();
    b.edition = b.source().tokens.editionAt(@backingInt(tr.token(place.node)));
    var params: []P = &.{};
    var contracts: List(h.Body.Contract) = .empty;
    var bounds: List(h.Body.InputBound) = .empty;
    var output_limit: h.Opt(E) = .none;
    var deferred: h.Range(h.Stmt) = .{};
    const n = if (row.kind == .anon_const or row.kind == .global_asm) place.node else switch (tr.get(place.node)) {
        .item_fn => |x| blk: {
            const nodes = try b.active(x.params);
            params = try a.alloc(P, nodes.len);
            const hidden = tr.hidden(x, nodes);
            var looks: ?[]h.Look = null;
            for (nodes, params, 0..) |param, *dest, j| {
                dest.* = switch (tr.get(param)) {
                    .param => |p| binding: {
                        const look = if (x.flags.is_extern or j >= nodes.len - hidden) h.Look.moves else b.paramLook(p);
                        const written = p.pat.unwrap() orelse {
                            if (p.ty == .none and x.flags.variadic) break :binding try b.pushPat(param, .wild);
                            return error.UnknownParameter;
                        };
                        const outside = b.heed(param);
                        defer b.wraps = outside;
                        const pat = try b.pat(written, .{ .param = true, .look = look });
                        if (look != .moves and !b.simple(pat)) {
                            if (looks == null) {
                                looks = try a.alloc(h.Look, nodes.len);
                                @memset(looks.?, .moves);
                            }
                            looks.?[j] = look;
                        }
                        break :binding pat;
                    },
                    .param_self => |p| try b.bindSelf(
                        param,
                        p.by_ref == .no and p.mutability == .mut,
                        p.by_ref == .yes and !x.flags.is_extern and b.modes(param),
                    ),
                    else => return error.UnknownParameter,
                };
            }
            for (nodes, params) |node, pat| {
                if (tr.tag(node) != .param) continue;
                const limit = tr.measure(tr.as(.param, node).ty) orelse continue;
                if (!b.simple(pat)) return error.PatternSyntax;
                try bounds.append(a, .{ .pat = pat, .limit = try b.expr(limit) });
            }
            b.success = tr.fails(x.ret) != null;
            if (tr.measure(x.ret)) |limit| output_limit = .of(try b.expr(limit));
            if (looks != null or x.flags.suspends()) {
                deferred = try sugar.deferredParameters(&b, params, looks, x.flags.suspends());
            }
            if (b.edition == .blaze2027) try b.lengths(nodes, params, &contracts, &deferred);
            if (hidden != 0) {
                const values = try a.alloc(h.Local, hidden);
                for (params[params.len - hidden ..], values) |p, *l| l.* = b.pats.items[@backingInt(p)].bind.local;
                b.given = .{ .parent = null, .values = values, .depth = 0 };
            }
            break :blk x.body;
        },
        .item_static => |x| x.value,
        .item_const => |x| x.value,
        else => return error.BodyOwner,
    };
    const body = n.unwrap() orelse return error.MissingBody;
    var law: ?h.Origin = null;
    if (comptime @TypeOf(names.*) == crate.Crate) {
        const clauses = &names.builtins.attributes.contracts;
        if (clauses.count() != 0) {
            for (names.attrs(owner)) |attr| {
                const clause = clauses.get(attr) orelse continue;
                const saved = b.buffer;
                defer b.buffer = saved;
                b.buffer = attr.buffer;
                const origin = b.origin(attr.node);
                if (clause.law) {
                    law = origin;
                    continue;
                }
                const clause_node = b.tree().tag(attr.node) == .condition;
                b.clause = @intCast(contracts.items.len);
                // An argument that a macro made moves to its own source.
                const text = try conditionText(&b, attr.node, clause.ensures);
                const condition = try b.expr(if (clause_node)
                    b.tree().as(.condition, attr.node).value
                else
                    try b.expand(attr.node));
                try contracts.append(a, .{
                    .condition = condition,
                    .origin = origin,
                    .ensures = clause.ensures,
                    .native = clause.native,
                    .success = clause_node and clause.ensures and b.success,
                    .text = text,
                });
            }
        }
    }
    b.scope.fails = b.success;
    const whole = try sugar.parameterBody(&b, body, deferred);
    const value = if (b.success) try sugar.succeed(&b, body, whole) else whole;
    if (law) |origin| {
        try contracts.append(a, .{
            .condition = value,
            .origin = origin,
            .ensures = true,
            .native = false,
            .law = true,
        });
    }
    mem.sortUnstable(h.Body.Foreign, b.foreign.items, {}, h.Body.Foreign.before);
    // Blocks and loops reserve their id before their children. Each operand has one parent.
    mem.sortUnstable(h.Pass, b.passes.items, {}, passBefore);
    return .{
        .input_bounds = bounds.items,
        .output_limit = output_limit,
        .contracts = contracts.items,
        .befores = b.befores.items,
        .passes = b.passes.items,
        .owner = owner,
        .params = params,
        .value = value,
        .exprs = b.exprs.items,
        .expr_origins = b.origins.items,
        .pats = b.pats.items,
        .pat_origins = b.pat_origins.items,
        .ty_nodes = b.types.items,
        .locals = b.locals.items,
        .arms = b.arms.items,
        .stmts = b.stmts.items,
        .field_inits = b.fields.items,
        .field_pats = b.pattern_fields.items,
        .extra = b.words.items,
        .fields = b.field_names.items,
        .unrolled = b.unrolled,
        .edition = b.edition,
        .foreign = b.foreign.items,
        .capabilities = b.capabilities.items,
    };
}

fn spelled(a: A, v: anytype, start: u32, end: u32) Error![]const u8 {
    return @import("../../names/builtin.zig").stringify(a, v, start, end) catch |err|
        if (err == error.OutOfMemory) error.OutOfMemory else error.ExpressionSyntax;
}

/// `requires x > 0`, also of the attribute, and `x is 0..100` of the type of a parameter.
fn conditionText(b: anytype, n: I, ensures: bool) Error!ids.Symbol {
    const tr = b.tree();
    const v = b.names.view(b.buffer);
    if (tr.tag(n) == .condition) {
        const x = tr.as(.condition, n);
        const start = @backingInt(tr.token(n));
        const words = try spelled(b.a, v, start, @backingInt(x.end));
        const e = if (x.kind == .ensures) tr.as(.expr_closure, x.value).body else x.value;
        if (tr.tag(e) != .expr_within) return b.symbols.intern(words);
        const binding = tr.as(.expr_within, e).binding;
        const name = if (binding == .none) "result" else v.word(@backingInt(tr.token(binding)));
        return b.symbols.intern(try std.fmt.allocPrint(b.a, "{s} is {s}", .{ name, words }));
    }
    const args = tr.as(.attr, n).args;
    const words = try spelled(b.a, v, @backingInt(args.start) + 1, @backingInt(args.end) - 1);
    return b.symbols.intern(try std.fmt.allocPrint(b.a, "{s} {s}", .{ if (ensures) "ensures" else "requires", words }));
}

fn passBefore(_: void, x: h.Pass, y: h.Pass) bool {
    return h.Pass.order(x.expr, y) == .lt;
}

pub fn reserve(comptime T: type, a: A, items: *List(T), count: u32) Error!u32 {
    const start = items.items.len;
    if (start > std.math.maxInt(u32) - count) return error.BodyTooLarge;
    try items.resize(a, start + count);
    return @intCast(start);
}

fn Builder(comptime Names: type) type {
    return struct {
        /// `fails`: the return type is written `T ! E`, so an exit gives `T`.
        const Scope = struct {
            owner: ids.Def,
            row: ?h.Local = null,
            target: ?E = null,
            residual: ?E = null,
            indexed: bool = false,
            fails: bool = false,
        };
        /// Values that calls take their `using` parameters from.
        const Given = struct { parent: ?*const Given, values: []const h.Local, depth: u32 };
        const B = @This();
        a: A,
        names: Names,
        symbols: *Symbols,
        scope: Scope,
        function_name: ids.Symbol = .empty,
        /// The owner of the body, whatever closure `scope` is in.
        root: ids.Def,
        /// Whether the owner returns `T ! E`, where `ensures` speaks of `T`.
        success: bool = false,
        befores: List(h.Body.Before) = .empty,
        /// What `result` is in the condition being lowered.
        answer: ?h.Local = null,
        /// The condition being lowered, by its index in the body.
        clause: u32 = 0,
        trace_residual: ?ids.Def = null,
        buffer: ids.Buffer,
        depth: u16 = 0,
        /// What the attributes around the next number say of one that does not fit.
        wraps: ?overflow.Level = null,
        exprs: List(h.Node) = .empty,
        origins: List(h.Origin) = .empty,
        edition: ids.Edition = undefined,
        passes: List(h.Pass) = .empty,
        foreign: List(h.Body.Foreign) = .empty,
        pats: List(h.PatNode) = .empty,
        pat_origins: List(h.Origin) = .empty,
        types: List(h.Origin) = .empty,
        locals: List(h.LocalInfo) = .empty,
        arms: List(h.Arm) = .empty,
        stmts: List(h.Stmt) = .empty,
        pending_stmts: List(h.Stmt) = .empty,
        fields: List(h.FieldInit) = .empty,
        pattern_fields: List(h.FieldPat) = .empty,
        words: List(u32) = .empty,
        field_names: List(ids.Symbol) = .empty,
        bindings: IdMap(Place, h.Local) = .empty,
        labels: IdMap(Place, E) = .empty,
        children: IdMap(Place, ids.Def) = .empty,
        unrolled: u32 = 0,
        builtins: builtin.State = .{},
        choices: ?*Choices = null,
        operands: ?Place = null,
        given: ?Given = null,
        capabilities: List(h.Capability) = .empty,
        closures: []h.Closure = &.{},
        paths: []h.Path = &.{},
        generics: []h.Path.Args = &.{},
        arguments: []h.Path.Arg = &.{},

        fn source(b: *B) *const defs.Source {
            return &b.names.sources()[@backingInt(b.buffer)];
        }

        pub fn tree(b: *B) *const t.Tree {
            return &b.source().tree;
        }

        /// Reads the attributes of `n`, a part of the body. The caller puts the answer back into `wraps` after it.
        pub fn heed(b: *B, n: I) ?overflow.Level {
            const outside = b.wraps;
            const attrs = b.tree().leveling(n);
            if (attrs.len == 0) return outside;
            const src = b.source();
            b.wraps = overflow.Level.scoped(
                b.wraps,
                overflow.said(b.symbols, &src.tokens, &src.tree, src.tree.list(attrs)),
            );
            return outside;
        }

        pub fn placeOf(b: *B, i: I) Place {
            return .{ .buffer = b.buffer, .node = i };
        }

        fn origin(b: *B, i: I) h.Origin {
            return .{ .place = b.placeOf(i), .token = b.tree().token(i) };
        }

        /// The same for a row whose meaning can depend on the edition.
        fn written(b: *B, i: I) Error!h.Origin {
            const o = b.origin(i);
            const edition = b.source().tokens.editionAt(@backingInt(o.token));
            if (edition != b.edition) try b.foreign.append(b.a, .{ .place = o.place, .edition = edition });
            return o;
        }

        pub fn text(b: *B, tok: t.Token) ids.Symbol {
            return b.source().tokens.text.at(@backingInt(tok));
        }

        /// `t.0.1` has one token for both indexes.
        fn fieldName(b: *B, tok: t.Token, part: @FieldType(@FieldType(t.Node, "expr_field"), "part")) !ids.Symbol {
            const name = b.text(tok);
            if (part == .whole) return name;
            const both = b.symbols.get(name);
            const dot = mem.indexOfScalar(u8, both, '.') orelse return error.InvalidField;
            return b.symbols.intern(if (part == .first) both[0..dot] else both[dot + 1 ..]);
        }

        pub fn enter(b: *B, def: ids.Def) Scope {
            const saved = b.scope;
            b.scope = .{ .owner = def };
            return saved;
        }

        pub fn child(b: *B, i: I) Error!ids.Def {
            if (!b.scope.indexed) {
                // The items of a `const {}` block have a module at the place of the constant.
                for (b.names.children(b.scope.owner)) |d| {
                    if (b.names.column(d, .kind) != .module) try b.children.put(b.a, b.names.column(d, .place), d);
                }
                b.scope.indexed = true;
            }
            const place = b.placeOf(i);
            if (b.children.get(place)) |d| return d;
            // A block with declarations has its own module in names.
            if (comptime @TypeOf(b.names.*) == crate.Crate) {
                if (b.names.owners.get(place)) |d| {
                    if (b.names.column(d, .kind) != .module or b.tree().tag(i) == .item_mod) return d;
                }
            }
            return error.MissingDefinition;
        }

        pub fn push(b: *B, i: I, node: h.Node) Error!E {
            const id = try reserve(h.Node, b.a, &b.exprs, 1);
            b.exprs.items[id] = node;
            try b.origins.append(b.a, try b.written(i));
            return @fromBackingInt(id);
        }

        pub fn pushPat(b: *B, i: I, node: h.PatNode) Error!P {
            const id = try reserve(h.PatNode, b.a, &b.pats, 1);
            b.pats.items[id] = node;
            try b.pat_origins.append(b.a, try b.written(i));
            return @fromBackingInt(id);
        }

        pub fn tyNode(b: *B, i: I) Error!h.TyNode {
            const id = try reserve(h.Origin, b.a, &b.types, 1);
            b.types.items[id] = b.origin(i);
            return @fromBackingInt(id);
        }

        pub fn optType(b: *B, i: I) Error!h.Opt(h.TyNode) {
            return if (i == .none) .none else .of(try b.tyNode(i));
        }

        fn opt(b: *B, i: I) Error!h.Opt(E) {
            return if (i == .none) .none else .of(try b.expr(i));
        }

        pub fn pathStore(b: *B, data: h.Path) Error!*const h.Path {
            if (b.paths.len == 0) b.paths = try b.a.alloc(h.Path, 16);
            const p = &b.paths[0];
            b.paths = b.paths[1..];
            p.* = data;
            return p;
        }

        pub fn lookup(b: *B, i: I) Error!defs.Partial {
            const p = b.names.path(b.placeOf(i)) orelse return error.UnresolvedPath;
            if (p.res == .err) return error.RefusedName;
            return p;
        }

        pub fn omitted(b: *B, i: I) bool {
            const tr = b.tree();
            return tr.tag(i) == .path and tr.as(.path, i).global == .expected;
        }

        pub fn named(b: *B, i: I) Error!*const h.Path {
            if (!b.omitted(i)) return b.path(i, try b.lookup(i));
            const tr = b.tree();
            const segs = tr.list(tr.as(.path, i).segments);
            const rest = try b.a.alloc(ids.Symbol, segs.len);
            for (segs, rest) |seg, *dest| dest.* = b.text(tr.token(seg));
            return b.pathStore(.{ .base = .expected, .args = &.{}, .rest = rest });
        }

        pub fn localUse(b: *B, i: I, local: h.Local) Error!h.Node {
            const node: h.Node = .{ .local = local };
            if (!b.locals.items[@backingInt(local)].through) return node;
            return .{ .unary = .{ .op = .deref, .value = try b.push(i, node) } };
        }

        fn pathExpr(b: *B, i: I) Error!h.Node {
            if (b.omitted(i)) return .{ .path = try b.named(i) };
            const p = try b.lookup(i);
            if (p.res == .local and p.unresolved == 0) {
                const tr = b.tree();
                for (tr.list(tr.as(.path, i).segments)) |segment| {
                    if (tr.as(.segment, segment).args != .none) return error.GenericArguments;
                }
                const local = b.bindings.get(p.res.local) orelse return error.MissingBinding;
                return b.localUse(i, local);
            }
            return .{ .path = try b.path(i, p) };
        }

        /// The owner of the `Self` that `<Self>::X` has in its brackets, so that it is `Self::X`.
        fn bareSelf(b: *B, ty_: I) Error!?ids.Def {
            const tr = b.tree();
            var n = ty_;
            while (tr.tag(n) == .ty_paren) n = tr.as(.ty_paren, n).ty;
            if (tr.tag(n) != .ty_path) return null;
            const p = try b.lookup(tr.as(.ty_path, n).path);
            return if (p.unresolved == 0 and p.res == .self_type) p.res.self_type else null;
        }

        pub fn path(b: *B, i: I, res: defs.Partial) Error!*const h.Path {
            const tr = b.tree();
            const x = tr.as(.path, i);
            const segs = tr.list(x.segments);
            var base: @FieldType(h.Path, "base") = .{ .res = res.res };
            var unresolved: usize = res.unresolved;
            if (x.qself != .none) {
                if (x.trait_len >= segs.len) return error.QualifiedPath;
                unresolved = segs.len - x.trait_len;
                if (x.trait_len == 0) {
                    base = if (try b.bareSelf(x.qself)) |owner|
                        .{ .res = .{ .self_type = owner } }
                    else
                        .{ .ty = try b.tyNode(x.qself) };
                } else {
                    const subject = try b.tyNode(x.qself);
                    if (res.res != .def) return error.QualifiedPath;
                    const d = res.res.def;
                    const row = b.names.row(d);
                    const parent = switch (row.kind) {
                        .trait => d,
                        .assoc_fn, .assoc_const, .assoc_type => row.parent,
                        else => return error.QualifiedPath,
                    };
                    if (b.names.column(parent, .kind) != .trait) return error.QualifiedPath;
                    base = .{ .qualified = .{ .self = subject, .trait = parent } };
                }
            }
            if (res.unresolved > segs.len) return error.UnresolvedPath;
            var args: []const h.Path.Args = &.{};
            for (segs, 0..) |seg, j| {
                const suffix = tr.as(.segment, seg).args;
                if (suffix == .none) continue;
                if (base == .qualified and j + 1 == x.trait_len) {
                    const given = try b.genericArgs(suffix, @intCast(j));
                    given[0].infers = false;
                    base.qualified.args = &given[0];
                    continue;
                }
                if (j + 2 < segs.len) return error.GenericArguments;
                const owner = j + 1 != segs.len;
                if (owner and b.generics.len < 2) b.generics = try b.a.alloc(h.Path.Args, 8);
                const next = try b.genericArgs(suffix, @intCast(j));
                next[0].on_owner = owner;
                if (args.len == 0) args = next else {
                    // Both adjacent argument groups live in the same slab.
                    args = args.ptr[0..2];
                }
            }
            const rest = try b.a.alloc(ids.Symbol, unresolved);
            for (segs[segs.len - rest.len ..], rest) |seg, *dest| dest.* = b.text(tr.token(seg));
            return b.pathStore(.{ .base = base, .args = args, .rest = rest });
        }

        pub fn genericArgs(b: *B, suffix: I, segment: u32) Error![]h.Path.Args {
            const tr = b.tree();
            if (tr.tag(suffix) != .angle_args) return error.GenericArguments;
            const nodes = tr.list(tr.as(.angle_args, suffix).args);
            if (b.generics.len == 0) b.generics = try b.a.alloc(h.Path.Args, 8);
            if (b.arguments.len < nodes.len) b.arguments = try b.a.alloc(h.Path.Arg, @max(nodes.len, 16));
            const result = b.generics[0..1];
            b.generics = b.generics[1..];
            const explicit = b.arguments[0..nodes.len];
            b.arguments = b.arguments[nodes.len..];
            var inferred_lifetimes = true;
            for (nodes, explicit) |n, *arg| {
                arg.* = switch (tr.get(n)) {
                    .ty_infer => .infer,
                    .lifetime => blk: {
                        inferred_lifetimes = false;
                        break :blk .{ .lifetime = b.placeOf(n) };
                    },
                    .arg_const => |x| .{ .const_ = try b.child(x.value) },
                    .ty_path => |x| blk: {
                        const resolved = try b.lookup(x.path);
                        if (resolved.res == .def and resolved.unresolved == 0) {
                            const d = resolved.res.def;
                            const kind = b.names.column(d, .kind);
                            if (kind == .param_const or kind == .const_ or kind == .assoc_const) {
                                break :blk .{ .const_ = d };
                            }
                        }
                        break :blk .{ .ty = try b.tyNode(n) };
                    },
                    .ty_ref,
                    .ty_ptr,
                    .ty_slice,
                    .ty_array,
                    .ty_tuple,
                    .ty_union,
                    .ty_fails,
                    .ty_maybe,
                    .ty_paren,
                    .ty_never,
                    .ty_impl,
                    .ty_dyn,
                    .ty_fn,
                    .ty_macro,
                    .ty_record,
                    .ty_const,
                    .ty_typeof,
                    .ty_unsafe_binder,
                    .ty_pattern,
                    => .{ .ty = try b.tyNode(n) },
                    else => return error.GenericArguments,
                };
            }
            result[0] = .{ .segment = segment, .explicit = explicit, .inferred_lifetimes = inferred_lifetimes };
            return result;
        }

        pub fn addLocal(b: *B, i: I, name: ids.Symbol, kind: @FieldType(h.LocalInfo, "kind")) Error!h.Local {
            const id = try reserve(h.LocalInfo, b.a, &b.locals, 1);
            b.locals.items[id] = .{ .name = name, .origin = b.origin(i), .kind = kind };
            return @fromBackingInt(id);
        }

        fn modes(b: *B, i: I) bool {
            return @import("../../edition.zig").enabled(
                .modes,
                b.source().tokens.editionAt(@backingInt(b.tree().token(i))),
            );
        }

        const Paths = struct {
            b: *B,

            pub fn path(at: @This(), node: I) ?defs.Partial {
                return at.b.names.path(at.b.placeOf(node));
            }
        };

        fn paramLook(b: *B, p: @FieldType(t.Node, "param")) h.Look {
            if (!@import("../../names/modes.zig").through(p.mode, b.tree(), p.ty, Paths{ .b = b })) return .moves;
            return if (p.mode == .change) .changes else .looks;
        }

        pub fn simple(b: *B, p: P) bool {
            const node = b.pats.items[@backingInt(p)];
            return node == .bind and !node.bind.mode.by_ref and node.bind.sub == .none;
        }

        fn length(b: *B, i: I, local: h.Local) Error!E {
            const receiver = try b.push(i, try b.localUse(i, local));
            return b.push(i, .{ .method = .{
                .receiver = receiver,
                .name = try b.symbols.intern("len"),
                .args_generic = null,
                .args = .{},
            } });
        }

        fn lengths(
            b: *B,
            nodes: []const I,
            params: []const P,
            contracts: *List(h.Body.Contract),
            deferred: *h.Range(h.Stmt),
        ) Error!void {
            const tr = b.tree();
            var sources: IdMap(Place, h.Local) = .empty;
            defer sources.deinit(b.a);
            for (nodes, params) |node, param_pat| {
                if (tr.tag(node) != .param) continue;
                const path_id = tr.lengthPath(tr.as(.param, node).ty) orelse continue;
                const r = b.names.path(b.placeOf(path_id)) orelse continue;
                if (r.res != .local) continue;
                if (!b.simple(param_pat)) return error.PatternSyntax;
                const local = b.pats.items[@backingInt(param_pat)].bind.local;
                const first = r.res.local;
                if (sources.get(first)) |source_local| {
                    const lhs = try b.length(path_id, source_local);
                    const rhs = try b.length(path_id, local);
                    const eq = try b.push(path_id, .{ .binary = .{ .op = .eq, .lhs = lhs, .rhs = rhs } });
                    try contracts.append(b.a, .{
                        .condition = eq,
                        .origin = b.origin(path_id),
                        .ensures = false,
                        .native = true,
                    });
                    continue;
                }
                try sources.put(b.a, first, local);
                const count = try b.addLocal(path_id, b.text(tr.token(path_id)), .temp);
                try b.bindings.put(b.a, first, count);
                const p = try b.pushPat(path_id, .{ .bind = .{ .local = count, .mode = .{}, .sub = .none } });
                const init = try b.length(path_id, local);
                const at = try reserve(h.Stmt, b.a, &b.stmts, 1);
                if (deferred.len == 0) deferred.start = at;
                std.debug.assert(at == deferred.start + deferred.len);
                b.stmts.items[at] = .{ .let = .{ .pat = p, .init = .of(init), .ty = .none, .else_ = .none } };
                deferred.len += 1;
            }
        }

        fn bindSelf(b: *B, i: I, mutable: bool, through: bool) Error!P {
            const l = try b.addLocal(i, @import("../../symbols.zig").known("self"), .self);
            b.locals.items[@backingInt(l)].through = through;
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

        pub fn active(b: *B, list: t.List) Error![]const I {
            return defs.active(b.a, b.names, b.buffer, b.tree().list(list));
        }

        const Operand = struct { value: E, mode: t.Mode };

        fn operand(b: *B, i: I, implicit: t.Mode) Error!Operand {
            const tr = b.tree();
            var n = i;
            while (tr.tag(n) == .expr_attrs) n = tr.as(.expr_attrs, n).value;
            if (tr.tag(n) == .expr_mode) {
                const x = tr.as(.expr_mode, n);
                return .{ .value = try b.expr(x.value), .mode = x.mode };
            }
            return .{ .value = try b.expr(i), .mode = implicit };
        }

        fn namedPlace(b: *B, value: E) bool {
            const node = b.exprs.items[@backingInt(value)];
            if (node == .local or node == .field or node == .index) return true;
            if (node == .unary) return node.unary.op == .deref;
            if (node != .path) return false;
            const p = node.path;
            return p.rest.len == 0 and
                p.base == .res and
                p.base.res == .def and
                b.names.column(p.base.res.def, .kind) == .static;
        }

        fn lookOf(b: *B, input: Operand) h.Look {
            return switch (input.mode) {
                .rust, .keep => .moves,
                .change => .changes,
                .look => if (b.namedPlace(input.value)) .looks else .moves,
            };
        }

        fn implicitMode(b: *B, i: I) t.Mode {
            return if (b.modes(i)) .look else .rust;
        }

        fn callMode(b: *B, i: I, callee: E) t.Mode {
            if (!b.modes(i)) return .rust;
            const node = b.exprs.items[@backingInt(callee)];
            if (node != .path) return .look;
            const p = node.path;
            // An omitted type can name an inherent function. Only resolved constructors are exempt.
            if (p.rest.len != 0 or p.base != .res) return .look;
            if (p.base.res == .self_constructor) return .rust;
            if (p.base.res == .def) {
                const kind = b.names.column(p.base.res.def, .kind);
                if (kind == .constructor or kind == .variant) return .rust;
            }
            return .look;
        }

        fn passed(b: *B, i: I, implicit: t.Mode, iteration: bool) Error!E {
            const x = try b.operand(i, implicit);
            const kind: @FieldType(h.Pass, "kind") = switch (x.mode) {
                .rust, .keep => return x.value,
                .change => .changed,
                .look => if (!iteration) .argument else if (b.namedPlace(x.value)) .iterated else return x.value,
            };
            try b.passes.append(b.a, .{ .expr = x.value, .kind = kind });
            return x.value;
        }

        pub fn iterable(b: *B, i: I, iter: I) Error!E {
            return b.passed(iter, b.implicitMode(i), true);
        }

        const Pattern = struct { param: bool = false, look: h.Look = .moves };

        fn sequence(b: *B, comptime T: type, list: t.List, context: if (T == P) Pattern else ?t.Mode) Error!h.Range(T) {
            const nodes = try b.active(list);
            const start = try reserve(u32, b.a, &b.words, @intCast(nodes.len));
            for (nodes, start..) |n, j| {
                const v = if (T == P)
                    try b.pat(n, context)
                else if (context) |mode|
                    try b.passed(n, mode, false)
                else
                    try b.expr(n);
                b.words.items[j] = @backingInt(v);
            }
            return .{ .start = start, .len = @intCast(nodes.len) };
        }

        const Member = struct {
            name: []const u8,
            child: u32,
            written: usize,

            fn before(_: void, left: @This(), right: @This()) bool {
                return mem.lessThan(u8, left.name, right.name);
            }
        };

        // Children are indexed in layout order. A second row gives their
        // positions in source order so evaluating a literal preserves effects.
        fn namedTuple(
            b: *B,
            comptime T: type,
            nodes: []const I,
            context: if (T == P) Pattern else void,
            rest: I,
        ) Error!h.Range(T) {
            var labels: []const u8 = "";
            if (T == P and rest != .none) {
                const choices = b.choices orelse return error.PatternSyntax;
                const slot = try choices.rest_fields.getOrPut(b.a, b.placeOf(rest));
                if (!slot.found_existing) slot.value_ptr.* = .empty;
                if (slot.value_ptr.* != .empty) labels = b.symbols.get(slot.value_ptr.*);
            }
            const entries = try b.a.alloc(Member, nodes.len + mem.count(u8, labels, ","));
            defer b.a.free(entries);
            for (nodes, entries[0..nodes.len], 0..) |n, *entry, i| {
                const f = if (T == P) b.tree().as(.pat_field, n) else b.tree().as(.expr_struct_field, n);
                // The field of a pattern sets no level here either: see `.pat_struct`.
                const outside = if (T == P) b.wraps else b.heed(n);
                defer b.wraps = outside;
                const member_id = if (T == P) try b.pat(f.pat, context) else try b.expr(f.value);
                entry.* = .{ .name = b.symbols.get(b.text(f.name)), .child = @backingInt(member_id), .written = i };
            }
            var len = nodes.len;
            if (T == P and labels.len != 0) {
                var names = mem.tokenizeScalar(u8, labels, ',');
                while (names.next()) |name| {
                    for (entries[0..nodes.len]) |entry| {
                        if (mem.eql(u8, entry.name, name)) break;
                    } else {
                        entries[len] = .{
                            .name = name,
                            .child = @backingInt(try b.pushPat(rest, .wild)),
                            .written = len,
                        };
                        len += 1;
                    }
                }
            }
            return b.layoutTuple(T, entries[0..len]);
        }

        // Bind the written values before the base. Each inherited field
        // projects from the same temporary, even if the base is a call.
        fn recordUpdate(b: *B, i: I, x: @FieldType(t.Node, "expr_struct")) Error!h.Node {
            const choices = b.choices orelse return error.ExpressionSyntax;
            const names = choices.update_fields.get(b.placeOf(i)) orelse
                return .{ .block = .{
                    .record_update = true,
                    .stmts = .{},
                    .tail = .none,
                    .labelled = false,
                    .is_unsafe = false,
                } };
            const labels = b.symbols.get(names);
            const given = try b.active(x.fields);
            const entries = try b.a.alloc(Member, given.len + mem.count(u8, labels, ","));
            defer b.a.free(entries);
            const count: u32 = @intCast(given.len + 1);
            const start = try reserve(h.Stmt, b.a, &b.stmts, count);
            var base: h.Local = undefined;
            for (0..count) |j| {
                const last = j == given.len;
                const at = if (last) x.base else b.tree().as(.expr_struct_field, given[j]).value;
                const init = try b.expr(at);
                const local = try b.addLocal(at, .empty, .temp);
                const pattern = try b.pushPat(at, .{ .bind = .{ .local = local, .mode = .{}, .sub = .none } });
                b.stmts.items[start + j] = .{ .let = .{
                    .pat = pattern,
                    .ty = .none,
                    .init = .of(init),
                    .else_ = .none,
                } };
                if (last) {
                    base = local;
                } else {
                    const label_id = b.text(b.tree().as(.expr_struct_field, given[j]).name);
                    entries[j] = .{
                        .name = b.symbols.get(label_id),
                        .child = @backingInt(try b.push(at, .{ .local = local })),
                        .written = j,
                    };
                }
            }
            var len = given.len;
            var fields = mem.tokenizeScalar(u8, labels, ',');
            while (fields.next()) |name| {
                for (entries[0..given.len]) |entry| {
                    if (mem.eql(u8, name, entry.name)) break;
                } else {
                    const value = try b.push(x.base, .{ .local = base });
                    const field = try b.push(i, .{ .field = .{ .value = value, .name = try b.symbols.intern(name) } });
                    entries[len] = .{ .name = name, .child = @backingInt(field), .written = len };
                    len += 1;
                }
            }
            const tail = try b.push(i, .{ .tuple = try b.layoutTuple(E, entries[0..len]) });
            return .{ .block = .{
                .record_update = true,
                .stmts = .{ .start = start, .len = count },
                .tail = .of(tail),
                .labelled = false,
                .is_unsafe = false,
            } };
        }

        fn layoutTuple(b: *B, comptime T: type, entries: []Member) Error!h.Range(T) {
            mem.sort(Member, entries, {}, Member.before);
            const len: u32 = @intCast(entries.len);
            const start = try reserve(u32, b.a, &b.words, len);
            const order = if (T == E) try reserve(u32, b.a, &b.words, len) else 0;
            var labels: List(u8) = .empty;
            defer labels.deinit(b.a);
            try labels.append(b.a, ',');
            for (entries, 0..) |entry, i| {
                if (i != 0) {
                    if (mem.eql(u8, entries[i - 1].name, entry.name)) return error.DuplicateRecordField;
                    try labels.append(b.a, ',');
                }
                try labels.appendSlice(b.a, entry.name);
                b.words.items[start + i] = entry.child;
                if (T == E) b.words.items[order + entry.written] = @intCast(i);
            }
            return .{ .start = start, .len = len, .labels = try b.symbols.intern(labels.items) };
        }

        pub fn endpoint(b: *B, i: I) Error!h.Opt(E) {
            if (i == .none) return .none;
            return .of(switch (b.tree().get(i)) {
                .pat_lit => |x| try b.expr(x.value),
                .pat_path => |x| try b.push(i, try b.pathExpr(x.path)),
                else => return error.PatternSyntax,
            });
        }

        pub fn unit(b: *B, i: I, p: *const h.Path) Error!h.PatNode {
            const constructor = p.rest.len == 0 and
                p.base == .res and
                (p.base.res != .def or switch (b.names.column(p.base.res.def, .kind)) {
                    .const_, .assoc_const, .param_const => false,
                    else => true,
                });
            const lone = constructor or p.base == .expected or p.base == .lang;
            return .{ .path = .{ .path = p, .value = if (lone) .none else .of(try b.push(i, .{ .path = p })) } };
        }

        pub fn pat(b: *B, i: I, context: Pattern) Error!P {
            if (b.depth >= nesting.limit) return error.BodyDepth;
            b.depth += 1;
            defer b.depth -= 1;
            const tr = b.tree();
            const node: h.PatNode = switch (tr.get(i)) {
                .pat_macro => {
                    const saved = b.buffer;
                    defer b.buffer = saved;
                    return b.pat(try b.expand(i), context);
                },
                .pat_paren => |x| return b.pat(x.pat, context),
                .pat_wild => .wild,
                .pat_rest => .rest,
                .pat_never => .never,
                .pat_bind => |x| blk: {
                    const r = try b.lookup(i);
                    if (r.res != .local) {
                        break :blk try b.unit(
                            i,
                            try b.pathStore(.{ .base = .{ .res = r.res }, .args = &.{}, .rest = &.{} }),
                        );
                    }
                    if (context.look != .moves and x.flags.by_ref) {
                        return error.@"remove `ref` or `ref mut` because the pattern already borrows this binding";
                    }
                    const entry = try b.bindings.getOrPut(b.a, r.res.local);
                    if (!entry.found_existing) {
                        entry.value_ptr.* = try b.addLocal(i, b.text(x.name), if (context.param) .param else .binding);
                    }
                    const local = entry.value_ptr.*;
                    b.locals.items[@backingInt(local)].through = context.look != .moves;
                    break :blk .{ .bind = .{
                        .local = local,
                        .mode = x.flags,
                        .sub = if (x.sub == .none) .none else .of(try b.pat(x.sub, context)),
                    } };
                },
                .pat_path => |x| try b.unit(i, try b.named(x.path)),
                .pat_lit => |x| .{ .value = try b.expr(x.value) },
                .pat_range => |x| .{ .range = .{
                    .start = try b.endpoint(x.start),
                    .end = try b.endpoint(x.end),
                    .closed = x.kind != .half_open,
                } },
                .pat_ref => |x| .{ .ref = .{
                    .mutability = @fromBackingInt(@backingInt(x.mutability)),
                    .pat = try b.pat(x.pat, context),
                } },
                .pat_deref => |x| .{ .deref = try b.pat(x.pat, context) },
                .pat_box => |x| .{ .box = try b.pat(x.pat, context) },
                .pat_tuple => |x| .{ .tuple = try b.sequence(P, x.elems, context) },
                .pat_slice => |x| .{ .slice = try b.sequence(P, x.elems, context) },
                .pat_or => |x| .{ .or_ = try b.sequence(P, x.alts, context) },
                .pat_guard => |x| .{ .guard = .{
                    .pat = try b.pat(x.pat, context),
                    .cond = try b.expression(x.cond, true),
                } },
                .pat_tuple_struct => |x| .{ .tuple_struct = .{
                    .path = try b.named(x.path),
                    .elems = try b.sequence(P, x.elems, context),
                } },
                .pat_struct => |x| blk: {
                    if (x.path == .none) {
                        break :blk .{ .tuple = try b.namedTuple(
                            P,
                            try b.active(x.fields),
                            context,
                            if (x.rest == .yes) i else .none,
                        ) };
                    }
                    const enabled = try b.active(x.fields);
                    const start = try reserve(h.FieldPat, b.a, &b.pattern_fields, @intCast(enabled.len));
                    for (enabled, start..) |n, j| {
                        const f = tr.as(.pat_field, n);
                        // As in rustc, the attributes of a field set no level for the literals in it. A const argument
                        // in it hears them, from the walk in `names/late.zig`.
                        const v = try b.pat(f.pat, context);
                        b.pattern_fields.items[j] = .{ .name = b.text(f.name), .pat = v };
                    }
                    break :blk .{ .struct_ = .{
                        .path = try b.named(x.path),
                        .fields = .{ .start = start, .len = @intCast(enabled.len) },
                        .rest = x.rest == .yes,
                    } };
                },
                else => return error.PatternSyntax,
            };
            return b.pushPat(i, node);
        }

        fn block(b: *B, i: I, x: @FieldType(t.Node, "block")) Error!E {
            switch (x.kind) {
                .plain, .unsafe_ => {},
                .const_ => if (b.depth != 1 or b.names.column(b.scope.owner, .kind) != .anon_const)
                    return b.push(i, .{ .const_block = try b.child(i) }),
                .try_ => return sugar.tryBlock(b, i, x),
                .async_, .async_move, .gen, .gen_move, .async_gen, .async_gen_move => return sugar.coroutine(b, i, x),
            }
            return b.statements(i, x);
        }

        pub fn statements(b: *B, i: I, x: @FieldType(t.Node, "block")) Error!E {
            const id = try b.push(i, .err);
            const outside = b.heed(i);
            defer b.wraps = outside;
            if (x.label != .none) try b.labels.put(b.a, b.placeOf(i), id);
            const mark = b.pending_stmts.items.len;
            defer b.pending_stmts.shrinkRetainingCapacity(mark);
            var closed = false;
            try b.splice(x.stmts, &b.pending_stmts, &closed, false);
            // What follows the last expression may be a macro that expands to nothing.
            var tail: h.Opt(E) = .none;
            if (!closed and b.pending_stmts.items.len != mark) {
                switch (b.pending_stmts.items[b.pending_stmts.items.len - 1]) {
                    .expr => |s| if (!s.semi) {
                        tail = .of(s.value);
                        _ = b.pending_stmts.pop();
                    },
                    .let, .item => {},
                }
            }
            const list = b.pending_stmts.items[mark..];
            const start = try reserve(h.Stmt, b.a, &b.stmts, @intCast(list.len));
            @memcpy(b.stmts.items[start..], list);
            b.exprs.items[@backingInt(id)] = .{ .block = .{
                .stmts = .{ .start = start, .len = @intCast(list.len) },
                .tail = tail,
                .is_unsafe = x.kind == .unsafe_,
                .grant = x.grant,
                .labelled = x.label != .none,
            } };
            return id;
        }

        // The expansion's braces are a parser container, not a lexical scope.
        // In particular let bindings must remain visible to later statements.
        // `closed` says whether a lone semicolon ended the statements so far.
        fn splice(b: *B, range: t.List, list: *List(h.Stmt), closed: *bool, terminated: bool) Error!void {
            const outer = b.buffer;
            defer b.buffer = outer;
            var rest: ?Rest = .{ .range = range, .terminated = terminated };
            while (rest) |r| rest = try b.spliced(r, list, closed);
        }

        const Rest = struct { range: t.List, terminated: bool };

        /// A macro that ends its statements gives the next round instead of a deeper one: `quote!` of some crates
        /// adds one token and calls itself for the others, which is flat code however long it is.
        fn spliced(b: *B, r: Rest, list: *List(h.Stmt), closed: *bool) Error!?Rest {
            if (b.depth >= nesting.limit) return error.BodyDepth;
            b.depth += 1;
            defer b.depth -= 1;
            const tr = b.tree();
            const stmts = try b.active(r.range);
            if (stmts.len == 0 and r.terminated) closed.* = true;
            for (stmts, 0..) |n, j| {
                const last = j + 1 == stmts.len;
                const outside = b.heed(n);
                defer b.wraps = outside;
                const stmt: h.Stmt = switch (tr.get(n)) {
                    .stmt_empty => {
                        closed.* = true;
                        continue;
                    },
                    .stmt_let => |s| blk: {
                        var init: h.Opt(E) = .none;
                        var look: h.Look = .moves;
                        if (s.init != .none) {
                            const input = try b.operand(s.init, b.implicitMode(n));
                            init = .of(input.value);
                            look = b.lookOf(input);
                        }
                        if (s.is_super == .yes) {
                            if (init.unwrap()) |v| {
                                init = .of(try b.push(n, .{ .use_temp = v }));
                            }
                        }
                        const pattern = try b.pat(s.pat, .{ .look = look });
                        // Only the resolved pattern distinguishes a binding from a constant or a macro's result.
                        if (look != .moves) {
                            const root = b.pats.items[@backingInt(pattern)];
                            if (root == .wild) look = .moves;
                            if (b.simple(pattern)) {
                                look = .moves;
                                b.locals.items[@backingInt(root.bind.local)].through = false;
                            }
                        }
                        // A macro can supply the pattern from another edition. The keyword owns the scope.
                        const short = s.else_ != .none and
                            b.source().tokens.editionAt(@backingInt((try b.written(n)).token)) == .blaze2027;
                        var limit: h.Opt(E) = .none;
                        if (tr.measure(s.ty)) |end| {
                            if (init == .none or
                                s.else_ != .none or
                                !b.simple(pattern) or
                                b.pats.items[@backingInt(pattern)].bind.mode.is_mut)
                            {
                                return error.PatternSyntax;
                            }
                            limit = .of(try b.expr(end));
                        }
                        break :blk .{ .let = .{
                            .short_head = short,
                            .pat = pattern,
                            .look = look,
                            .ty = try b.optType(s.ty),
                            .init = init,
                            .else_ = try b.opt(s.else_),
                            .limit = limit,
                        } };
                    },
                    .stmt_expr, .stmt_macro => blk: {
                        const is_macro = tr.tag(n) == .stmt_macro;
                        const semi = (last and r.terminated) or
                            (if (is_macro) tr.as(.stmt_macro, n).semi == .yes else tr.as(.stmt_expr, n).semi == .yes);
                        const v = if (is_macro) expanded: {
                            const saved = b.buffer;
                            const out = try b.expand(n);
                            if (b.tree().tag(out) == .block) {
                                const inner = b.tree().as(.block, out).stmts;
                                if (last) return .{ .range = inner, .terminated = semi };
                                try b.splice(inner, list, closed, semi);
                                b.buffer = saved;
                                continue;
                            }
                            defer b.buffer = saved;
                            break :expanded try b.expr(out);
                        } else try b.expr(tr.as(.stmt_expr, n).value);
                        break :blk .{ .expr = .{ .value = v, .semi = semi } };
                    },
                    else => .{ .item = try b.child(n) },
                };
                try list.append(b.a, stmt);
                closed.* = false;
            }
            return null;
        }

        fn label(b: *B, i: I, tok: t.OptToken) Error!E {
            if (tok == .none) return b.scope.target orelse error.LoopTarget;
            const r = try b.lookup(i);
            if (r.res != .label) return error.LoopTarget;
            return b.labels.get(r.res.label) orelse error.LoopTarget;
        }

        fn call(b: *B, i: I, node: h.Node) Error!E {
            const e = try b.push(i, node);
            var scope: ?*const Given = if (b.given) |*s| s else null;
            while (scope) |s| : (scope = s.parent) for (s.values) |l|
                try b.capabilities.append(b.a, .{
                    .call = e,
                    .value = try b.push(i, .{ .local = l }),
                    .scope = s.depth,
                });
            return e;
        }

        fn codeClosure(b: *B, arg: I, target: ids.Def) Error!E {
            const def = try b.child(arg);
            const saved = b.enter(def);
            defer b.scope = saved;
            const body = try @import("assert.zig").body(b, arg, target);
            return b.push(
                arg,
                try sugar.store(b, .{
                    .def = def,
                    .params = &.{},
                    .ret = .none,
                    .body = body,
                    .by_move = false,
                    .kind = .closure,
                }),
            );
        }

        fn structure(b: *B, i: I, x: @FieldType(t.Node, "expr_struct")) Error!h.Node {
            const constructor = if (b.choices) |choices| choices.constructors.contains(b.placeOf(i)) else false;
            if (x.path == .none and !constructor) {
                if (x.base != .none) return try b.recordUpdate(i, x);
                return .{ .tuple = try b.namedTuple(E, try b.active(x.fields), {}, .none) };
            }
            const enabled = try b.active(x.fields);
            const start = try reserve(h.FieldInit, b.a, &b.fields, @intCast(enabled.len));
            for (enabled, start..) |n, j| {
                const f = b.tree().as(.expr_struct_field, n);
                const outside = b.heed(n);
                defer b.wraps = outside;
                const v = try b.expr(f.value);
                b.fields.items[j] = .{ .name = b.text(f.name), .value = v };
            }
            const target_path = if (x.path == .none)
                try b.pathStore(.{ .base = .expected, .args = &.{}, .rest = &.{} })
            else
                try b.named(x.path);
            return .{ .struct_ = .{
                .path = target_path,
                .fields = .{ .start = start, .len = @intCast(enabled.len) },
                .base = if (x.base != .none)
                    .{ .value = try b.expr(x.base) }
                else if (x.path == .none or x.rest == .yes)
                    .rest
                else
                    .none,
            } };
        }

        fn construction(b: *B, i: I, x: @FieldType(t.Node, "expr_call")) Error!?h.Node {
            const tr = b.tree();
            const nodes = tr.list(x.args);
            if (nodes.len == 0 or tr.tag(nodes[0]) != .expr_struct_field or tr.tag(x.callee) != .expr_path) return null;
            const path_id = tr.as(.expr_path, x.callee).path;
            var defaults = true;
            if (!b.omitted(path_id)) {
                const p = try b.lookup(path_id);
                if (p.res == .def) {
                    const kind = b.names.column(p.res.def, .kind);
                    defaults = kind != .variant and kind != .union_;
                    if (p.unresolved != 0 or
                        (kind != .struct_ and kind != .variant and kind != .type_alias and kind != .union_))
                    {
                        return null;
                    }
                } else if (p.res != .self_type and p.res != .self_constructor) return null;
            }
            var fields = x.args;
            const last = nodes[nodes.len - 1];
            const update = tr.tag(last) == .expr_range;
            if (update) fields.len -= 1;
            return try b.structure(i, .{
                .path = path_id,
                .fields = fields,
                .base = if (update) tr.as(.expr_range, last).end else .none,
                .rest = if (defaults) .yes else .no,
            });
        }

        fn callArguments(b: *B, i: I, x: @FieldType(t.Node, "expr_call"), callee: E) Error!h.Range(E) {
            const mode = b.callMode(i, callee);
            if (comptime @TypeOf(b.names.*) == crate.Crate) {
                const late = @import("../../names/late.zig");
                if (b.source().tokens.editionAt(@backingInt(b.tree().token(i))).isBlaze()) {
                    if (late.functionTarget(b.names, b.placeOf(x.callee))) |target| {
                        if (try b.recordArguments(i, x.args, target, mode, 0)) |args| return args;
                    }
                }
                if (late.codeTarget(b.names, b.placeOf(x.callee))) |target| {
                    const nodes = try b.active(x.args);
                    const start = try reserve(u32, b.a, &b.words, @intCast(nodes.len));
                    for (nodes, 0..) |arg, pos| {
                        const value = if (late.quotes(b.names, target, pos))
                            try b.codeClosure(arg, target)
                        else
                            try b.passed(arg, mode, false);
                        b.words.items[start + pos] = @backingInt(value);
                    }
                    return .{ .start = start, .len = @intCast(nodes.len) };
                }
            }
            return b.sequence(E, x.args, mode);
        }

        fn methodArguments(b: *B, i: I, list: t.List) Error!h.Range(E) {
            const mode = b.implicitMode(i);
            if (comptime @TypeOf(b.names.*) == crate.Crate) {
                if (b.choices) |choices| {
                    if (choices.methods.get(b.placeOf(i))) |target| {
                        if (try b.recordArguments(i, list, target, mode, 1)) |args| return args;
                        for (b.tree().list(list)) |arg| {
                            if (b.tree().tag(arg) == .expr_struct_field) return error.UnknownParameter;
                        }
                    }
                }
            }
            // Receiver lookup supplies the declaration on the second pass.
            for (b.tree().list(list)) |node| {
                if (b.tree().tag(node) == .expr_struct_field) {
                    const args = try b.active(list);
                    const len: u32 = @intCast(args.len);
                    const start = try reserve(u32, b.a, &b.words, len);
                    const order = try reserve(u32, b.a, &b.words, len);
                    for (args, 0..) |arg, j| {
                        const child_id = try b.passed(b.argumentValue(arg), mode, false);
                        b.words.items[start + j] = @backingInt(child_id);
                        b.words.items[order + j] = @intCast(j);
                    }
                    return .{ .start = start, .len = len, .labels = try b.symbols.intern(",") };
                }
            }
            return b.sequence(E, list, mode);
        }

        fn argumentValue(b: *B, node: I) I {
            const tr = b.tree();
            return if (tr.tag(node) == .expr_struct_field) tr.as(.expr_struct_field, node).value else node;
        }

        fn parameterIndex(home: *const Crate, site: Place, params: []const I, name: ids.Symbol) Error!usize {
            const tr = home.ast(site.buffer);
            for (params, 0..) |param, pos| {
                if (tr.tag(param) != .param) continue;
                const pat_id = tr.as(.param, param).pat;
                if (pat_id == .none or tr.tag(pat_id) != .pat_bind) continue;
                if (home.symbol(site, tr.as(.pat_bind, pat_id).name) == name) return pos;
            }
            return error.UnknownParameter;
        }

        fn defaultValue(b: *B, at: I, home: *const Crate, site: Place, default: I) Error!E {
            const def = home.owners.get(.{ .buffer = site.buffer, .node = default }) orelse
                return error.MissingDefinition;
            const p = try b.pathStore(.{
                .base = .{ .res = .{ .def = def } },
                .args = &.{},
                .rest = &.{},
                .parameter_default = true,
            });
            return b.push(at, .{ .path = p });
        }

        // Only a resolved declaration can supply defaults. In particular,
        // a function pointer with the same signature has no defaults.
        fn recordArguments(b: *B, i: I, list: t.List, target: ids.Def, mode: t.Mode, receiver: u32) Error!?h.Range(E) {
            const home = b.names.home(target);
            const site = home.column(target, .place);
            const tr = home.ast(site.buffer);
            if (tr.tag(site.node) != .item_fn) return null;
            const f = tr.as(.item_fn, site.node);
            if (f.flags.is_extern or f.flags.variadic or f.params.len == 0) return null;
            if (list.len >= f.params.len) {
                for (b.tree().list(list)) |arg| {
                    const tag = b.tree().tag(arg);
                    if (tag == .expr_struct or tag == .expr_struct_field or tag == .expr_tuple) break;
                } else return null;
            }
            const all = try defs.active(b.a, home, site.buffer, tr.list(f.params));
            const visible = all.len - tr.hidden(f, all);
            if (receiver >= visible) return null;
            const params = all[receiver..visible];
            const nodes = try b.active(list);
            if (nodes.len > params.len) return null;
            const len: u32 = @intCast(params.len);
            const supplied = try b.a.alloc(I, len);
            defer b.a.free(supplied);
            @memset(supplied, .none);
            const start = try reserve(u32, b.a, &b.words, len);
            const order = try reserve(u32, b.a, &b.words, len);
            for (nodes, 0..) |node, j| {
                const arg = b.argumentValue(node);
                const pos = if (node == arg)
                    j
                else
                    try parameterIndex(home, site, params, b.text(b.tree().as(.expr_struct_field, node).name));
                if (supplied[pos] != .none) return error.DuplicateRecordField;
                supplied[pos] = arg;
                b.words.items[order + j] = @intCast(pos);
            }
            var next = nodes.len;
            for (params, supplied, 0..) |param, arg, pos| {
                const row = recordFields(home, site, param);
                if (arg == .none) {
                    b.words.items[order + next] = @intCast(pos);
                    next += 1;
                }
                const default = if (tr.tag(param) == .param) tr.as(.param, param).default else I.none;
                const value = if (arg == .none and default != .none) blk: {
                    const v = try b.defaultValue(i, home, site, default);
                    if (b.modes(i)) try b.passes.append(b.a, .{ .expr = v, .kind = .argument });
                    break :blk v;
                } else if (arg != .none and
                    f.flags.code_params and
                    @import("../../names/late.zig").quotes(b.names, target, pos + receiver))
                    try b.codeClosure(arg, target)
                else if (row != null and b.bareRecord(arg))
                    try b.filledRecord(i, arg, row.?.home, row.?.site, row.?.fields)
                else if (arg != .none)
                    try b.passed(arg, mode, false)
                else
                    return error.UnknownParameter;
                b.words.items[start + pos] = @backingInt(value);
            }
            return .{ .start = start, .len = len, .labels = try b.symbols.intern(",") };
        }

        fn bareRecord(b: *B, arg: I) bool {
            if (arg == .none) return true;
            const tr = b.tree();
            if (tr.tag(arg) == .expr_tuple) return tr.as(.expr_tuple, arg).elems.len == 0;
            return tr.tag(arg) == .expr_struct and tr.as(.expr_struct, arg).path == .none;
        }

        const Crate = crate.Crate;
        const RecordFields = struct { home: *const Crate, site: Place, fields: []const I };

        fn recordFields(home: *const Crate, site: Place, param: I) ?RecordFields {
            const tr = home.ast(site.buffer);
            if (tr.tag(param) != .param) return null;
            const ty = tr.as(.param, param).ty;
            if (ty == .none) return null;
            if (tr.tag(ty) == .ty_record)
                return .{ .home = home, .site = site, .fields = tr.list(tr.as(.ty_record, ty).elems) };
            if (tr.tag(ty) != .ty_path) return null;
            const resolved = home.path(.{ .buffer = site.buffer, .node = tr.as(.ty_path, ty).path }) orelse return null;
            if (resolved.unresolved != 0 or resolved.res != .def) return null;
            const alias = resolved.res.def;
            if (home.column(alias, .kind) != .type_alias) return null;
            const place = home.column(alias, .place);
            const source_crate = home.home(alias);
            const tree_ = source_crate.ast(place.buffer);
            if (tree_.tag(place.node) != .item_type) return null;
            const item = tree_.as(.item_type, place.node);
            if (item.ty == .none or tree_.tag(item.ty) != .ty_record) return null;
            if (item.generics != .none and tree_.as(.generics, item.generics).params.len != 0) return null;
            return .{ .home = source_crate, .site = place, .fields = tree_.list(tree_.as(.ty_record, item.ty).elems) };
        }

        fn filledRecord(b: *B, call_site: I, arg: I, home: anytype, site: Place, fields: []const I) Error!E {
            const at = if (arg == .none) call_site else arg;
            const given: []const I = if (arg == .none or b.tree().tag(arg) == .expr_tuple) &.{} else blk: {
                const x = b.tree().as(.expr_struct, arg);
                if (x.base != .none) return b.passed(arg, b.implicitMode(call_site), false);
                break :blk try b.active(x.fields);
            };
            const entries = try b.a.alloc(Member, given.len + fields.len);
            defer b.a.free(entries);
            for (given, 0..) |node, j| {
                const member = b.tree().as(.expr_struct_field, node);
                const child_id = try b.expr(member.value);
                entries[j] = .{
                    .name = b.symbols.get(b.text(member.name)),
                    .child = @backingInt(child_id),
                    .written = j,
                };
            }
            var len = given.len;
            const tr = home.ast(site.buffer);
            defaults: for (fields) |field| {
                const default = tr.as(.field, field).default;
                if (default == .none) continue;
                const field_label = home.symbol(site, tr.token(field));
                for (given) |node| {
                    if (b.text(b.tree().as(.expr_struct_field, node).name) == field_label) continue :defaults;
                }
                const child_id = try b.defaultValue(at, home, site, default);
                entries[len] = .{ .name = b.symbols.get(field_label), .child = @backingInt(child_id), .written = len };
                len += 1;
            }
            const value = try b.push(at, .{ .tuple = try b.layoutTuple(E, entries[0..len]) });
            if (b.modes(call_site)) try b.passes.append(b.a, .{ .expr = value, .kind = .argument });
            return value;
        }

        /// `f(v, 0)` where the callee's crate says that the 0 is `f::<0>(v)`.
        fn legacyCall(b: *B, i: I, x: @FieldType(t.Node, "expr_call")) Error!?E {
            var buf: [16]u8 = undefined;
            const legacy = try @import("../../names/legacy.zig").of(b.names, b.placeOf(x.callee), &buf) orelse
                return null;
            const nodes = b.tree().list(x.args);
            const explicit = try b.a.alloc(h.Path.Arg, legacy.positions.len);
            var filled: usize = 0;
            for (legacy.positions) |j| {
                if (j < nodes.len) {
                    explicit[filled] = .{ .const_ = try b.child(nodes[j]) };
                    filled += 1;
                }
            }
            const callee = try b.expr(x.callee);
            var path_ = b.exprs.items[@backingInt(callee)].path.*;
            const groups = try b.a.alloc(h.Path.Args, 1);
            groups[0] = .{ .segment = 0, .explicit = explicit[0..filled], .inferred_lifetimes = true };
            path_.args = groups;
            const called = try b.pathStore(path_);
            b.exprs.items[@backingInt(callee)] = .{ .path = called };
            const start = try reserve(u32, b.a, &b.words, @intCast(nodes.len - filled));
            var at: usize = start;
            for (nodes, 0..) |n, j| {
                if (!legacy.has(j)) {
                    const v = try b.passed(n, b.implicitMode(i), false);
                    b.words.items[at] = @backingInt(v);
                    at += 1;
                }
            }
            return try b.call(i, .{ .call = .{
                .callee = callee,
                .args = .{ .start = start, .len = @intCast(at - start) },
            } });
        }

        fn with(b: *B, i: I, x: @FieldType(t.Node, "expr_with")) Error!E {
            const tr = b.tree();
            const nodes = tr.list(x.entries);
            const values = try b.a.alloc(h.Local, nodes.len);
            const list = try b.a.alloc(h.Stmt, nodes.len);
            for (nodes, 0..) |node, n| {
                const s = tr.as(.stmt_let, node);
                const init = try b.expr(s.init);
                const pat_ = try b.pat(s.pat, .{});
                // A constant's name is a pattern that binds nothing.
                if (b.pats.items[@backingInt(pat_)] != .bind) return error.PatternSyntax;
                values[n] = b.pats.items[@backingInt(pat_)].bind.local;
                list[n] = .{ .let = .{ .pat = pat_, .ty = .none, .init = .of(init), .else_ = .none } };
            }
            const outer = b.given;
            b.given = .{
                .parent = if (outer) |*o| o else null,
                .values = values,
                .depth = if (outer) |o| o.depth + 1 else 0,
            };
            const body = try b.expr(x.body);
            b.given = outer;
            const start = try reserve(h.Stmt, b.a, &b.stmts, @intCast(nodes.len));
            @memcpy(b.stmts.items[start..][0..nodes.len], list);
            return b.push(i, .{ .block = .{
                .stmts = .{ .start = start, .len = @intCast(nodes.len) },
                .tail = .of(body),
                .is_unsafe = false,
                .labelled = false,
                .with = true,
            } });
        }

        fn interpolation(b: *B, i: I, condition: bool) Error!E {
            const literal = b.placeOf(i);
            defer b.buffer = literal.buffer;
            const root = try b.expand(i);
            const tr = b.tree();
            if (tr.tag(root) != .expr_tuple) return error.ExpansionRoot;
            const pair = tr.list(tr.as(.expr_tuple, root).elems);
            if (pair.len != 2) return error.ExpansionRoot;
            const choices = b.choices orelse return b.expression(pair[0], condition);
            if (choices.borrowed.get(literal)) |args| {
                const marker = try b.expr(pair[1]);
                b.buffer = args.buffer;
                const tree_ = b.tree();
                const nodes = tree_.list(tree_.as(.expr_tuple, args.node).elems);
                const start = try reserve(u32, b.a, &b.words, @intCast(nodes.len));
                for (nodes, start..) |n, j| {
                    const ref = try b.push(n, .{ .borrow = .{
                        .raw = false,
                        .mutability = .not,
                        .value = try b.expr(n),
                    } });
                    b.words.items[j] = @backingInt(ref);
                }
                b.buffer = literal.buffer;
                const holes = try b.push(i, .{ .tuple = .{ .start = start, .len = @intCast(nodes.len) } });
                const both = try reserve(u32, b.a, &b.words, 2);
                b.words.items[both] = @backingInt(marker);
                b.words.items[both + 1] = @backingInt(holes);
                return b.push(i, .{ .tuple = .{ .start = both, .len = 2 } });
            }
            const outer = b.operands;
            defer b.operands = outer;
            b.operands = null;
            const value = try b.expression(pair[0], condition);
            if (b.operands) |args| try choices.pending.put(b.a, value, .{ .literal = literal, .operands = args });
            return value;
        }

        pub fn expr(b: *B, i: I) Error!E {
            return b.expression(i, false);
        }

        pub fn expression(b: *B, i: I, condition: bool) Error!E {
            if (b.depth >= nesting.limit) return error.BodyDepth;
            b.depth += 1;
            defer b.depth -= 1;
            const value = try b.expressionInner(i, condition);
            if (b.choices) |choices| if (choices.widen.contains(b.placeOf(i)))
                return sugar.widenReturn(b, i, value);
            return value;
        }

        fn expressionInner(b: *B, i: I, condition: bool) Error!E {
            const tr = b.tree();
            const node: h.Node = switch (tr.get(i)) {
                .lazy_body => return error.LazyBody,
                .block => |x| return b.block(i, x),
                .expr_text => return b.interpolation(i, condition),
                .expr_macro => {
                    const saved = b.buffer;
                    defer b.buffer = saved;
                    return b.expression(try b.expand(i), condition);
                },
                .expr_paren => |x| return b.expression(x.value, condition),
                .expr_attrs => |x| {
                    const outside = b.heed(i);
                    defer b.wraps = outside;
                    return b.expression(x.value, condition);
                },
                .expr_path => |x| try b.pathExpr(x.path),
                .lit => blk: {
                    var lit = try sugar.literal(b.a, b.symbols, b.source(), tr.token(i));
                    if (lit == .int) lit.int.wraps = b.wraps;
                    break :blk .{ .lit = lit };
                },
                .expr_binary => |x| .{ .binary = .{
                    .lhs = try b.expression(x.lhs, condition and x.op == .and_),
                    .rhs = try b.expression(x.rhs, condition and x.op == .and_),
                    .op = x.op,
                } },
                .expr_unary => |x| blk: {
                    const value = try b.expr(x.value);
                    const operand_node = &b.exprs.items[@backingInt(value)];
                    if (x.op == .neg and operand_node.* == .lit and operand_node.lit == .int) {
                        operand_node.lit.int.negated = true;
                    }
                    break :blk .{ .unary = .{ .value = value, .op = x.op } };
                },
                .expr_assign => |x| try sugar.assignment(b, x),
                .expr_assign_op => |x| .{ .assign_op = .{
                    .lhs = try b.expr(x.lhs),
                    .rhs = try b.expr(x.rhs),
                    .op = x.op,
                } },
                .expr_borrow => |x| .{ .borrow = .{
                    .value = try b.expr(x.value),
                    .raw = x.raw != .not,
                    .mutability = if (x.raw == .raw_mut or x.mutability == .mut) .mut else .not,
                } },
                .expr_cast => |x| .{ .cast = .{ .value = try b.expr(x.value), .ty = try b.tyNode(x.ty) } },
                .expr_call => |x| construct: {
                    if (comptime @TypeOf(b.names.*) == Crate) {
                        if (try b.construction(i, x)) |value| break :construct value;
                    }
                    if (comptime @TypeOf(b.names.*) == crate.Crate) if (try b.legacyCall(i, x)) |e| return e;
                    const callee = try b.expr(x.callee);
                    return b.call(i, .{ .call = .{ .callee = callee, .args = try b.callArguments(i, x, callee) } });
                },
                .expr_method => |x| return b.call(i, .{ .method = .{
                    .receiver = try b.expr(x.receiver),
                    .name = b.text(x.name),
                    .args_generic = if (x.generics == .none) null else &(try b.genericArgs(x.generics, 0))[0],
                    .args = try b.methodArguments(i, x.args),
                } }),
                .expr_field => |x| .{ .field = .{
                    .value = try b.expr(x.value),
                    .name = try b.fieldName(x.name, x.part),
                } },
                .expr_member => |x| .{ .member = .{ .value = try b.expr(x.value), .member = try b.expr(x.member) } },
                .expr_index => |x| .{ .index = .{ .value = try b.expr(x.value), .index = try b.expr(x.index) } },
                .expr_if => |x| .{ .if_ = .{
                    .cond = try b.expression(x.cond, true),
                    .then = try b.expr(x.then),
                    .else_ = try b.opt(x.else_),
                } },
                inline .expr_let, .expr_is => |x, tag| blk: {
                    if (tag == .expr_let and !b.modes(i)) {
                        break :blk .{ .let_ = .{ .pat = try b.pat(x.pat, .{}), .value = try b.expr(x.value) } };
                    }
                    const input = try b.operand(x.value, b.implicitMode(i));
                    const look = b.lookOf(input);
                    const pattern = try b.pat(x.pat, .{ .look = look });
                    if (tag == .expr_is and !condition) {
                        break :blk try sugar.isPattern(b, i, input.value, pattern, look);
                    }
                    break :blk .{ .let_ = .{ .pat = pattern, .value = input.value, .look = look } };
                },
                .expr_handle => |x| try sugar.handle(b, i, x),
                .expr_match => |x| blk: {
                    const input = try b.operand(x.value, b.implicitMode(i));
                    const look = b.lookOf(input);
                    const enabled = try b.active(x.arms);
                    const start = try reserve(h.Arm, b.a, &b.arms, @intCast(enabled.len));
                    for (enabled, start..) |n, j| {
                        const arm = tr.as(.arm, n);
                        const outside = b.heed(n);
                        defer b.wraps = outside;
                        const v: h.Arm = .{
                            .pat = try b.pat(arm.pat, .{ .look = look }),
                            .guard = if (arm.guard == .none) .none else .of(try b.expression(arm.guard, true)),
                            .body = try b.expr(arm.body),
                        };
                        b.arms.items[j] = v;
                    }
                    break :blk .{ .match = .{
                        .value = input.value,
                        .look = look,
                        .arms = .{ .start = start, .len = @intCast(enabled.len) },
                        .source = .match,
                    } };
                },
                inline .expr_loop, .expr_while => |x, tag| {
                    const id = try b.push(i, .err);
                    if (x.label != .none) try b.labels.put(b.a, b.placeOf(i), id);
                    const old = b.scope.target;
                    b.scope.target = id;
                    defer b.scope.target = old;
                    const body = if (tag == .expr_loop)
                        try b.expr(x.body)
                    else
                        try b.push(i, .{ .if_ = .{
                            .cond = try b.expression(x.cond, true),
                            .then = try b.expr(x.body),
                            .else_ = .of(try b.push(i, .{ .break_ = .{ .label = id, .value = .none } })),
                        } });
                    b.exprs.items[@backingInt(id)] = .{ .loop = .{
                        .body = body,
                        .source = if (tag == .expr_loop) .loop else .while_,
                    } };
                    return id;
                },
                .expr_return => |x| .{
                    .return_ = if (b.scope.fails)
                        .of(try sugar.succeed(b, i, (try b.opt(x.value)).unwrap()))
                    else
                        try b.opt(x.value),
                },
                .expr_fail => |x| try sugar.fail(b, i, x.value),
                .expr_before => |x| try sugar.before(b, i, x.value),
                .expr_within => |x| try sugar.within(b, i, x.binding, x.pat),
                .expr_continue => |x| .{ .continue_ = try b.label(i, x.label) },
                .expr_break => |x| .{ .break_ = .{ .label = try b.label(i, x.label), .value = try b.opt(x.value) } },
                .expr_become => |x| .{ .become_ = try b.expr(x.value) },
                .expr_yield => |x| .{ .yield_ = try b.opt(x.value) },
                .expr_tuple => |x| if (x.elems.len == 0 and
                    b.choices != null and
                    b.choices.?.constructors.contains(b.placeOf(i)))
                    try b.structure(i, .{ .path = .none, .fields = .{}, .base = .none, .rest = .yes })
                else
                    .{ .tuple = try b.sequence(E, x.elems, null) },
                .expr_array => |x| .{ .array = try b.sequence(E, x.elems, null) },
                .expr_repeat => |x| .{ .repeat = .{ .value = try b.expr(x.value), .len = try b.child(x.len) } },
                .expr_struct => |x| try b.structure(i, x),
                .expr_yeet => return error.YeetExpression,
                .expr_with => |x| return b.with(i, x),
                .expr_for => |x| if (x.kind == .@"inline")
                    return @import("comptime.zig").loop(b, i, x)
                else
                    try sugar.forLoop(b, i, x),
                .expr_try => |x| try sugar.question(b, i, x.value, .none),
                .expr_default => |x| try sugar.question(b, i, x.value, x.other),
                .expr_await => |x| try sugar.awaitExpr(b, i, x.value),
                .expr_builtin => |x| try builtin.lower(b, i, x),
                .expr_row => .{ .local = b.scope.row orelse return error.MissingBinding },
                .expr_infer => return error.AssignmentPattern,
                .expr_range => |x| try sugar.rangeExpr(b, x),
                .expr_closure => |x| try sugar.closure(b, i, x),
                else => return error.ExpressionSyntax,
            };
            return b.push(i, node);
        }
    };
}

test {
    _ = sugar;
    _ = @import("modes_test.zig");
}
