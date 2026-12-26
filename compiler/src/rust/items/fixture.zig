//! Item tests in one file without imports, expansion or cfg.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const defs = @import("../names/defs.zig");
const Symbols = @import("../symbols.zig").Symbols;
const t = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const A = std.mem.Allocator;
const Def = ids.Def;
const Symbol = ids.Symbol;
const Index = t.Index;
const Place = defs.Place;
const ArrayList = std.ArrayList;
const mem = std.mem;
const Entry = struct { row: defs.Row, children: ArrayList(Def) = .empty, attrs: ArrayList(Place) = .empty };
const Named = struct { name: Symbol, def: Def };
const Key = struct { scope: Def, name: Symbol };

fn place(n: Index) Place {
    return .{ .buffer = @fromBackingInt(0), .node = n };
}

pub fn parse(a: A, symbols: *Symbols, source: []const u8) !Crate {
    const tokens = try @import("../syntax/source.zig").lex(a, symbols, source, .rust2024);
    const parsed = try @import("../syntax/parse.zig").parseFull(a, &tokens);
    return fromTree(a, symbols, tokens, parsed.tree);
}

pub fn fromTree(a: A, symbols: *Symbols, tokens: @import("../syntax/tokens.zig").Tokens, tree: t.Tree) !Crate {
    if (tree.faults().len != 0) return error.Syntax;
    var c: Crate = .{
        .a = a,
        .symbols = symbols,
        .source = .{ .tree = tree, .tokens = tokens, .from = .{ .file = "fixture.rs" } },
        .owners = try a.alloc(Def, tree.len()),
    };
    @memset(c.owners, .none);
    try c.visit(.none, .none, false, false);
    return c;
}

pub const Crate = struct {
    a: A,
    symbols: *Symbols,
    source: defs.Source,
    owners: []Def,
    entries: ArrayList(Entry) = .empty,
    lang: ArrayList(Named) = .empty,
    traits: ArrayList(Def) = .empty,
    bindings: IdMap(Key, Def) = .empty,

    pub fn count(c: *const Crate) usize {
        return c.entries.items.len;
    }

    pub fn named(c: *const Crate, name: []const u8) Def {
        for (c.entries.items, 0..) |e, i| {
            if (mem.eql(u8, c.symbols.get(e.row.name), name)) return Def.fromRaw(@intCast(i));
        }
        return .none;
    }

    pub fn first(c: *const Crate, kind: defs.Kind) Def {
        for (c.entries.items, 0..) |e, i| if (e.row.kind == kind) return Def.fromRaw(@intCast(i));
        return .none;
    }

    pub fn row(c: *const Crate, d: Def) defs.Row {
        return c.entries.items[d.index].row;
    }

    pub fn column(
        c: *const Crate,
        d: Def,
        comptime field: std.meta.FieldEnum(defs.Row),
    ) @FieldType(defs.Row, @tagName(field)) {
        return @field(c.row(d), @tagName(field));
    }

    pub fn children(c: *const Crate, d: Def) []const Def {
        return c.entries.items[d.index].children.items;
    }

    /// Nothing is put into a fixture later.
    pub fn follows(_: *const Crate, x: Def, y: Def) bool {
        return x.index > y.index;
    }

    pub fn sources(c: *const Crate) []const defs.Source {
        return @as(*const [1]defs.Source, @ptrCast(&c.source));
    }

    pub fn attrs(c: *const Crate, d: Def) []const Place {
        return c.entries.items[d.index].attrs.items;
    }

    pub fn askedOf(c: *const Crate, d: Def) @import("../names/attrs.zig").AskedSet {
        return @import("../names/attrs.zig").asked(c.sources(), c.attrs(d));
    }

    pub fn enables(c: *const Crate, feature: Symbol) bool {
        const tokens = &c.source.tokens;
        var inside = false;
        for (0..tokens.tags.len) |i| {
            const word = tokens.text.at(i);
            if (word == @import("../symbols.zig").known("feature")) {
                inside = true;
            } else if (tokens.tags[i] == .r_paren) {
                inside = false;
            } else if (inside and word == feature) {
                return true;
            }
        }
        return false;
    }

    pub fn gated(_: *const Crate, _: Def) bool {
        return false;
    }

    pub fn langItems(c: *const Crate) []const Named {
        return c.lang.items;
    }

    pub fn diagnosticItems(_: *const Crate) []const Named {
        return &.{};
    }

    pub fn faults(_: *const Crate) []const defs.Fault {
        return &.{};
    }

    pub fn definesOpaque(_: *const Crate, _: Place) []const Def {
        return &.{};
    }

    pub fn opaqueOwners(_: *const Crate, _: Def) []const Def {
        return &.{};
    }

    pub fn traitsInScope(c: *const Crate, _: Place) []const Def {
        return c.traits.items;
    }

    pub fn output(_: *const Crate, _: Place) ?Place {
        return null;
    }

    pub fn expansion(_: *const Crate, _: Place) ?ids.Buffer {
        return null;
    }

    pub fn lookup(c: *const Crate, scope: Def, ns: defs.Namespace, name: Symbol) ?defs.Res {
        const d = c.bindings.get(.{ .scope = scope, .name = name }) orelse return null;
        const space: defs.Namespace = switch (c.column(d, .kind)) {
            .fn_, .static, .const_, .assoc_fn, .assoc_const, .param_const => .values,
            .macro => .macros,
            else => .types,
        };
        if (space == ns) return .{ .def = d };
        if (ns == .values) {
            for (c.children(d)) |child| {
                if (c.column(child, .kind) == .constructor) return .{ .def = child };
            }
        }
        return null;
    }

    fn sym(c: *const Crate, token: t.Token) Symbol {
        return c.source.tokens.text.at(@backingInt(token));
    }

    fn resolve(c: *const Crate, scope: Def, name: Symbol) ?defs.Res {
        const text = c.symbols.get(name);
        if (mem.eql(u8, text, "'static")) return .static_lifetime;
        if (mem.eql(u8, text, "'_")) return .inferred_lifetime;
        var d = scope;
        while (d != Def.none) : (d = c.column(d, .parent)) {
            const k = c.column(d, .kind);
            if (mem.eql(u8, text, "Self") and (k == .impl or k == .trait or k == .trait_alias)) {
                return .{ .self_type = d };
            }
            if (c.bindings.get(.{ .scope = d, .name = name })) |found| return .{ .def = found };
        }
        if (std.meta.stringToEnum(ty.Prim, text)) |p| return .{ .prim = p };
        return null;
    }

    pub fn path(c: *const Crate, p: Place) ?defs.Partial {
        const tree = &c.source.tree;
        const scope = c.owners[@backingInt(p.node)];
        if (scope == Def.none) return null;
        if (tree.tag(p.node) != .path) {
            return .{ .res = c.resolve(scope, c.sym(tree.token(p.node))) orelse return null };
        }
        const x = tree.as(.path, p.node);
        const segs = tree.list(x.segments);
        if (segs.len == 0 or (x.qself != .none and x.trait_len == 0)) return null;
        var res = c.resolve(scope, c.sym(tree.token(segs[0]))) orelse return null;
        var remaining = x.segments.len - 1;
        for (segs[1..]) |seg| {
            if (res != .def) break;
            const next = c.bindings.get(.{ .scope = res.def, .name = c.sym(tree.token(seg)) }) orelse break;
            res = .{ .def = next };
            remaining -= 1;
        }
        return .{ .res = res, .unresolved = remaining };
    }

    fn add(c: *Crate, parent: Def, kind: defs.Kind, n: Index, name: Symbol) !Def {
        const d = try Def.init(@fromBackingInt(0), @intCast(c.count()));
        try c.entries.append(c.a, .{ .row = .{
            .kind = kind,
            .place = place(n),
            .name = name,
            .parent = parent,
            .vis = .public,
        } });
        if (parent != Def.none) try c.entries.items[parent.index].children.append(c.a, d);
        if (name != .empty and kind != .constructor) try c.bindings.put(c.a, .{ .scope = parent, .name = name }, d);
        if (kind == .trait) try c.traits.append(c.a, d);
        return d;
    }

    fn attributes(c: *Crate, d: Def, list: t.List) !void {
        const tree = &c.source.tree;
        for (tree.list(list)) |n| {
            if (tree.tag(n) != .attr) continue;
            try c.entries.items[d.index].attrs.append(c.a, place(n));
            const attr = tree.as(.attr, n);
            const word = @import("../names/attrs.zig").wordOf(tree, &c.source.tokens, n);
            if (word != @import("../symbols.zig").known("lang")) continue;
            const start = @backingInt(attr.args.start);
            if (start + 2 != @backingInt(attr.args.end)) return error.BadLang;
            const value = c.symbols.get(c.source.tokens.text.at(start + 1));
            if (value.len < 2) return error.BadLang;
            try c.lang.append(c.a, .{ .name = try c.symbols.intern(value[1 .. value.len - 1]), .def = d });
        }
    }

    fn visit(
        c: *Crate,
        parent: Def,
        n: Index,
        input: bool,
        binder: bool,
    ) (A.Error || error{ TooManyDefinitions, BadLang })!void {
        @setEvalBranchQuota(60000);
        const tree = &c.source.tree;
        const owner = if (parent == Def.none) defs.Kind.module else c.column(parent, .kind);
        const associated = owner == .trait or owner == .impl;
        const node = tree.get(n);
        const kind: ?defs.Kind = switch (node) {
            .root, .item_mod => .module,
            .item_struct => .struct_,
            .item_union => .union_,
            .item_enum => .enum_,
            .variant => .variant,
            .field => .field,
            .item_trait => .trait,
            .item_trait_alias => .trait_alias,
            .item_impl => .impl,
            .item_type => if (associated) .assoc_type else if (owner == .foreign_mod) .foreign_type else .type_alias,
            .item_const => if (associated) .assoc_const else .const_,
            .item_static => .static,
            .item_fn => if (associated) .assoc_fn else .fn_,
            .item_foreign_mod => .foreign_mod,
            .param_type => .param_type,
            .param_const => .param_const,
            .param_lifetime => if (binder) null else .param_lifetime,
            .ty_impl => if (input) .param_impl else .opaque_type,
            .expr_closure => .closure,
            else => null,
        };
        var d = parent;
        if (kind) |k| {
            const name: Symbol = switch (node) {
                inline else => |x| if (!@hasField(@TypeOf(x), "name"))
                    .empty
                else if (@TypeOf(x.name) == t.Token)
                    c.sym(x.name)
                else if (x.name.unwrap()) |tok|
                    c.sym(tok)
                else
                    .empty,
            };
            d = try c.add(parent, k, n, name);
        }
        c.owners[@backingInt(n)] = d;
        switch (node) {
            .expr_closure => |x| {
                if (x.flags.is_async) _ = try c.add(d, .closure, n, .empty);
            },
            .item_fn => |f| {
                if (f.flags.suspends()) _ = try c.add(d, .opaque_type, n, .empty);
            },
            .data_tuple, .data_unit => {
                if (owner == .struct_ or owner == .variant) _ = try c.add(d, .constructor, n, c.column(d, .name));
            },
            else => {},
        }
        switch (node) {
            inline else => |x, tag| {
                inline for (comptime std.meta.fieldNames(@TypeOf(x))) |field| {
                    const value = @field(x, field);
                    if (@TypeOf(value) == Index and value != .none) {
                        const anon = comptime switch (tag) {
                            .variant => mem.eql(u8, field, "discriminant"),
                            .ty_array => mem.eql(u8, field, "len"),
                            .arg_const => true,
                            .param_const => mem.eql(u8, field, "default"),
                            else => false,
                        };
                        const scope = if (anon) try c.add(d, .anon_const, value, .empty) else d;
                        try c.visit(scope, value, input or tag == .param or tag == .param_self, false);
                    }

                    if (@TypeOf(value) == t.List) {
                        if (comptime mem.eql(u8, field, "attrs")) {
                            if (kind != null) try c.attributes(d, value);
                        } else {
                            for (tree.list(value)) |child| {
                                try c.visit(d, child, input, comptime mem.eql(u8, field, "binder"));
                            }
                        }
                    }
                }
            },
        }
    }
};
