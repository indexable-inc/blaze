test {
    _ = @import("tt.zig");
    _ = @import("imports.zig");
    _ = @import("modules.zig");
    _ = @import("cfg.zig");
    _ = @import("transcribe.zig");
    _ = @import("builtin.zig");
    _ = @import("format.zig");
}
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const defs = @import("defs.zig");
const tt = @import("tt.zig");
const imports = @import("imports.zig");
const modules = @import("modules.zig");
const attrs_mod = @import("attrs.zig");
const builtin = @import("builtin.zig");
const entry = @import("../syntax/entry.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const A = std.mem.Allocator;
const Def = ids.Def;
const Place = defs.Place;
const Symbol = ids.Symbol;
const Str = []const u8;
pub const Symbols = tt.Symbols;
pub const Dependency = struct { name: Str, crate: *const Crate };
pub const Proc = struct { call: Place, tokens: Tokens };
pub const Options = struct {
    symbols: *Symbols,
    file: Str,
    name: Str,
    id: ids.Crate,
    read: modules.Read,
    edition: ids.Edition,
    deps: []const Dependency = &.{},
    prelude: ?Def = null,
    cfg: @import("cfg.zig").Set = .{},
    env: []const builtin.Env = &.{},
    outputs: []const Proc = &.{},
    parser: ?@import("match.zig").Parser = null,
};
const Item = struct { name: Symbol, def: Def };
const Map = std.AutoHashMapUnmanaged;
const List = std.ArrayList;
const Slice = struct { start: usize = 0, len: usize = 0 };
const Key = struct { owner: Def, name: Symbol };
const BufferData = struct { tokens: tt.View, src: Str };

pub const Crate = struct {
    a: A,
    options: Options,
    symbols: *Symbols,
    table: imports.Table,
    bytes: usize = 0,
    total: usize = 0,
    resolved: usize = 0,
    buffers: List(defs.Source) = .empty,
    data: List(BufferData) = .empty,
    rows: std.MultiArrayList(defs.Row) = .empty,
    metadata: List(attrs_mod.Attrs) = .empty,
    langs: List(Item) = .empty,
    diagnostics: List(Item) = .empty,
    issues: List(defs.Fault) = .empty,
    results: Map(Place, defs.Partial) = .empty,
    outputs: Map(Place, Place) = .empty,
    provided: Map(Place, Tokens) = .empty,
    inactive: Map(Place, void) = .empty,
    params: Map(Key, Def) = .empty,
    owners: Map(Place, Def) = .empty,
    edges: []Def = &.{},
    ranges: []Slice = &.{},
    traits: Map(Def, []const Def) = .empty,
    foreign: Map(ids.Crate, *const Crate) = .empty,
    contexts: List(Def) = .empty,

    pub fn home(c: *const Crate, d: Def) *const Crate {
        return if (d.owner() == c.options.id) c else c.foreign.get(d.owner()).?;
    }
    pub fn row(c: *const Crate, d: Def) defs.Row {
        return c.home(d).rows.get(d.index);
    }
    pub fn children(c: *const Crate, d: Def) []const Def {
        const h = c.home(d);
        const r = h.ranges[d.index];
        return h.edges[r.start..][0..r.len];
    }
    pub fn attrs(c: *const Crate, d: Def) []const Place {
        return c.home(d).metadata.items[d.index].places;
    }
    pub fn sources(c: *const Crate) []const defs.Source {
        return c.buffers.items;
    }
    pub fn view(c: *const Crate, b: ids.Buffer) tt.View {
        return c.data.items[@backingInt(b)].tokens;
    }
    pub fn ast(c: *const Crate, b: ids.Buffer) *const tree.Tree {
        return &c.sources()[@backingInt(b)].tree;
    }
    pub fn symbol(c: *const Crate, p: Place, t: tree.Token) Symbol {
        return c.view(p.buffer).tokens.text[@backingInt(t)];
    }
    pub fn intern(c: *const Crate, s: Str) !Symbol {
        return @fromBackingInt(try c.symbols.intern(s));
    }
    pub fn text(c: *const Crate, s: Symbol) Str {
        return c.symbols.get(@backingInt(s));
    }
    pub fn langItems(c: *const Crate) []const Item {
        return c.langs.items;
    }
    pub fn diagnosticItems(c: *const Crate) []const Item {
        return c.diagnostics.items;
    }
    pub fn faults(c: *const Crate) []const defs.Fault {
        return c.issues.items;
    }
    pub fn proc(c: *const Crate, p: Place) ?Tokens {
        return c.provided.get(p);
    }
    pub fn active(c: *const Crate, p: Place) bool {
        return !c.inactive.contains(p);
    }
    pub fn output(c: *const Crate, p: Place) ?Place {
        return c.outputs.get(p);
    }
    pub fn expansion(c: *const Crate, p: Place) ?ids.Buffer {
        return (c.output(p) orelse return null).buffer;
    }
    pub fn lookup(c: *const Crate, m: Def, ns: defs.Namespace, s: Symbol) ?defs.Res {
        return c.table.lookup(m, ns, s);
    }
    pub fn path(c: *const Crate, p: Place) ?defs.Partial {
        return c.results.get(p) orelse c.table.imported(p);
    }
    pub fn traitsInScope(c: *const Crate, p: Place) []const Def {
        return c.traits.get(c.scope(c.owners.get(p) orelse return &.{})) orelse &.{};
    }
    pub fn fault(c: *Crate, p: Place, code: defs.Code, msg: Str) !void {
        try c.issues.append(c.a, .{ .place = p, .token = c.ast(p.buffer).token(p.node), .code = code, .text = msg });
    }
    pub fn record(c: *Crate, p: Place, r: defs.Partial) !void {
        const e = try c.results.getOrPut(c.a, p);
        if (!e.found_existing) c.total += 1 else if (e.value_ptr.res != .err) c.resolved -= 1;
        if (r.res != .err) c.resolved += 1;
        e.value_ptr.* = r;
    }
    pub fn scope(c: *const Crate, d: Def) Def {
        var cur = d;
        while (c.row(cur).kind != .module) cur = c.row(cur).parent;
        return cur;
    }
    pub fn candidate(c: *const Crate, owner: Def, name: Symbol, ns: defs.Namespace) ?defs.Res {
        var d = owner;
        while (c.row(d).kind != .module) : (d = c.row(d).parent) {
            if (c.params.get(.{ .owner = d, .name = name })) |param| {
                if ((c.row(param).kind == .param_const) == (ns == .values)) return .{ .def = param };
            }
            if ((c.row(d).kind == .trait or c.row(d).kind == .impl) and std.mem.eql(u8, c.text(name), "Self"))
                return if (ns == .values) .{ .self_constructor = d } else .{ .self_type = d };
        }
        if (c.table.resolve(d, ns, &.{name}, false)) |r| return r.res;
        if (ns == .types and !std.mem.eql(u8, c.text(name), "never")) {
            if (std.meta.stringToEnum(@import("../types/ty.zig").Prim, c.text(name))) |prim| return .{ .prim = prim };
        }
        return null;
    }
    pub fn segments(c: *const Crate, p: Place, buf: []Symbol) []Symbol {
        const t = c.ast(p.buffer);
        const list = t.list(t.as(.path, p.node).segments);
        for (list, 0..) |n, i| buf[i] = c.symbol(p, t.token(n));
        return buf[0..list.len];
    }
    pub fn resolvePath(c: *Crate, owner: Def, p: Place, ns: defs.Namespace, first: ?defs.Res) !defs.Partial {
        try c.owners.put(c.a, p, owner);
        const t = c.ast(p.buffer);
        const q = t.as(.path, p.node);
        var small: [16]Symbol = undefined;
        const seg = c.segments(p, if (q.segments.len <= small.len) &small else try c.a.alloc(Symbol, q.segments.len));
        if (seg.len == 0) return .{ .res = .err };
        if (q.qself != .none and q.trait_len == 0) {
            try c.fault(p, .gap, "qualified path without trait");
            return .{ .res = .err };
        }
        const global = q.global == .yes;
        const scope_id = c.scope(owner);
        const tok = t.token(t.list(q.segments)[0]);
        const v = c.view(p.buffer);
        const ctx = v.tokens.context(@backingInt(tok));
        if (ctx != .root and @backingInt(ctx) <= c.contexts.items.len and v.tokens.tags[@backingInt(tok)] == .kw_crate) {
            const root = c.home(c.contexts.items[@backingInt(ctx) - 1]).table.root;
            if (seg.len == 1) return .{ .res = .{ .def = root } };
            if (c.table.resolve(root, ns, seg[1..], false)) |r| return r;
            try c.fault(p, .unresolved_path, c.text(seg[1]));
            return .{ .res = .err };
        }
        if (!global) {
            if (first orelse c.candidate(owner, seg[0], if (seg.len > 1) .types else ns)) |r| {
                if (seg.len == 1 or r != .def or !c.table.modules.contains(r.def)) return .{ .res = r, .unresolved = @intCast(seg.len - 1) };
            }
        }
        if (c.table.resolve(scope_id, ns, seg, global)) |r| return r;
        try c.fault(p, c.table.problem(scope_id, ns, seg, global) orelse .unresolved_path, c.text(seg[0]));
        return .{ .res = .err };
    }
    pub fn add(c: *Crate, r: defs.Row, m: attrs_mod.Attrs) !Def {
        const d = try Def.init(c.options.id, @intCast(c.rows.len));
        try c.rows.append(c.a, r);
        try c.metadata.append(c.a, m);
        if (m.lang) |s| try c.langs.append(c.a, .{ .name = s, .def = d });
        if (m.diagnostic) |s| try c.diagnostics.append(c.a, .{ .name = s, .def = d });
        try c.owners.put(c.a, r.place, d);
        return d;
    }
    pub fn parse(c: *Crate, v: tt.View, src: Str, from: @FieldType(defs.Source, "from"), kind: entry.Entry) !Place {
        var tokens = v;
        tokens.buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
        const parser = c.options.parser orelse return error.ParserUnavailable;
        const parsed = try parser(c.a, &tokens.tokens, kind, 0);
        const p: Place = .{ .buffer = tokens.buffer, .node = parsed.node };
        try c.buffers.append(c.a, .{ .tokens = tokens.tokens, .tree = parsed.tree, .from = from });
        try c.data.append(c.a, .{ .tokens = tokens, .src = src });
        c.bytes += src.len;
        if (tokens.doc_comments != 0) try c.fault(p, .gap, "doc comment tokens");
        for (parsed.tree.errors.items) |e| try c.issues.append(c.a, .{ .place = p, .token = e.token, .code = .syntax, .text = e.message });
        if (from == .call) try c.outputs.put(c.a, from.call, p);
        return p;
    }
    fn finish(c: *Crate) !void {
        try c.table.finish();
        try c.issues.appendSlice(c.a, c.table.faults.items);
        c.ranges = try c.a.alloc(Slice, c.rows.len);
        @memset(c.ranges, .{});
        c.edges = try c.a.alloc(Def, c.rows.len - 1);
        const parents = c.rows.items(.parent);
        for (parents[1..]) |p| c.ranges[p.index].len += 1;
        var pos: usize = 0;
        for (c.ranges, 0..) |*r, i| {
            r.start = pos;
            pos += r.len;
            r.len = 0;
            if (c.rows.items(.kind)[i] == .module) {
                const d = try Def.init(c.options.id, @intCast(i));
                var traits_list: List(Def) = .empty;
                for (c.table.names(d)) |key| {
                    if (key.ns != .types) continue;
                    const res = c.table.resolve(d, .types, &.{key.name}, false) orelse continue;
                    if (res.res == .def and c.row(res.res.def).kind == .trait) try traits_list.append(c.a, res.res.def);
                }
                try c.traits.put(c.a, d, traits_list.items);
            }
        }
        for (parents[1..], 1..) |p, i| {
            const r = &c.ranges[p.index];
            c.edges[r.start + r.len] = try Def.init(c.options.id, @intCast(i));
            r.len += 1;
        }
        for (0..c.rows.len) |i| try @import("late.zig").resolve(c.a, c, try Def.init(c.options.id, @intCast(i)));
    }
};

/// All buffers and query results live in the caller's crate arena.
pub fn build(a: A, o: Options) !Crate {
    const root = try Def.init(o.id, 0);
    var c: Crate = .{ .a = a, .options = o, .symbols = o.symbols, .table = try .init(a, o.symbols, root, o.edition) };
    c.table.prelude = o.prelude;
    for (o.deps) |dep| {
        const other = dep.crate;
        if (other.symbols != o.symbols or other.options.id == o.id) return error.InvalidDependency;
        try c.foreign.put(a, other.options.id, other);
        var it = other.foreign.iterator();
        while (it.next()) |e| try c.foreign.put(a, e.key_ptr.*, e.value_ptr.*);
        try c.table.copyPublic(&other.table);
        try c.table.external(try c.intern(dep.name), other.table.root);
    }
    for (o.outputs) |out| try c.provided.put(a, out.call, out.tokens);
    const src = try o.read(a, o.file);
    const v = try tt.lex(a, o.symbols, src, o.edition);
    if (o.parser == null) {
        c.bytes = src.len;
        try c.issues.append(a, .{ .place = .{ .buffer = v.buffer, .node = .none }, .token = @fromBackingInt(0), .code = .gap, .text = "parser unavailable" });
        return c;
    }
    const p = try c.parse(v, src, .{ .file = o.file }, .file);
    const node = c.ast(p.buffer).as(.root, p.node);
    const m = try attrs_mod.read(&c, p, node.attrs);
    _ = try c.add(.{ .parent = Def.none, .kind = .module, .name = try c.intern(o.name), .vis = .public, .place = p }, m orelse .{});
    if (m != null) try @import("collect.zig").run(&c, p, node.items);
    try c.finish();
    return c;
}

test "rust.names crate resolves an expanded item in a signature and a parameter in a body" {
    const fixture = struct {
        fn read(_: A, _: Str) anyerror!Str {
            return "macro_rules! make { ($x:ident) => {pub struct $x;} } make!(A); fn f(x:A){x}";
        }
        fn tok(i: u32) tree.Token {
            return @fromBackingInt(i);
        }
        fn pathAt(t: *tree.Tree, a: A, i: u32) !tree.Index {
            const seg = try t.add(a, tok(i), .{ .segment = .{ .args = .none } });
            return t.add(a, tok(i), .{ .path = .{ .global = .no, .qself = .none, .trait_len = 0, .segments = try t.addList(a, &.{seg}) } });
        }
        fn parse(a: A, tokens: *const Tokens, k: entry.Entry, _: u32) A.Error!entry.Parsed {
            var t: tree.Tree = .{};
            const root: tree.Node = .{ .root = .{ .attrs = .{}, .items = .{} } };
            _ = try t.add(a, tok(0), root);
            const items = if (k == .items) blk: {
                const vis = try t.add(a, tok(0), .{ .visibility = .{ .kind = .public, .path = .none } });
                const data = try t.add(a, tok(3), .{ .data_unit = .{} });
                const item = try t.add(a, tok(1), .{ .item_struct = .{ .attrs = .{}, .vis = vis, .name = tok(2), .generics = .none, .data = data } });
                break :blk try t.addList(a, &.{item});
            } else blk: {
                const rule = try t.add(a, tok(0), .{ .item_macro_rules = .{ .attrs = .{}, .name = tok(2), .body = .{ .start = tok(4), .end = tok(18) } } });
                const call = try t.add(a, tok(19), .{ .item_macro_call = .{ .attrs = .{}, .path = try pathAt(&t, a, 19), .open = tok(21), .args = .{ .start = tok(22), .end = tok(23) } } });
                const pat = try t.add(a, tok(28), .{ .pat_bind = .{ .name = tok(28), .flags = .{}, .sub = .none } });
                const ty = try t.add(a, tok(30), .{ .ty_path = .{ .path = try pathAt(&t, a, 30) } });
                const param = try t.add(a, tok(28), .{ .param = .{ .attrs = .{}, .pat = pat, .ty = ty } });
                const value = try t.add(a, tok(33), .{ .expr_path = .{ .path = try pathAt(&t, a, 33) } });
                const stmt = try t.add(a, tok(33), .{ .stmt_expr = .{ .attrs = .{}, .value = value, .semi = .no } });
                const body = try t.add(a, tok(32), .{ .block = .{ .attrs = .{}, .kind = .plain, .label = .none, .stmts = try t.addList(a, &.{stmt}) } });
                const f = try t.add(a, tok(25), .{ .item_fn = .{ .name = tok(26), .attrs = .{}, .vis = .none, .abi = .none, .flags = .{}, .generics = .none, .params = try t.addList(a, &.{param}), .ret = .none, .body = body } });
                break :blk try t.addList(a, &.{ rule, call, f });
            };
            const n = try t.add(a, tok(0), .{ .root = .{ .attrs = .{}, .items = items } });
            t.rows.set(0, t.rows.get(@backingInt(n)));
            return .{ .tree = t, .node = .none, .end = @intCast(tokens.tags.len - 1) };
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(Symbols);
    try syms.init(a);
    const c = try build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "sample", .file = "lib.rs", .read = fixture.read, .edition = .rust2021, .parser = fixture.parse });
    for (c.faults()) |f| std.debug.print("{s} {s}\n", .{ @tagName(f.code), f.text });
    try std.testing.expectEqual(0, c.faults().len);
    try std.testing.expectEqual(2, c.sources().len);
    try std.testing.expectEqual(3, c.children(c.table.root).len);
    try std.testing.expectEqual(4, c.resolved);
    const s = try c.intern("A");
    try std.testing.expectEqual(defs.Kind.struct_, c.row(c.lookup(c.table.root, .types, s).?.def).kind);
    try std.testing.expectEqual(defs.Kind.constructor, c.row(c.lookup(c.table.root, .values, s).?.def).kind);
}
