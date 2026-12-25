//! Importable spellings, indexed on the first miss.
const std = @import("std");
const ids = @import("../ids.zig");
const defs = @import("defs.zig");
const imports = @import("imports.zig");
const Crate = @import("crate.zig").Crate;
const Map = @import("../map.zig").Map;
const A = std.mem.Allocator;
const Def = ids.Def;
const Symbol = ids.Symbol;
const Str = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;

pub const Found = struct {
    def: Def,
    path: Str,
    root: Def,

    fn before(_: void, x: Found, y: Found) bool {
        return mem.lessThan(u8, x.path, y.path);
    }
};
const Entry = struct {
    item: Found,
    vis: defs.Visibility,
    ns: defs.Namespace,

    fn root(d: Def, path: Str) Entry {
        return .{ .item = .{ .def = d, .root = d, .path = path }, .ns = .types, .vis = .public };
    }

    fn before(_: void, x: Entry, y: Entry) bool {
        return Found.before({}, x.item, y.item);
    }
};
const Bucket = ArrayList(Entry);

// A binding points at the definition, so its attributes do not include
// attributes of the re-export. Read those separately, only on discovery.
const Exports = struct {
    const Key = struct { module: Def, name: Symbol, target: Def };
    checked: Map(ids.Crate, void) = .empty,
    excluded: Map(Key, void) = .empty,

    fn inspect(self: *Exports, a: A, c: *const Crate, h: *const Crate) A.Error!void {
        if ((try self.checked.getOrPut(a, h.options.id)).found_existing) return;
        for (h.rows.items(.kind), 0..) |kind, i| {
            if (kind != .use) continue;
            const d: Def = .{ .crate = h.table.root.crate, .index = @intCast(i) };
            if (h.attrs(d).len == 0 or c.canFind(d)) continue;
            const p = h.column(d, .place);
            const t = h.ast(p.buffer);
            if (t.tag(p.node) != .item_use) continue;
            try self.hide(a, h, h.scope(d), .{ .buffer = p.buffer, .node = t.as(.item_use, p.node).tree });
        }
    }

    fn hide(self: *Exports, a: A, h: *const Crate, module: Def, p: defs.Place) A.Error!void {
        const t = h.ast(p.buffer);
        const use = t.as(.use_tree, p.node);
        for (t.list(use.children)) |child| try self.hide(a, h, module, .{ .buffer = p.buffer, .node = child });
        const r = h.path(p) orelse return;
        if (r.res != .def) return;
        if (use.kind == .glob) {
            for (h.table.names(r.res.def)) |key| {
                const b = h.home(r.res.def).table.winner(key) orelse continue;
                try self.excluded.put(a, .{ .module = module, .name = key.name, .target = b.def }, {});
            }
            return;
        }
        var name = h.column(r.res.def, .name);
        if (use.rename.unwrap()) |tok| {
            name = h.symbol(p, tok);
        } else if (use.prefix != .none) {
            const parts = t.list(t.as(.path, use.prefix).segments);
            if (parts.len != 0) {
                const last = h.symbol(p, t.token(parts[parts.len - 1]));
                if (last != h.table.self_kw) name = last;
            }
        }
        try self.excluded.put(a, .{ .module = module, .name = name, .target = r.res.def }, {});
    }
};

const Index = struct {
    names: Map(Symbol, Bucket) = .empty,
    traits: Map(Def, Bucket) = .empty,

    fn append(a: A, map: anytype, key: anytype, entry: Entry) !void {
        const slot = try map.getOrPut(a, key);
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        try slot.value_ptr.append(a, entry);
    }

    fn build(c: *const Crate, a: A) !Index {
        var index: Index = .{};
        var exports: Exports = .{};
        defer exports.checked.deinit(a);
        defer exports.excluded.deinit(a);
        var queue: Bucket = .empty;
        defer queue.deinit(a);
        const Seen = struct { module: Def, restriction: Def };
        var seen: Map(Seen, void) = .empty;
        defer seen.deinit(a);
        try queue.append(a, .root(c.table.root, "crate"));
        for (c.options.deps) |dep| try queue.append(a, .root(dep.crate.table.root, dep.name));
        if (c.table.macro_prelude) |lib| {
            if (mem.eql(u8, c.home(lib).options.name, "std")) try queue.append(a, .root(lib, "std"));
        }
        // Shortest routes first. A public alias may open a module reached
        // earlier through a private path. Cycles add no new visibility.
        var start: usize = 0;
        while (start < queue.items.len) {
            const end = queue.items.len;
            mem.sort(Entry, queue.items[start..end], {}, Entry.before);
            for (start..end) |i| {
                const parent = queue.items[i];
                const module = parent.item.def;
                const restriction = if (parent.vis == .public) Def.none else parent.vis.restricted;
                if ((try seen.getOrPut(a, .{ .module = module, .restriction = restriction })).found_existing) continue;
                const h = c.home(module);
                try exports.inspect(a, c, h);
                for (h.table.names(module)) |key| {
                    const b = h.table.winner(key) orelse continue;
                    if (b.problem != null or b.primitive != null or b.def.isMade()) continue;
                    if (module.owner() != c.options.id and b.vis != .public) continue;
                    if (key.name == .empty or key.name == c.table.underscore) continue;
                    if (mem.startsWith(u8, c.text(key.name), "_#")) continue;
                    if (h.procedural and key.ns != .macros) continue;
                    const kind = c.column(b.def, .kind);
                    if (kind == .impl) continue;
                    const target = if (kind == .constructor) c.column(b.def, .parent) else b.def;
                    if (exports.excluded.contains(.{ .module = module, .name = key.name, .target = target })) continue;
                    if (!c.canFind(b.def)) continue;
                    const vis = if (c.table.wider(parent.vis, b.vis))
                        b.vis
                    else if (c.table.wider(b.vis, parent.vis))
                        parent.vis
                    else
                        continue;
                    const entry: Entry = .{
                        .item = .{
                            .def = b.def,
                            .root = parent.item.root,
                            .path = try mem.concat(a, u8, &.{ parent.item.path, "::", c.text(key.name) }),
                        },
                        .vis = vis,
                        .ns = key.ns,
                    };
                    try append(a, &index.names, key.name, entry);
                    if (kind == .module) try queue.append(a, entry);
                    if (kind == .trait) try append(a, &index.traits, b.def, entry);
                }
            }
            start = end;
        }
        return index;
    }
};

pub const Cache = struct {
    pub const unsaved = .{ "lock", "index" };
    lock: @import("../../fast/sync.zig").Lock = .{},
    index: ?Index = null,

    fn get(cache: *Cache, c: *const Crate) !*const Index {
        // Any body worker can be the first to need a trait.
        cache.lock.lock();
        defer cache.lock.unlock();
        if (cache.index == null) cache.index = try Index.build(c, c.a);
        return &cache.index.?;
    }
};

pub fn eligible(c: *const Crate, item: Def) bool {
    const d = if (c.column(item, .kind) == .constructor) c.column(item, .parent) else item;
    if (c.unstable(d)) |feature| if (!c.enables(feature)) return false;
    const h = c.home(d);
    for (h.attrs(d)) |p| {
        const t = h.ast(p.buffer);
        if (t.tag(p.node) != .attr) continue;
        const attr = t.as(.attr, p.node);
        const path = t.list(t.as(.path, attr.path).segments);
        if (path.len != 1) continue;
        const word = h.text(h.symbol(p, t.token(path[0])));
        if (mem.eql(u8, word, "deprecated")) return false;
        if (!mem.eql(u8, word, "doc")) continue;
        const view = h.view(p.buffer);
        var i = @backingInt(attr.args.start);
        while (i < @backingInt(attr.args.end)) : (i += 1) {
            if (mem.eql(u8, view.word(i), "hidden")) return false;
        }
    }
    return true;
}

fn include(a: A, list: *ArrayList(Found), x: Found) !void {
    for (list.items) |*old| {
        if (old.def == x.def) {
            if (x.path.len < old.path.len or (x.path.len == old.path.len and Found.before({}, x, old.*))) old.* = x;
            return;
        }
    }
    try list.append(a, x);
}

pub fn candidates(c: *const Crate, scope: Def, name: Symbol, ns: defs.Namespace, prefix: bool, a: A) ![]const Found {
    const cache = c.discovery orelse return &.{};
    const index = try cache.get(c);
    const bucket = index.names.get(name) orelse return &.{};
    var result: ArrayList(Found) = .empty;
    for (bucket.items) |entry| {
        if (entry.ns != ns or !c.table.visible(entry.vis, scope)) continue;
        if (!prefix and c.column(entry.item.def, .kind) == .module) continue;
        try include(a, &result, entry.item);
    }
    mem.sort(Found, result.items, {}, Found.before);
    return result.items;
}

pub fn traits(c: *const Crate, parents: []const Def, scope: Def, a: A) ![]const Found {
    const cache = c.discovery orelse return &.{};
    const index = try cache.get(c);
    var result: ArrayList(Found) = .empty;
    for (parents) |parent| {
        const bucket = index.traits.get(parent) orelse continue;
        for (bucket.items) |entry| {
            if (c.table.visible(entry.vis, scope)) try include(a, &result, entry.item);
        }
    }
    mem.sort(Found, result.items, {}, Found.before);
    return result.items;
}

pub fn resolve(
    c: *Crate,
    scope: Def,
    seg: []const Symbol,
    ns: defs.Namespace,
    p: defs.Place,
    sort: ?imports.Sort,
) A.Error!?defs.Partial {
    if (seg.len == 0 or c.discovery == null or scope.owner() != c.options.id) return null;
    if (sort != null and c.table.problem(scope, ns, seg, .scope) != null) return null;
    const first = if (seg.len == 1) ns else defs.Namespace.types;
    if (seg.len > 1 and c.table.resolve(scope, first, seg[0..1], .scope) != null) return null;
    const all = try candidates(c, scope, seg[0], first, seg.len > 1, c.work);
    var matches: ArrayList(Str) = .empty;
    var selected: Found = undefined;
    for (all) |x| {
        if (sort) |want| {
            if (seg.len == 1) {
                const kind = c.home(x.def).table.sorts.get(x.def) orelse continue;
                if (kind != .both and kind != want) continue;
            }
        }
        selected = x;
        try matches.append(c.work, x.path);
    }
    // Keep the answer at the exact use site. The body digest also names the
    // definition, so changing the target behind an alias changes the read.
    const paths = if (matches.items.len == 1) selected.path else try mem.join(c.a, ", ", matches.items);
    try c.found_paths.put(c.a, p, paths);
    if (matches.items.len == 0) return null;
    if (matches.items.len > 1) {
        try c.issues.append(c.a, .{
            .place = p,
            .token = c.ast(p.buffer).token(p.node),
            .code = if (ns == .macros) .unresolved_macro else .unresolved_path,
            .choices = if (seg.len > 1) .prefix else switch (ns) {
                .types => .type_name,
                .values => .value,
                .macros => .macro,
            },
            .word = c.text(seg[0]),
            .text = try std.fmt.allocPrint(c.a, "`{s}` is ambiguous. Write one of {s}", .{ c.text(seg[0]), paths }),
        });
        return .{ .res = .err };
    }
    if (selected.root != c.table.root) try c.table.named.put(c.table.a, selected.root, {});
    const d = selected.def;
    if (seg.len > 1 and c.table.isModule(d)) {
        const answer = try c.table.afterFirst(scope, d, ns, seg);
        if (answer.binding) |b| return .{ .res = b.res(), .unresolved = answer.rest };
        const parts = try c.work.alloc(Str, seg.len);
        parts[0] = selected.path;
        for (parts[1..], seg[1..]) |*part, name| part.* = c.text(name);
        try c.fault(
            p,
            answer.problem orelse if (ns == .macros) .unresolved_macro else .unresolved_path,
            try mem.join(c.a, "::", parts),
        );
        return .{ .res = .err };
    }
    return .{ .res = .{ .def = d }, .unresolved = @intCast(seg.len - 1) };
}
