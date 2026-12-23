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

pub const Found = struct {
    def: Def,
    path: Str,
    root: Def,

    fn before(_: void, x: Found, y: Found) bool {
        return std.mem.lessThan(u8, x.path, y.path);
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
const Bucket = std.ArrayList(Entry);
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
        var queue: Bucket = .empty;
        defer queue.deinit(a);
        const Seen = struct { module: Def, restriction: Def };
        var seen: Map(Seen, void) = .empty;
        defer seen.deinit(a);
        try queue.append(a, .root(c.table.root, "crate"));
        for (c.options.deps) |dep| try queue.append(a, .root(dep.crate.table.root, dep.name));
        if (c.table.macro_prelude) |lib| {
            if (std.mem.eql(u8, c.home(lib).options.name, "std")) try queue.append(a, .root(lib, "std"));
        }
        // Shortest routes first. A public alias may open a module reached
        // earlier through a private path. Cycles add no new visibility.
        var start: usize = 0;
        while (start < queue.items.len) {
            const end = queue.items.len;
            std.mem.sort(Entry, queue.items[start..end], {}, Entry.before);
            for (start..end) |i| {
                const parent = queue.items[i];
                const module = parent.item.def;
                const restriction = if (parent.vis == .public) Def.none else parent.vis.restricted;
                if ((try seen.getOrPut(a, .{ .module = module, .restriction = restriction })).found_existing) continue;
                const h = c.home(module);
                for (h.table.names(module)) |key| {
                    const b = h.table.winner(key) orelse continue;
                    if (b.problem != null or b.primitive != null or b.def.isMade()) continue;
                    if (module.owner() != c.options.id and b.vis != .public) continue;
                    if (key.name == .empty or key.name == c.table.underscore) continue;
                    if (!c.canFind(b.def)) continue;
                    const vis = if (c.table.wider(parent.vis, b.vis)) b.vis else if (c.table.wider(b.vis, parent.vis)) parent.vis else continue;
                    const entry: Entry = .{
                        .item = .{ .def = b.def, .root = parent.item.root, .path = try std.mem.concat(a, u8, &.{ parent.item.path, "::", c.text(key.name) }) },
                        .vis = vis,
                        .ns = key.ns,
                    };
                    try append(a, &index.names, key.name, entry);
                    const kind = c.column(b.def, .kind);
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
        if (std.mem.eql(u8, word, "deprecated")) return false;
        if (!std.mem.eql(u8, word, "doc")) continue;
        const view = h.view(p.buffer);
        var i = @backingInt(attr.args.start);
        while (i < @backingInt(attr.args.end)) : (i += 1) {
            if (std.mem.eql(u8, view.word(i), "hidden")) return false;
        }
    }
    return true;
}

fn include(a: A, list: *std.ArrayList(Found), x: Found) !void {
    for (list.items) |*old| if (old.def == x.def) {
        if (x.path.len < old.path.len or (x.path.len == old.path.len and Found.before({}, x, old.*))) old.* = x;
        return;
    };
    try list.append(a, x);
}

pub fn candidates(c: *const Crate, scope: Def, name: Symbol, ns: defs.Namespace, prefix: bool, a: A) ![]const Found {
    const cache = c.discovery orelse return &.{};
    const index = try cache.get(c);
    const bucket = index.names.get(name) orelse return &.{};
    var result: std.ArrayList(Found) = .empty;
    for (bucket.items) |entry| {
        if (entry.ns != ns or !c.table.visible(entry.vis, scope)) continue;
        if (!prefix and c.column(entry.item.def, .kind) == .module) continue;
        try include(a, &result, entry.item);
    }
    std.mem.sort(Found, result.items, {}, Found.before);
    return result.items;
}

pub fn traits(c: *const Crate, parents: []const Def, scope: Def, a: A) ![]const Found {
    const cache = c.discovery orelse return &.{};
    const index = try cache.get(c);
    var result: std.ArrayList(Found) = .empty;
    for (parents) |parent| {
        const bucket = index.traits.get(parent) orelse continue;
        for (bucket.items) |entry| {
            if (c.table.visible(entry.vis, scope)) try include(a, &result, entry.item);
        }
    }
    std.mem.sort(Found, result.items, {}, Found.before);
    return result.items;
}

pub fn resolve(c: *Crate, scope: Def, seg: []const Symbol, ns: defs.Namespace, p: defs.Place, sort: ?imports.Sort) A.Error!?defs.Partial {
    if (seg.len == 0 or c.discovery == null or scope.owner() != c.options.id) return null;
    const first = if (seg.len == 1) ns else defs.Namespace.types;
    if (seg.len > 1 and c.table.resolve(scope, first, seg[0..1], .scope) != null) return null;
    const all = try candidates(c, scope, seg[0], first, seg.len > 1, c.work);
    var matches: std.ArrayList(Str) = .empty;
    var selected: Found = undefined;
    for (all) |x| {
        if (sort) |want| if (seg.len == 1) {
            const kind = c.home(x.def).table.sorts.get(x.def) orelse continue;
            if (kind != .both and kind != want) continue;
        };
        selected = x;
        try matches.append(c.work, x.path);
    }
    if (matches.items.len == 0) return null;
    if (matches.items.len > 1) {
        const paths = try std.mem.join(c.work, ", ", matches.items);
        try c.issues.append(c.a, .{
            .place = p,
            .token = c.ast(p.buffer).token(p.node),
            .code = if (ns == .macros) .unresolved_macro else .unresolved_path,
            .choices = if (seg.len > 1) .prefix else switch (ns) {
                .types => .type_name,
                .values => .value,
                .macros => .macro,
            },
            .text = try std.fmt.allocPrint(c.a, "`{s}` is ambiguous. Write one of {s}", .{ c.text(seg[0]), paths }),
        });
        return .{ .res = .err };
    }
    if (selected.root != c.table.root) try c.table.named.put(c.table.a, selected.root, {});
    try c.found_paths.put(c.a, p, selected.path);
    const d = selected.def;
    if (seg.len > 1 and c.table.isModule(d)) {
        const answer = try c.table.afterFirst(scope, d, ns, seg);
        if (answer.binding) |b| return .{ .res = b.res(), .unresolved = answer.rest };
        const parts = try c.work.alloc(Str, seg.len);
        parts[0] = selected.path;
        for (parts[1..], seg[1..]) |*part, name| part.* = c.text(name);
        try c.fault(p, answer.problem orelse if (ns == .macros) .unresolved_macro else .unresolved_path, try std.mem.join(c.a, "::", parts));
        return .{ .res = .err };
    }
    return .{ .res = .{ .def = d }, .unresolved = @intCast(seg.len - 1) };
}
