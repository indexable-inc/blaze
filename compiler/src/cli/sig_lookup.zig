//! A command has no enclosing module. Search local declarations for its
//! first name, then follow module bindings and the compiler's impl index.
const std = @import("std");
const ids = @import("../rust/ids.zig");
const Crate = @import("../rust/names/crate.zig").Crate;
const Worker = @import("../rust/session.zig").Database.Worker;
const Def = ids.Def;
const A = std.mem.Allocator;
const S = []const u8;
const mem = std.mem;
const Set = std.AutoArrayHashMapUnmanaged(Def, void);
pub const Paths = std.AutoHashMapUnmanaged(Def, S);

pub fn find(
    a: A,
    q: *Worker,
    roots: []const *const Crate,
    path: S,
    err_out: *std.Io.Writer,
    paths: *Paths,
) ![]const Def {
    var found: Set = .empty;
    for (roots) |c| {
        q.current = c.options.id;
        const search: Search = .{ .a = a, .q = q, .c = c, .paths = paths };
        if (mem.startsWith(u8, path, "<")) {
            const split = mem.find(u8, path, " as ") orelse break;
            const end = mem.find(u8, path, ">::") orelse break;
            if (end <= split + 4 or end + 3 == path.len) break;
            try search.qualified(&found, path[1..split], path[split + 4 .. end], try q.symbol(path[end + 3 ..]));
        } else if (mem.find(u8, path, " for ")) |split| {
            try search.qualified(&found, path[split + 5 ..], path[0..split], null);
        } else {
            for (try search.resolve(path)) |d| {
                const k = q.kind(d);
                const extra = c.options.edition == .blaze2027 and (k == .macro or k == .trait or k == .const_);
                if (extra or k == .fn_ or k == .assoc_fn or k == .type_alias or nominal(q, d)) try found.put(a, d, {});
            }
        }
    }
    if (found.count() == 0) try err_out.print("unknown item '{s}'\n", .{path});
    return found.keys();
}

fn nominal(q: *Worker, d: Def) bool {
    const k = q.kind(d);
    return k == .struct_ or k == .enum_ or k == .union_;
}

const Search = struct {
    a: A,
    q: *Worker,
    c: *const Crate,
    paths: *Paths,

    fn resolve(s: Search, path: S) ![]const Def {
        const root = s.c.rootModule() orelse return &.{};
        var parts = mem.splitSequence(u8, path, "::");
        const first = parts.first();
        if (first.len == 0) return &.{};
        const name = try s.q.symbol(first);
        var current: Set = .empty;
        if (s.c.options.edition != .blaze2027) {
            try s.module(&current, root, name, true);
            try s.declarations(&current, name);
        }
        if (mem.eql(u8, first, "crate") or mem.eql(u8, first, s.c.options.name)) try current.put(s.a, root, {});
        for (s.c.options.libraries) |lib| {
            if (mem.eql(u8, first, lib.options.name)) try current.put(s.a, lib.rootModule() orelse continue, {});
        }
        if (s.c.options.edition == .blaze2027 and current.count() == 0) {
            const prefix = path.len != first.len;
            for ([_]@import("../rust/names/defs.zig").Namespace{ .types, .values, .macros }) |ns| {
                if (ns == .types or !prefix) {
                    if (s.c.candidate(root, name, ns)) |binding| {
                        if (binding == .def) try current.put(s.a, binding.def, {});
                    } else for (try s.c.candidates(root, name, ns, prefix, s.a)) |hit| {
                        try current.put(s.a, hit.def, {});
                        try s.remember(hit.def, hit.path);
                    }
                }
            }
            // sig can also inspect private declarations outside root scope.
            if (current.count() == 0) try s.declarations(&current, name);
        }
        while (parts.next()) |word| {
            if (word.len == 0) return &.{};
            const sym = try s.q.symbol(word);
            var next: Set = .empty;
            for (current.keys()) |d| {
                const before = next.count();
                if (s.q.kind(d) == .module) {
                    try s.module(&next, d, sym, false);
                } else if (s.q.kind(d) == .trait) {
                    for (s.q.children(d)) |item| if (s.q.name(item) == sym) try next.put(s.a, item, {});
                } else if (nominal(s.q, d)) {
                    for (s.q.inherentItems(.{ .def = d }, sym)) |item| {
                        if (item.owner() == d.owner() or s.c.sees(item.owner())) try next.put(s.a, item, {});
                    }
                    for (s.q.traitsWithMember(sym)) |tr| try s.methods(&next, d, tr, sym);
                }
                if (s.paths.get(d)) |head| {
                    const full = try std.fmt.allocPrint(s.a, "{s}::{s}", .{ head, word });
                    for (next.keys()[before..]) |item| try s.remember(item, full);
                }
            }
            current = next;
        }
        return current.keys();
    }

    fn remember(s: Search, d: Def, path: S) !void {
        const entry = try s.paths.getOrPut(s.a, d);
        if (!entry.found_existing or mem.lessThan(u8, path, entry.value_ptr.*)) entry.value_ptr.* = path;
    }

    fn declarations(s: Search, to: *Set, name: ids.Symbol) !void {
        for (s.c.rows.items(.name), 0..) |sym, i| {
            if (sym == name) try to.put(s.a, try Def.init(s.c.options.id, @intCast(i)), {});
        }
    }

    fn module(s: Search, to: *Set, d: Def, name: ids.Symbol, lexical: bool) !void {
        const home = s.q.db.crates.unkept[d.crate];
        for ([_]@import("../rust/names/defs.zig").Namespace{ .types, .values, .macros }) |ns| {
            if (ns == .macros and s.c.options.edition != .blaze2027) continue;
            const binding = if (lexical)
                home.table.resolve(d, ns, &.{name}, .scope)
            else
                home.table.fromRoot(d, d, ns, &.{ home.table.crate_kw, name });
            if (binding) |b| if (b.unresolved == 0 and b.res == .def) try to.put(s.a, b.res.def, {});
        }
    }

    fn qualified(s: Search, to: *Set, ty: S, trait: S, method: ?ids.Symbol) !void {
        const types = try s.resolve(ty);
        const traits = try s.resolve(trait);
        for (types) |d| {
            if (!nominal(s.q, d)) continue;
            for (traits) |tr| if (s.q.kind(tr) == .trait) try s.methods(to, d, tr, method);
        }
    }

    fn methods(s: Search, to: *Set, d: Def, tr: Def, name: ?ids.Symbol) !void {
        var it = s.q.implsOf(s.c.options.id, tr, .{ .def = d });
        // Only declarations on this type. The second bucket holds blanket impls.
        it.later = .{};
        while (it.next()) |impl| {
            const info = try s.q.impl(impl);
            for (s.q.children(tr)) |item| {
                if (s.q.kind(item) != .assoc_fn or (name != null and s.q.name(item) != name.?)) continue;
                try to.put(s.a, info.provides(s.q, item) orelse item, {});
            }
        }
    }
};
