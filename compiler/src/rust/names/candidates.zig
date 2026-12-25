//! Paths visible to an import, shared by diagnostics and name resolution.
const std = @import("std");
const names = @import("crate.zig");
const ids = @import("../ids.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Def = ids.Def;
const mem = std.mem;

pub const Candidate = struct {
    def: Def,
    path: S,

    fn before(_: void, x: Candidate, y: Candidate) bool {
        return mem.order(u8, x.path, y.path) == .lt;
    }
};

/// Search settled bindings so re-exports from private modules count.
/// Visit a module once even in cycles of re-exports.
/// `from` is a module or block. Method queries return traits declaring the name,
/// leaving applicability to the type checker. The caller owns the arena.
pub fn find(a: A, c: *const names.Crate, from: Def, word: S, method: bool) ![]const Candidate {
    var queue: std.ArrayList(Candidate) = .empty;
    var seen: std.AutoHashMapUnmanaged(Def, void) = .empty;
    var out: std.ArrayList(Candidate) = .empty;
    try queue.append(a, .{ .path = "crate", .def = c.table.root });
    if (c.options.edition != .rust2015) {
        var it = c.table.externs.iterator();
        while (it.next()) |e| {
            try queue.append(a, .{
                .path = try mem.concat(a, u8, &.{ "::", c.text(e.key_ptr.*) }),
                .def = e.value_ptr.*,
            });
        }
    }
    const in_scope = c.traits.get(from) orelse &.{};
    var first: usize = 0;
    while (first < queue.items.len) {
        const end = queue.items.len;
        mem.sort(Candidate, queue.items[first..end], {}, Candidate.before);
        while (first < end) : (first += 1) {
            const parent = queue.items[first];
            if ((try seen.getOrPut(a, parent.def)).found_existing) continue;
            for (c.table.names(parent.def)) |key| {
                if (key.ns == .macros or key.name == .empty or key.name == c.table.underscore) continue;
                const d = c.table.importable(from, key) orelse continue;
                if (d == Def.none) continue;
                const kind = c.column(d, .kind);
                const descend = kind == .module or (!method and kind == .enum_);
                const name = c.text(key.name);
                // Anonymous trait imports have a synthetic alias.
                if (mem.startsWith(u8, name, "_#")) continue;
                const match = if (method)
                    kind == .trait and declares(c, d, word) and mem.indexOfScalar(Def, in_scope, d) == null
                else
                    mem.eql(u8, name, word);
                if (!match and !descend) continue;
                const path = try mem.concat(a, u8, &.{ parent.path, "::", name });
                if (descend) try queue.append(a, .{ .path = path, .def = d });
                if (match) {
                    try out.append(a, .{ .path = path, .def = if (kind == .constructor) c.column(d, .parent) else d });
                }
            }
        }
    }
    mem.sort(Candidate, out.items, {}, Candidate.before);
    seen.clearRetainingCapacity();
    var n: usize = 0;
    for (out.items) |x| {
        if ((try seen.getOrPut(a, x.def)).found_existing) continue;
        if (n != 0 and mem.eql(u8, x.path, out.items[n - 1].path)) continue;
        out.items[n] = x;
        n += 1;
    }
    return out.items[0..n];
}

fn declares(c: *const names.Crate, d: Def, word: S) bool {
    for (c.children(d)) |child| {
        if (c.column(child, .kind) == .assoc_fn and mem.eql(u8, word, c.text(c.column(child, .name)))) return true;
    }
    return false;
}
