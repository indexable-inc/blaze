//! A name for each item that stays the same from one compiler to the next.
const std = @import("std");
const rust = @import("../rust/mod.zig");
const ledger = @import("ledger.zig");
const bodies = @import("bodies.zig");
const Def = rust.ids.Def;
const Crate = rust.names.Crate;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const hash = std.hash.Wyhash.hash;

/// The keys of a session's items: kind, name and parent, never a number that depends on other items.
pub const Keys = struct {
    a: A,
    crates: []const *const Crate,
    made: []?[]const u64,

    /// `known`: keys of the first crates, which many sessions share.
    pub fn init(a: A, crates: []const *const Crate, known: []const ?[]const u64) !Keys {
        const made = try a.alloc(?[]const u64, crates.len);
        @memset(made, null);
        @memcpy(made[0..known.len], known);
        return .{ .a = a, .crates = crates, .made = made };
    }

    pub fn get(k: *const Keys, d: Def) u64 {
        return k.made[d.crate].?[d.index];
    }

    /// The first question about a crate names all its items.
    pub fn of(k: *Keys, d: Def) !u64 {
        try k.make(d.crate);
        return k.get(d);
    }

    pub fn make(k: *Keys, crate: usize) !void {
        if (k.made[crate] != null) return;
        const c = k.crates[crate];
        const out = try k.a.alloc(u64, c.rows.len);
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        var header = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer header.deinit();
        var twins: std.AutoHashMapUnmanaged(u64, u32) = .empty;
        try twins.ensureTotalCapacity(scratch.allocator(), @intCast(c.rows.len));
        for (c.rows.items(.kind), c.rows.items(.parent), c.rows.items(.name), out, 0..) |kind, parent, name, *key, i| {
            const above = if (parent == Def.none) hash(0, c.options.name) else out[parent.index];
            const text = if (kind == .impl) try implHeader(header.allocator(), c, c.rows.get(i).place) else c.text(name);
            var h = hash(hash(above, @tagName(kind)), text);
            _ = header.reset(.retain_capacity);
            // Items under one name, such as the closures of one function, are told apart by their order.
            const twin = twins.getOrPutAssumeCapacity(h);
            if (!twin.found_existing) twin.value_ptr.* = 0 else {
                twin.value_ptr.* += 1;
                h = hash(h, std.mem.asBytes(twin.value_ptr));
            }
            key.* = h;
        }
        k.made[crate] = out;
    }

    pub const At = struct { place: rust.defs.Place, token: ?u32 = null };

    /// `at` is where the reason applies; without it, the item itself.
    pub fn row(k: *Keys, a: A, d: Def, rung: @import("mod.zig").Rung, mark: ledger.Mark, reason: S, at: ?At) !ledger.Row {
        const c = k.crates[d.crate];
        const site: At = at orelse .{ .place = c.row(d).place };
        const x = try bodies.excerpt(c, site.place, site.token, .{});
        return .{
            .key = try k.of(d),
            .rung = rung,
            .mark = mark,
            .path = try k.path(a, d),
            .reason = try a.dupe(u8, reason),
            .file = try a.dupe(u8, x.path),
            .line = x.line,
            .detail = try a.dupe(u8, x.text[0..@min(x.text.len, 120)]),
        };
    }

    pub fn path(k: *const Keys, a: A, d: Def) !S {
        var out = Io.Writer.Allocating.init(a);
        k.write(a, &out.writer, d) catch return error.OutOfMemory;
        return out.written();
    }

    fn write(k: *const Keys, a: A, w: *Io.Writer, d: Def) !void {
        const c = k.crates[d.crate];
        const item = c.row(d);
        if (item.parent == Def.none) return w.writeAll(c.options.name);
        try k.write(a, w, item.parent);
        try w.writeAll("::");
        if (item.kind == .impl) {
            const text = try implHeader(a, c, item.place);
            return w.print("<{s}>", .{text[0 .. std.mem.indexOf(u8, text, " where ") orelse text.len]});
        }
        const name = c.text(item.name);
        if (name.len != 0) try w.writeAll(name) else try w.print("{{{t}}}", .{item.kind});
    }
};

fn implHeader(a: A, c: *const Crate, place: rust.defs.Place) !S {
    const view = c.view(place.buffer);
    const start = @backingInt(c.ast(place.buffer).token(place.node));
    const end = std.mem.indexOfScalarPos(rust.tokens.Tag, view.tokens.tags, start, .l_brace) orelse start + 1;
    return @import("../rust/names/builtin.zig").stringify(a, view, start, @intCast(end));
}
