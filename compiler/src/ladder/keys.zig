//! A name for each item that stays the same from one compiler to the next.
const std = @import("std");
const rust = @import("../rust/mod.zig");
const ledger = @import("ledger.zig");
const bodies = @import("bodies.zig");
const Def = rust.ids.Def;
const Crate = rust.names.Crate;
const Rung = @import("mod.zig").Rung;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const Fault = rust.items.Fault;
const hash = std.hash.Wyhash.hash;
const heap = std.heap;
const mem = std.mem;

/// A refusal whose cause we lost. The plan lists the crates that have one.
pub const unexplained = "uses a refused item";

/// What one unit cost on one rung.
pub const Spent = struct { def: Def, rung: Rung, instructions: u64, n: u32 = 1 };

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
        var scratch = heap.ArenaAllocator.init(heap.smp_allocator);
        defer scratch.deinit();
        var header = heap.ArenaAllocator.init(heap.smp_allocator);
        defer header.deinit();
        var twins: std.AutoHashMapUnmanaged(u64, u32) = .empty;
        try twins.ensureTotalCapacity(scratch.allocator(), @intCast(c.rows.len));
        for (c.rows.items(.kind), c.rows.items(.parent), c.rows.items(.name), out, 0..) |kind, parent, name, *key, i| {
            const above = if (parent == Def.none) hash(0, c.options.name) else out[parent.index];
            const text = if (kind == .impl)
                try implHeader(header.allocator(), c, c.rows.get(i).place)
            else
                c.text(name);
            var h = hash(hash(above, @tagName(kind)), text);
            _ = header.reset(.retain_capacity);
            // Items under one name, such as the closures of one function, are told apart by their order.
            const twin = twins.getOrPutAssumeCapacity(h);
            if (!twin.found_existing) twin.value_ptr.* = 0 else {
                twin.value_ptr.* += 1;
                h = hash(h, mem.asBytes(twin.value_ptr));
            }
            key.* = h;
        }
        k.made[crate] = out;
    }

    pub const At = struct { place: rust.defs.Place, token: ?u32 = null };

    /// The words of an item's own row. Everything that waits for the item repeats them, so that the plan
    /// counts one cause.
    pub fn cause(k: *const Keys, a: A, f: Fault) !S {
        const c = k.crates[f.def.crate];
        const item = c.row(f.def);
        const node = c.ast(item.place.buffer).get(item.place.node);
        return std.fmt.allocPrint(a, "{s} ({t}/{t})", .{
            c.options.symbols.get(f.reason),
            item.kind,
            std.meta.activeTag(node),
        });
    }

    /// What a row says whose item uses one that was refused before. Names have their own rows, in this
    /// crate and for each one it needs.
    pub fn waits(k: *const Keys, a: A, why: ?Fault) !S {
        const f = why orelse return unexplained;
        if (f.state == .blocked) return a.dupe(u8, k.crates[f.def.crate].options.symbols.get(f.reason));
        return std.fmt.allocPrint(a, "blocked by items: {s}", .{try k.cause(a, f)});
    }

    /// `at` is where the reason applies; without it, the item itself.
    pub fn row(k: *Keys, a: A, d: Def, rung: Rung, mark: ledger.Mark, reason: S, at: ?At) !ledger.Row {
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
            .detail = try a.dupe(u8, head(x.text, 120)),
        };
    }

    /// At most `n` bytes, and no part of a character.
    fn head(text: S, n: usize) S {
        var end = @min(text.len, n);
        while (end != 0 and end < text.len and text[end] & 0xc0 == 0x80) end -= 1;
        return text[0..end];
    }

    /// The dearest of `spent`, whose units of one function on one rung are one.
    pub fn dearest(k: *Keys, a: A, scratch: A, out: *std.ArrayList(ledger.Cost), spent: []const Spent) !void {
        const Unit = struct { def: Def, rung: Rung };
        var sums: std.AutoArrayHashMapUnmanaged(Unit, struct { instructions: u64 = 0, n: u32 = 0 }) = .empty;
        defer sums.deinit(scratch);
        for (spent) |s| {
            // Glue and shims belong to no crate. 0: this system has no counter.
            if (s.instructions == 0 or s.def.crate >= k.crates.len) continue;
            const slot = try sums.getOrPut(scratch, .{ .def = s.def, .rung = s.rung });
            if (!slot.found_existing) slot.value_ptr.* = .{};
            slot.value_ptr.instructions += s.instructions;
            slot.value_ptr.n += s.n;
        }
        // The map's own sort inserts one by one, which is quadratic: 20 s for 100,000 functions.
        const order = try scratch.alloc(u32, sums.count());
        defer scratch.free(order);
        for (order, 0..) |*x, i| x.* = @intCast(i);
        mem.sortUnstable(u32, order, sums.values(), struct {
            fn before(values: @TypeOf(sums.values()), x: u32, y: u32) bool {
                return if (values[x].instructions != values[y].instructions)
                    values[x].instructions > values[y].instructions
                else
                    x < y;
            }
        }.before);
        for (order[0..@min(ledger.Cost.kept, order.len)]) |i| {
            const unit, const sum = .{ sums.keys()[i], sums.values()[i] };
            const at = try bodies.excerpt(
                k.crates[unit.def.crate],
                k.crates[unit.def.crate].row(unit.def).place,
                null,
                .{},
            );
            try out.append(a, .{
                .rung = unit.rung,
                .path = try k.path(a, unit.def),
                .file = try a.dupe(u8, at.path),
                .line = at.line,
                .instructions = sum.instructions,
                .n = sum.n,
            });
        }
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
            return w.print("<{s}>", .{text[0 .. mem.indexOf(u8, text, " where ") orelse text.len]});
        }
        const name = c.text(item.name);
        if (name.len != 0) try w.writeAll(name) else try w.print("{{{t}}}", .{item.kind});
    }
};

fn implHeader(a: A, c: *const Crate, place: rust.defs.Place) !S {
    const view = c.view(place.buffer);
    const start = @backingInt(c.ast(place.buffer).token(place.node));
    const end = mem.indexOfScalarPos(rust.tokens.Tag, view.tokens.tags, start, .l_brace) orelse start + 1;
    return @import("../rust/names/builtin.zig").stringify(a, view, start, @intCast(end));
}
