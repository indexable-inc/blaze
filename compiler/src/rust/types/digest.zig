//! A 128-bit identity of a type, for `TypeId`. It is the same in every crate and every build that sees the type:
//! it hashes structure and names, because the numbers of terms, symbols, crates and definitions belong to one session.
const std = @import("std");
const dense = @import("../../store/dense.zig");
const ty = @import("ty.zig");
const ids = @import("../ids.zig");
const IdMap = @import("../map.zig").Map;
const Term = ty.Term;
const Def = ids.Def;
const Hash = std.crypto.hash.Blake3;
const Error = error{ OutOfMemory, TypeTooDeep, GapCrateIdentity };

/// Each term is hashed once, from its children's digests, so shared parts cost nothing extra.
/// `t` has its free lifetimes erased. `q` is the worker of an item query. `names` lives as long as `keep`.
pub fn of(a: std.mem.Allocator, keep: std.mem.Allocator, ts: ty.Types, q: anytype, names: *Names, t: Term) !u128 {
    try names.fill(a, keep, q.db.crates);
    var walk: Walk(@TypeOf(q)) = .{ .a = a, .keep = keep, .ts = ts, .q = q, .names = names };
    defer walk.known.deinit(a);
    return walk.term(t);
}

/// What names a definition outside this session: its crate, and the path to it.
pub const Names = struct {
    /// By crate number.
    crates: []const Crate = &.{},
    defs: IdMap(Def, u128) = .empty,
    /// Of a definition with earlier siblings of its kind and name, such as an impl or a closure: how many.
    repeats: IdMap(Def, u32) = .empty,
    /// Parents whose children `repeats` covers.
    counted: IdMap(Def, void) = .empty,

    fn fill(names: *Names, a: std.mem.Allocator, keep: std.mem.Allocator, all: anytype) !void {
        if (names.crates.len != all.len) names.crates = try crates(a, keep, all);
    }

    /// Whether two of the crates have one identity.
    pub fn clash(names: *Names, a: std.mem.Allocator, keep: std.mem.Allocator, all: anytype) !bool {
        try names.fill(a, keep, all);
        for (names.crates) |c| if (c.shared) return true;
        return false;
    }

    const Crate = struct {
        id: u128,
        /// Another source has the same identity, so two types could pass for one.
        shared: bool = false,
    };
};

/// A crate is its name, version, features and what it is built from. One package can be planned twice, for the
/// host and for the target: those two agree, and no program holds both.
fn crates(a: std.mem.Allocator, keep: std.mem.Allocator, all: anytype) ![]const Names.Crate {
    const known = try a.alloc(?u128, all.len);
    defer a.free(known);
    @memset(known, null);
    const out = try keep.alloc(Names.Crate, all.len);
    var first: std.AutoHashMapUnmanaged(u128, usize) = .empty;
    defer first.deinit(a);
    for (out, 0..) |*c, i| {
        c.* = .{ .id = try crate(a, all, known, i) };
        const old = try first.getOrPut(a, c.id);
        if (!old.found_existing) old.value_ptr.* = i else if (!std.mem.eql(u8, all[i].options.file, all[old.value_ptr.*].options.file)) {
            c.shared = true;
            out[old.value_ptr.*].shared = true;
        }
    }
    return out;
}

fn crate(a: std.mem.Allocator, all: anytype, known: []?u128, i: usize) error{OutOfMemory}!u128 {
    if (known[i]) |id| return id;
    const options = &all[i].options;
    var h: Hash = .init(.{});
    bytes(&h, options.name);
    const version = for (options.env) |v| {
        if (std.mem.eql(u8, v.key, "CARGO_PKG_VERSION")) break v.value;
    } else "";
    bytes(&h, version);
    const parts = try a.alloc(u128, @max(options.cfg.features.len, options.deps.len));
    defer a.free(parts);
    for (options.cfg.features, parts[0..options.cfg.features.len]) |feature, *part| {
        var one: Hash = .init(.{});
        bytes(&one, feature);
        part.* = finish(&one);
    }
    set(&h, parts[0..options.cfg.features.len]);
    // Crates depend on earlier ones only, so this ends.
    for (options.deps, parts[0..options.deps.len]) |dep, *part| part.* = try crate(a, all, known, @backingInt(dep.crate.options.id));
    set(&h, parts[0..options.deps.len]);
    known[i] = finish(&h);
    return known[i].?;
}

/// The order in which the parts were found does not count.
fn set(h: *Hash, parts: []u128) void {
    std.mem.sortUnstable(u128, parts, {}, std.sort.asc(u128));
    word(h, parts.len);
    for (parts) |part| wide(h, part);
}

fn finish(h: *Hash) u128 {
    var out: [16]u8 = undefined;
    h.final(&out);
    return std.mem.readInt(u128, &out, .little);
}

fn bytes(h: *Hash, text: []const u8) void {
    word(h, text.len);
    h.update(text);
}

fn wide(h: *Hash, n: u128) void {
    h.update(dense.one(&std.mem.nativeToLittle(u128, n)));
}

fn word(h: *Hash, n: u64) void {
    h.update(dense.one(&std.mem.nativeToLittle(u64, n)));
}

fn Walk(comptime Q: type) type {
    return struct {
        a: std.mem.Allocator,
        keep: std.mem.Allocator,
        ts: ty.Types,
        q: Q,
        names: *Names,
        known: IdMap(Term, u128) = .empty,
        depth: u32 = 0,

        const Self = @This();

        fn term(s: *Self, t: Term) Error!u128 {
            if (s.known.get(t)) |found| return found;
            if (s.depth == 512) return error.TypeTooDeep;
            s.depth += 1;
            defer s.depth -= 1;
            var h: Hash = .init(.{});
            const kind = s.ts.get(t);
            word(&h, @backingInt(std.meta.activeTag(kind)));
            switch (kind) {
                // The traits of an object stand in the order of their numbers in this session.
                .dynamic => |object| {
                    word(&h, object.regions);
                    const preds = s.ts.items(object.preds);
                    const parts = try s.a.alloc(u128, preds.len);
                    defer s.a.free(parts);
                    for (preds, parts) |pred, *part| part.* = try s.term(pred.term());
                    set(&h, parts);
                    try s.value(&h, object.region);
                },
                inline else => |payload| try s.value(&h, payload),
            }
            const digest = finish(&h);
            try s.known.put(s.a, t, digest);
            return digest;
        }

        fn value(s: *Self, h: *Hash, v: anytype) Error!void {
            const V = @TypeOf(v);
            if (V == Term) return wide(h, try s.term(v));
            if (V == ty.Arg) {
                word(h, @backingInt(v.sort));
                return s.value(h, v.term());
            }
            if (V == Def) return wide(h, try s.definition(v));
            if (V == ids.Symbol) return bytes(h, s.q.text(v));
            switch (@typeInfo(V)) {
                .pointer => {
                    word(h, v.len);
                    for (v) |x| try s.value(h, x);
                },
                .@"struct" => |info| if (info.layout == .@"packed") word(h, @as(info.backing_integer.?, @bitCast(v))) else inline for (comptime std.meta.fieldNames(V)) |name| try s.value(h, @field(v, name)),
                .@"enum" => word(h, @backingInt(v)),
                .int => word(h, v),
                .bool => word(h, @intFromBool(v)),
                else => comptime unreachable,
            }
        }

        fn definition(s: *Self, d: Def) Error!u128 {
            if (s.names.defs.get(d)) |known| return known;
            const parent = s.q.parent(d) orelse {
                const c = s.names.crates[d.crate];
                return if (c.shared) error.GapCrateIdentity else c.id;
            };
            const above = try s.definition(parent);
            if (!s.names.counted.contains(parent)) try s.count(parent);
            var h: Hash = .init(.{});
            wide(&h, above);
            word(&h, @backingInt(s.q.kind(d)));
            bytes(&h, s.q.text(s.q.name(d)));
            word(&h, s.names.repeats.get(d) orelse 0);
            const id = finish(&h);
            try s.names.defs.put(s.keep, d, id);
            return id;
        }

        fn count(s: *Self, parent: Def) !void {
            const Key = struct { kind: u32, name: ids.Symbol };
            var found: IdMap(Key, u32) = .empty;
            defer found.deinit(s.a);
            for (s.q.children(parent)) |child| {
                const entry = try found.getOrPutValue(s.a, .{ .kind = @backingInt(s.q.kind(child)), .name = s.q.name(child) }, 0);
                if (entry.value_ptr.* != 0) try s.names.repeats.put(s.keep, child, entry.value_ptr.*);
                entry.value_ptr.* += 1;
            }
            try s.names.counted.put(s.keep, parent, {});
        }
    };
}
