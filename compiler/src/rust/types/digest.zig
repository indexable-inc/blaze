//! A 128-bit identity of a type, for `TypeId`. It is the same in every crate and every build that sees the type:
//! it hashes structure and names, because the numbers of terms, symbols, crates and definitions belong to one session.
const std = @import("std");
const dense = @import("../../store/dense.zig");
const ty = @import("ty.zig");
const ids = @import("../ids.zig");
const IdMap = @import("../map.zig").Map;
const Term = ty.Term;
const Def = ids.Def;
const mem = std.mem;
const Allocator = std.mem.Allocator;
const Error = error{ OutOfMemory, TypeTooDeep, GapCrateIdentity };

/// Each term is hashed once, from its children's digests, so shared parts cost nothing extra.
/// `t` has its free lifetimes erased. `q` is the worker of an item query. `names` lives as long as `keep`.
pub fn of(a: Allocator, keep: Allocator, ts: ty.Types, q: anytype, names: *Names, t: Term) !u128 {
    try names.fill(a, keep, q.db.crates.inReuseKey());
    var walk: Walk(Strong, Session(@TypeOf(q))) = .{
        .a = a,
        .ts = ts,
        .text = q.db.symbols,
        .names = .{ .a = a, .keep = keep, .q = q, .names = names },
    };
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

    fn fill(names: *Names, a: Allocator, keep: Allocator, all: anytype) !void {
        if (names.crates.len != all.len) names.crates = try crates(a, keep, all);
    }

    /// Whether two of the crates have one identity.
    pub fn clash(names: *Names, a: Allocator, keep: Allocator, all: anytype) !bool {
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

/// A crate is its package, name, version, features, what it is built from and whether it was published: every build
/// script has one name. One package can be planned twice, for the host and for the target: those two agree, and no
/// program holds both.
fn crates(a: Allocator, keep: Allocator, all: anytype) ![]const Names.Crate {
    const known = try a.alloc(?u128, all.len);
    defer a.free(known);
    @memset(known, null);
    const out = try keep.alloc(Names.Crate, all.len);
    var first: std.AutoHashMapUnmanaged(u128, usize) = .empty;
    defer first.deinit(a);
    for (out, 0..) |*c, i| {
        c.* = .{ .id = try crate(a, all, known, i) };
        const old = try first.getOrPut(a, c.id);
        if (!old.found_existing) {
            old.value_ptr.* = i;
        } else if (!mem.eql(u8, all[i].options.file, all[old.value_ptr.*].options.file)) {
            c.shared = true;
            out[old.value_ptr.*].shared = true;
        }
    }
    return out;
}

fn crate(a: Allocator, all: anytype, known: []?u128, i: usize) error{OutOfMemory}!u128 {
    if (known[i]) |id| return id;
    const options = &all[i].options;
    var h: Strong = .{};
    h.bytes(options.name);
    h.bytes(options.package_name);
    h.bytes(options.package_version);
    h.word(@intFromBool(options.published));
    const parts = try a.alloc(u128, @max(options.features.len, options.deps.len));
    defer a.free(parts);
    for (options.features, parts[0..options.features.len]) |feature, *part| {
        var one: Strong = .{};
        one.bytes(feature);
        part.* = one.end();
    }
    set(&h, parts[0..options.features.len]);
    // Crates depend on earlier ones only, so this ends.
    for (options.deps, parts[0..options.deps.len]) |dep, *part| {
        part.* = try crate(a, all, known, @backingInt(dep.crate.options.id));
    }
    set(&h, parts[0..options.deps.len]);
    known[i] = h.end();
    return known[i].?;
}

test "rust.types two crates have one identity only when nothing but their source differs" {
    const Fake = struct {
        const Options = struct {
            name: []const u8,
            file: []const u8,
            package_name: []const u8,
            package_version: []const u8,
            features: []const []const u8 = &.{},
            deps: []const struct { crate: *const @import("../names/crate.zig").Crate } = &.{},
            published: bool = true,
        };
        options: Options,

        fn of(package: []const u8, version: []const u8, file: []const u8) @This() {
            return .{ .options = .{
                .name = "build_script_build",
                .file = file,
                .package_name = package,
                .package_version = version,
            } };
        }
    };
    const t = std.testing;
    inline for (.{
        // Reduced from rustversion 1.0.23 and zmij 1.0.23. One such pair stopped all sharing in a program with both.
        .{ false, .{ "zmij", "1.0.23", "/zmij/build.rs" } },
        .{ false, .{ "rustversion", "1.0.22", "/older/build.rs" } },
        .{ false, .{ "rustversion", "1.0.23", "/rustversion/build.rs" } },
        .{ true, .{ "rustversion", "1.0.23", "/fork/build.rs" } },
    }) |row| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        var names: Names = .{};
        const all = [_]Fake{
            comptime Fake.of("rustversion", "1.0.23", "/rustversion/build.rs"),
            comptime @call(.auto, Fake.of, row[1]),
        };
        try t.expectEqual(row[0], try names.clash(arena.allocator(), arena.allocator(), &all));
    }
}

/// The order in which the parts were found does not count.
fn set(h: anytype, parts: []u128) void {
    mem.sortUnstable(u128, parts, {}, std.sort.asc(u128));
    h.word(parts.len);
    for (parts) |part| h.wide(part);
}

/// For what a program can see.
const Strong = struct {
    hash: std.crypto.hash.Blake3 = .init(.{}),

    fn word(h: *Strong, n: u64) void {
        h.hash.update(dense.one(&mem.nativeToLittle(u64, n)));
    }

    fn wide(h: *Strong, n: u128) void {
        h.hash.update(dense.one(&mem.nativeToLittle(u128, n)));
    }

    fn bytes(h: *Strong, text: []const u8) void {
        h.word(text.len);
        h.hash.update(text);
    }

    fn end(h: *Strong) u128 {
        var out: [16]u8 = undefined;
        h.hash.final(&out);
        return mem.readInt(u128, &out, .little);
    }
};

/// Several times faster, for what only one machine compares with itself.
pub const Quick = struct {
    const Hash = std.crypto.auth.siphash.SipHash128(1, 3);
    hash: Hash = .init(&@as([16]u8, @splat(0x5b))),
    held: [32]u64 = undefined,
    len: usize = 0,

    pub fn word(h: *Quick, x: u64) void {
        if (h.len == h.held.len) h.flush();
        h.held[h.len] = x;
        h.len += 1;
    }

    pub fn wide(h: *Quick, x: u128) void {
        h.word(@truncate(x));
        h.word(@truncate(x >> 64));
    }

    pub fn bytes(h: *Quick, text: []const u8) void {
        h.word(text.len);
        var rest = text;
        while (rest.len >= 8) : (rest = rest[8..]) h.word(mem.readInt(u64, rest[0..8], .little));
        if (rest.len == 0) return;
        var last: [8]u8 = @splat(0);
        @memcpy(last[0..rest.len], rest);
        h.word(mem.readInt(u64, &last, .little));
    }

    fn flush(h: *Quick) void {
        h.hash.update(mem.sliceAsBytes(h.held[0..h.len]));
        h.len = 0;
    }

    /// Never zero, which stands for nothing at all.
    pub fn end(h: *Quick) u128 {
        h.flush();
        var out: [16]u8 = undefined;
        h.hash.final(&out);
        return @max(1, mem.readInt(u128, &out, .little));
    }
};

/// Digests of terms, and of whatever holds them. `H` is a hash of this file. `N` names a definition, by `definition`.
pub fn Walk(comptime H: type, comptime N: type) type {
    return struct {
        a: Allocator,
        ts: ty.Types,
        text: *const @import("../symbols.zig").Symbols,
        names: N,
        known: IdMap(Term, u128) = .empty,
        depth: u32 = 0,

        const Self = @This();

        pub fn term(s: *Self, t: Term) Error!u128 {
            if (s.known.get(t)) |found| return found;
            if (s.depth == 512) return error.TypeTooDeep;
            s.depth += 1;
            defer s.depth -= 1;
            var h: H = .{};
            const kind = s.ts.get(t);
            h.word(@backingInt(std.meta.activeTag(kind)));
            switch (kind) {
                // The traits of an object stand in the order of their numbers in this session.
                .dynamic => |object| {
                    h.word(object.regions);
                    const preds = s.ts.items(object.preds);
                    const parts = try s.a.alloc(u128, preds.len);
                    defer s.a.free(parts);
                    for (preds, parts) |pred, *part| part.* = try s.term(pred.term());
                    set(&h, parts);
                    try s.value(&h, object.region);
                },
                inline else => |payload| try s.value(&h, payload),
            }
            const digest = h.end();
            try s.known.put(s.a, t, digest);
            return digest;
        }

        pub fn value(s: *Self, h: *H, v: anytype) Error!void {
            const V = @TypeOf(v);
            if (V == Term) return h.wide(try s.term(v));
            if (V == ty.Arg) {
                h.word(@backingInt(v.sort));
                return s.value(h, v.term());
            }
            if (V == Def) return h.wide(try s.names.definition(v));
            if (V == ids.Symbol) return h.bytes(s.text.get(v));
            switch (@typeInfo(V)) {
                .pointer => |info| {
                    if (info.size == .one) return s.value(h, v.*);
                    if (info.child == u8) return h.bytes(v);
                    h.word(v.len);
                    for (v) |x| try s.value(h, x);
                },
                .optional => {
                    h.word(@intFromBool(v != null));
                    if (v) |x| try s.value(h, x);
                },
                .@"union" => {
                    h.word(@backingInt(std.meta.activeTag(v)));
                    switch (v) {
                        inline else => |x| try s.value(h, x),
                    }
                },
                .@"struct" => |info| if (info.layout == .@"packed")
                    h.word(@as(info.backing_integer.?, @bitCast(v)))
                else inline for (comptime std.meta.fieldNames(V)) |name|
                    try s.value(h, @field(v, name)),
                .@"enum" => h.word(@backingInt(v)),
                .int => h.word(v),
                .bool => h.word(@intFromBool(v)),
                .void => {},
                else => comptime unreachable,
            }
        }
    };
}

/// Names that hold in every build, by `Names`.
fn Session(comptime Q: type) type {
    return struct {
        a: Allocator,
        keep: Allocator,
        q: Q,
        names: *Names,

        const Self = @This();

        fn recordAncestors(q: Q, d: Def) void {
            if (comptime !@hasDecl(@typeInfo(Q).pointer.child, "read")) return;
            var at = d;
            while (true) {
                q.read(at, .shell);
                const parent = q.parent(at) orelse return;
                q.read(parent, .children);
                at = parent;
            }
        }

        pub fn definition(s: Self, d: Def) Error!u128 {
            if (s.names.defs.get(d)) |known| {
                recordAncestors(s.q, d);
                return known;
            }
            if (comptime @hasDecl(@typeInfo(Q).pointer.child, "read")) s.q.read(d, .shell);
            const parent = s.q.parent(d) orelse {
                const c = s.names.crates[d.crate];
                return if (c.shared) error.GapCrateIdentity else c.id;
            };
            if (comptime @hasDecl(@typeInfo(Q).pointer.child, "read")) s.q.read(parent, .children);
            const above = try s.definition(parent);
            if (!s.names.counted.contains(parent)) try s.count(parent);
            var h: Strong = .{};
            h.wide(above);
            h.word(@backingInt(s.q.kind(d)));
            h.bytes(s.q.text(s.q.name(d)));
            h.word(s.names.repeats.get(d) orelse 0);
            const id = h.end();
            try s.names.defs.put(s.keep, d, id);
            return id;
        }

        fn count(s: Self, parent: Def) !void {
            const Key = struct { kind: u32, name: ids.Symbol };
            var found: IdMap(Key, u32) = .empty;
            defer found.deinit(s.a);
            for (s.q.children(parent)) |child| {
                const entry = try found.getOrPutValue(
                    s.a,
                    .{ .kind = @backingInt(s.q.kind(child)), .name = s.q.name(child) },
                    0,
                );
                if (entry.value_ptr.* != 0) try s.names.repeats.put(s.keep, child, entry.value_ptr.*);
                entry.value_ptr.* += 1;
            }
            try s.names.counted.put(s.keep, parent, {});
        }
    };
}
