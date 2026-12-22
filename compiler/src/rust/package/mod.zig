//! plan(arena, &cache, dir, options) reads Cargo.toml and the workspace lock.
//! debug(units, writer) lists units with dependency indices. Keep both arenas alive.
//! Cache expects index/<name> JSON lines and src/<name>-<version>/Cargo.toml.
//! Supply Cache.online only to refresh the index. No source downloads or execution.
//!
//! zig build ladder -- <top> --rung=graph reports the first missing source per failed root.
//! Add --unlocked to ignore lockfiles or --oracle to compare index selections
//! through each root publication date against the withheld lockfile.
const std = @import("std");
const m = @import("model.zig");
const A = std.mem.Allocator;
const S = m.S;
const ws = @import("workspace.zig");
const index = @import("index.zig");
const solver = @import("solve.zig");
const Lock = @import("lock.zig").Lock;
pub const Unit = @import("units.zig").Unit;
pub const debug = @import("units.zig").debug;
pub const fetch = @import("fetch.zig").batch;
test {
    _ = fetch;
    _ = ws;
    _ = index;
    _ = Lock;
    _ = Unit;
    _ = @import("features.zig");
    _ = @import("cfg.zig");
}

// One cache per worker and immutable source snapshot. Returned units borrow both arenas.
pub const Cache = struct {
    a: A,
    io: std.Io,
    index_dir: S,
    src_dir: S,
    /// Opt in with a thread-safe allocator. Each active frontier refreshes once per cache.
    online: ?A = null,
    headers: std.StringHashMapUnmanaged([]const index.Record) = .empty,
    missing: std.StringHashMapUnmanaged(void) = .empty,
    last_missing: ?S = null,
    sources: std.StringHashMapUnmanaged(m.Package) = .empty,
    decoded: std.AutoHashMapUnmanaged(usize, m.Package) = .empty,

    pub fn prepare(c: *Cache, a: A, deps: []const m.Dep, requests: []const m.Request, patches: []const m.Dep) !void {
        const allocator = c.online orelse return;
        var names: std.StringArrayHashMapUnmanaged(void) = .empty;
        next: for (requests) |r| {
            const d = deps[r.dep];
            if (d.path != null or c.headers.contains(d.package)) continue;
            for (patches) |patch| if (std.mem.eql(u8, patch.package, d.package)) continue :next;
            try names.put(a, d.package, {});
        }
        try fetch(allocator, c.io, c.index_dir, names.keys());
        for (names.keys()) |name| _ = try c.records(name);
    }
    pub fn records(c: *Cache, name: S) ![]const index.Record {
        if (c.headers.get(name)) |rs| return rs;
        if (name.len == 0) return error.InvalidRegistryName;
        for (name) |ch| if (!std.ascii.isAlphanumeric(ch) and ch != '-' and ch != '_') return error.InvalidRegistryName;
        const path = try std.fs.path.join(c.a, &.{ c.index_dir, name });
        const bytes = std.Io.Dir.cwd().readFileAlloc(c.io, path, c.a, .limited(32 << 20)) catch |err| switch (err) {
            error.FileNotFound => return error.MissingIndex,
            else => return err,
        };
        const rs = try index.parse(c.a, bytes);
        try c.headers.put(c.a, try c.a.dupe(u8, name), rs);
        return rs;
    }
    pub fn local(c: *Cache, dir: S) !m.Package {
        if (c.sources.get(dir)) |p| return p;
        const key = try c.a.dupe(u8, dir);
        const p = try ws.single(c.a, c.io, key);
        try c.sources.put(c.a, key, p);
        return p;
    }
    pub fn registry(c: *Cache, name: S, r: index.Record) !m.Package {
        var buf: [4096]u8 = undefined;
        const dir = try std.fmt.bufPrint(&buf, "{s}/{s}-{s}", .{ c.src_dir, name, r.text });
        if (c.missing.getKey(dir)) |key| {
            c.last_missing = key;
            return error.MissingRegistrySource;
        }
        return c.local(dir) catch |err| switch (err) {
            error.FileNotFound => {
                const key = try c.a.dupe(u8, dir);
                try c.missing.put(c.a, key, {});
                c.last_missing = key;
                return error.MissingRegistrySource;
            },
            else => err,
        };
    }
};

fn readLock(a: A, io: std.Io, dir: S) !Lock {
    const file = try std.fs.path.join(a, &.{ dir, "Cargo.lock" });
    const src = std.Io.Dir.cwd().readFileAlloc(io, file, a, .limited(32 << 20)) catch |err| switch (err) {
        error.FileNotFound => return .{},
        else => return err,
    };
    return Lock.parse(a, src);
}
pub const Options = m.Options;
pub const resolve = solver.resolve;
pub fn plan(a: A, c: *Cache, dir: S, opts: Options) ![]const Unit {
    c.last_missing = null;
    const w = try ws.read(a, c.io, dir);
    const nodes = try resolve(a, c, .{ .roots = w.roots, .patches = w.patches, .opts = opts, .lock = if (opts.use_lock) try readLock(a, c.io, w.dir) else .{} });
    return @import("units.zig").emit(a, nodes, opts);
}

// The oracle checks version membership only. Index records do not specify target paths.
const Historical = struct {
    c: *Cache,
    pub fn prepare(_: Historical, _: A, _: []const m.Dep, _: []const m.Request, _: []const m.Dep) !void {}
    pub fn records(h: Historical, name: S) ![]const index.Record {
        return h.c.records(name);
    }
    pub fn local(_: Historical, _: S) error{LocalOracleDependency}!m.Package {
        return error.LocalOracleDependency;
    }
    pub fn registry(h: Historical, _: S, r: index.Record) !m.Package {
        const id = @intFromPtr(r.line.ptr);
        if (h.c.decoded.get(id)) |p| return p;
        const p = try r.package(h.c.a);
        try h.c.decoded.put(h.c.a, id, p);
        return p;
    }
};
const Comparison = struct { matched: usize = 0, total: usize = 0 };
pub fn compare(a: A, c: *Cache, dir: S) !Comparison {
    const lock = try readLock(a, c.io, dir);
    if (lock.registry.count() == 0) return error.NoPublishedLock;
    const root = try ws.single(a, c.io, dir);
    const date = for (try c.records(root.name)) |r| {
        if (std.mem.eql(u8, r.text, root.version)) break r.pubtime orelse return error.UnknownPublication;
    } else return error.UnknownPublication;
    const nodes = try resolve(a, Historical{ .c = c }, .{ .roots = &.{root}, .cutoff = date });
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var result: Comparison = .{};
    for (nodes) |n| {
        if (n.root) continue;
        const key = try std.fmt.allocPrint(a, "{s}@{s}", .{ n.pkg.name, n.pkg.version });
        if ((try seen.getOrPut(a, key)).found_existing) continue;
        result.total += 1;
        if (lock.contains(n.pkg.name, n.pkg.version)) result.matched += 1;
    }
    return result;
}

test "rust.package backtrack a compatible selection and split build features" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var c: Cache = .{ .a = a, .io = t.io, .src_dir = "", .index_dir = "" };
    const data =
        \\{"name":"child","vers":"1.1.0","deps":[],"features":{"extra":[]},"yanked":false}
        \\{"name":"child","vers":"1.0.0","deps":[],"features":{"extra":[]},"yanked":false}
        \\{"name":"child","vers":"1.2.0","deps":[],"features":{"extra":[]},"yanked":true}
    ;
    try c.headers.put(a, "child", try index.parse(a, data));
    var root: m.Package = .{ .name = "parent", .version = "0.1.0", .deps = &.{
        .{ .package = "child", .name = "child", .req = "1" },
        .{ .package = "child", .name = "child", .kind = .build, .req = "=1.0.0", .features = &.{"extra"} },
    } };
    for (1..4) |resolver| {
        root.resolver = @intCast(resolver);
        const nodes = try resolve(a, Historical{ .c = &c }, .{ .roots = &.{root} });
        try t.expectEqual(3, nodes.len);
        try t.expectEqualStrings("1.0.0", nodes[1].pkg.version);
        try t.expect(nodes[2].host and !nodes[1].host);
        try t.expectEqual(@as(usize, @intFromBool(resolver == 1)), nodes[1].features.len);
        try t.expectEqualStrings("extra", nodes[2].features[0]);
    }
}

test "rust.package resolver preference, links and locked yanks" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var c: Cache = .{ .a = a, .io = t.io, .src_dir = "", .index_dir = "" };
    const data =
        \\{"name":"child","vers":"1.0.0","deps":[],"features":{},"yanked":false}
        \\{"name":"child","vers":"1.1.0","deps":[],"features":{},"yanked":false,"links":"native","rust_version":"1.77"}
        \\{"name":"child","vers":"1.2.0","deps":[],"features":{},"yanked":true}
    ;
    try c.headers.put(a, "child", try index.parse(a, data));
    const lock = try Lock.parse(a,
        \\version = 4
        \\[[package]]
        \\name = "parent"
        \\version = "0.1.0"
        \\dependencies = [
        \\ "child",
        \\]
        \\[[package]]
        \\name = "child"
        \\version = "1.2.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
    );
    const Case = struct { resolver: u8, links: ?S = null, locked: bool = false, want: S };
    for ([_]Case{
        .{ .resolver = 2, .want = "1.1.0" },
        .{ .resolver = 3, .want = "1.0.0" },
        .{ .resolver = 2, .links = "native", .want = "1.0.0" },
        .{ .resolver = 3, .locked = true, .want = "1.2.0" },
    }) |case| {
        const root: m.Package = .{ .name = "parent", .version = "0.1.0", .resolver = case.resolver, .rust_version = "1.75", .links = case.links, .deps = &.{.{ .package = "child", .name = "alias", .req = "1" }} };
        const nodes = try resolve(a, Historical{ .c = &c }, .{ .roots = &.{root}, .lock = if (case.locked) lock else .{} });
        try t.expectEqualStrings(case.want, nodes[1].pkg.version);
    }
}
