//! Cargo.lock references omit the version when the name alone identifies a
//! package. Resolve that shorthand once. The index may contain newer versions.
const std = @import("std");
const manifest = @import("manifest.zig");
const S = @import("model.zig").S;
const A = std.mem.Allocator;
const mem = std.mem;
const testing = std.testing;

const Id = struct {
    name: S,
    version: S,

    pub fn hash(_: Context, id: Id) u64 {
        return std.hash.Wyhash.hash(std.hash.Wyhash.hash(0, id.name), id.version);
    }

    pub fn eql(_: Context, lhs: Id, rhs: Id) bool {
        return mem.eql(u8, lhs.name, rhs.name) and mem.eql(u8, lhs.version, rhs.version);
    }

    const Context = struct {
        pub const hash = Id.hash;
        pub const eql = Id.eql;
    };
};
const Index = std.HashMapUnmanaged(Id, u32, Id.Context, 80);
const Edge = struct { parent: u32, child: u32 };

pub const Lock = struct {
    pub const GitPin = struct { name: S, version: S, source: S, url: S, commit: S };
    git: std.ArrayList(GitPin) = .empty,
    registry: Index = .empty,
    local: Index = .empty,
    edges: std.AutoHashMapUnmanaged(Edge, void) = .empty,

    pub fn gitPin(self: *const Lock, name: S, source: S) !GitPin {
        var found: ?GitPin = null;
        for (self.git.items) |pin| {
            if (!mem.eql(u8, name, pin.name) or !mem.eql(u8, source, pin.source)) continue;
            if (found != null) return error.AmbiguousGitPin;
            if (mem.indexOf(u8, source, "?rev=")) |i| {
                const rev = source[i + 5 ..];
                if (rev.len == pin.commit.len and !mem.eql(u8, rev, pin.commit)) return error.GitRevisionMismatch;
            }
            found = pin;
        }
        return found orelse error.MissingGitPin;
    }

    pub fn contains(self: *const Lock, name: S, version: S) bool {
        return self.registry.contains(.{ .name = name, .version = version });
    }

    pub fn edge(self: *const Lock, parent_name: S, parent_version: S, name: S, version: S) bool {
        const parent: Id = .{ .name = parent_name, .version = parent_version };
        const from = self.local.get(parent) orelse self.registry.get(parent) orelse return false;
        const to = self.registry.get(.{ .name = name, .version = version }) orelse return false;
        return self.edges.contains(.{ .parent = from, .child = to });
    }

    /// Borrows src. Allocate the index and decoded lockfile in the plan arena.
    pub fn parse(a: A, src: S) !Lock {
        var lines = mem.tokenizeScalar(u8, src, '\n');
        while (lines.next()) |line| {
            const header = mem.trim(u8, line[0 .. mem.findScalar(u8, line, '#') orelse line.len], " \t\r");
            if (header.len == 0) continue;
            if (header[0] == '[') break;
            const eq = mem.findScalar(u8, header, '=') orelse return error.InvalidCargoLock;
            if (!mem.eql(u8, mem.trimEnd(u8, header[0..eq], " \t"), "version")) return error.UnsupportedLockHeader;
            const format = std.fmt.parseInt(u32, mem.trimStart(u8, header[eq + 1 ..], " \t"), 10) catch
                return error.InvalidCargoLock;
            if (format < 1 or format > 4) return error.UnsupportedLockVersion;
        }
        const raw = try manifest.parseCargoLock(a, src);
        const pkgs = raw.packages.items;
        if (pkgs.len == 0) return error.InvalidCargoLock;
        const count = std.math.cast(u32, pkgs.len) orelse return error.LockTooLarge;
        var result: Lock = .{};
        var names: std.StringHashMapUnmanaged(u32) = .empty;
        try names.ensureTotalCapacity(a, count);
        try result.registry.ensureTotalCapacity(a, count);
        var n_edges: u32 = 0;
        for (pkgs, 0..) |p, i| {
            const id: Id = .{ .name = p.name, .version = p.version };
            const index: u32 = @intCast(i);
            const source = try manifest.Source.parse(p.source);
            if (source) |s| switch (s) {
                .registry => |r| if (!r.crates_io) continue,
                .git => |g| {
                    const raw_source = p.source.?;
                    try result.git.append(a, .{
                        .name = p.name,
                        .version = p.version,
                        .source = raw_source[0 .. raw_source.len - g.commit.len - 1],
                        .url = g.url,
                        .commit = g.commit,
                    });
                    continue;
                },
            };
            const table = if (source != null) &result.registry else &result.local;
            const entry = try table.getOrPut(a, id);
            if (entry.found_existing) return error.DuplicateLockedPackage;
            entry.value_ptr.* = index;
            if (source != null) {
                const by_name = names.getOrPutAssumeCapacity(p.name);
                by_name.value_ptr.* = if (by_name.found_existing) count else index;
            }
            n_edges = std.math.add(
                u32,
                n_edges,
                std.math.cast(u32, p.dependencies.items.len) orelse return error.LockTooLarge,
            ) catch return error.LockTooLarge;
        }
        try result.edges.ensureTotalCapacity(a, n_edges);
        for (pkgs, 0..) |p, i| {
            const id: Id = .{ .name = p.name, .version = p.version };
            const table = if (p.source == null) &result.local else &result.registry;
            if ((table.get(id) orelse continue) != i) continue;
            for (p.dependencies.items) |ref| {
                var words = mem.tokenizeScalar(u8, ref, ' ');
                const name = words.next() orelse return error.InvalidLockEdge;
                const child = if (words.next()) |version| blk: {
                    const index = result.registry.get(.{ .name = name, .version = version }) orelse continue;
                    if (words.next()) |source| {
                        if (!manifest.Source.named(pkgs[index].source, source)) continue;
                    }
                    break :blk index;
                } else names.get(name) orelse continue;
                if (child == count) return error.AmbiguousLockEdge;
                result.edges.putAssumeCapacity(.{ .parent = @intCast(i), .child = child }, {});
            }
        }
        return result;
    }
};

pub const parse = Lock.parse;

test "rust.package lock pins registry versions and disambiguates edges" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const lock = try parse(a,
        \\version = 4
        \\[[package]]
        \\name = "app"
        \\version = "0.0.0"
        \\dependencies = [
        \\ "abc 1.2.3 (registry+https://github.com/rust-lang/crates.io-index)",
        \\ "xyz",
        \\]
        \\[[package]]
        \\name = "abc"
        \\version = "1.2.3"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
        \\[[package]]
        \\name = "abc"
        \\version = "2.0.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
        \\[[package]]
        \\name = "xyz"
        \\version = "1.0.0"
        \\source = "sparse+https://index.crates.io/"
    );
    try testing.expect(!lock.contains("app", "0.0.0"));
    try testing.expect(lock.contains("abc", "2.0.0"));
    try testing.expect(!lock.edge("app", "0.0.0", "abc", "2.0.0"));
    try testing.expect(lock.edge("app", "0.0.0", "abc", "1.2.3"));
    try testing.expect(lock.edge("app", "0.0.0", "xyz", "1.0.0"));
    try testing.expectError(error.UnsupportedLockVersion, parse(a, "version = 99"));
    try testing.expectError(error.InvalidCargoLock, parse(a, "[[package]]\nname = 'partial'"));
}
