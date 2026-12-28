//! Cargo.lock references omit the version when the name alone identifies a
//! package. Resolve that shorthand once. The index may contain newer versions.
const std = @import("std");
const manifest = @import("manifest.zig");
const semver = @import("semver.zig");
const Record = @import("index.zig").Record;
const S = @import("model.zig").S;
const A = std.mem.Allocator;
const math = std.math;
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

const ps = @import("package_source.zig");

fn splitQuery(raw: S) struct { url: S, query: S } {
    const q = mem.findScalar(u8, raw, '?') orelse return .{ .url = raw, .query = "" };
    return .{ .url = raw[0..q], .query = raw[q..] };
}

/// Compare two Cargo git source identities (without `#commit`) using the same canonical URL rules as caching.
fn sameGitSource(lhs: S, rhs: S) bool {
    const l = splitQuery(lhs);
    const r = splitQuery(rhs);
    if (!mem.eql(u8, l.query, r.query)) return false;
    const lu = mem.cutPrefix(u8, l.url, "git+") orelse l.url;
    const ru = mem.cutPrefix(u8, r.url, "git+") orelse r.url;
    if (mem.eql(u8, lu, ru)) return true;
    if (!ps.isGitUrl(lu) or !ps.isGitUrl(ru)) return false;
    var buf: [4096]u8 = undefined;
    var fixed: std.heap.FixedBufferAllocator = .init(&buf);
    const cl = ps.canonicalGitUrl(fixed.allocator(), lu) catch return false;
    const cr = ps.canonicalGitUrl(fixed.allocator(), ru) catch return false;
    return mem.eql(u8, cl, cr);
}

const GitId = struct {
    name: S,
    version: S,
    source: S,

    pub fn hash(_: Context, id: GitId) u64 {
        const h1 = std.hash.Wyhash.hash(std.hash.Wyhash.hash(0, id.name), id.version);
        return std.hash.Wyhash.hash(h1, id.source);
    }

    pub fn eql(_: Context, lhs: GitId, rhs: GitId) bool {
        return mem.eql(u8, lhs.name, rhs.name) and
            mem.eql(u8, lhs.version, rhs.version) and
            mem.eql(u8, lhs.source, rhs.source);
    }

    const Context = struct {
        pub const hash = GitId.hash;
        pub const eql = GitId.eql;
    };
};
const GitIndex = std.HashMapUnmanaged(GitId, u32, GitId.Context, 80);

pub const Lock = struct {
    pub const GitPin = struct { name: S, version: S, source: S, url: S, commit: S };
    git: std.ArrayList(GitPin) = .empty,
    git_index: GitIndex = .empty,
    registry: Index = .empty,
    local: Index = .empty,
    edges: std.AutoHashMapUnmanaged(Edge, void) = .empty,
    /// Nothing else from outside the project may be chosen. A Cargo.lock only says what is preferred, blaze.lock says
    /// all, and `registry` then has its rows from Git too.
    only: bool = false,

    pub fn gitPin(self: *const Lock, name: S, source: S) !GitPin {
        var found: ?GitPin = null;
        for (self.git.items) |pin| {
            if (!mem.eql(u8, name, pin.name) or !sameGitSource(source, pin.source)) continue;
            if (found != null) return error.AmbiguousGitPin;
            if (mem.indexOf(u8, source, "?rev=")) |i| {
                const rev = source[i + 5 ..];
                if (rev.len == pin.commit.len and !mem.eql(u8, rev, pin.commit)) return error.GitRevisionMismatch;
            }
            found = pin;
        }
        if (found) |pin| return pin;
        // An explicit full commit SHA in Cargo.toml is already pinned even without a lockfile entry.
        const parts = splitQuery(source);
        if (mem.cutPrefix(u8, parts.query, "?rev=")) |rev| {
            if (ps.isGitCommit(rev)) {
                const url = mem.cutPrefix(u8, parts.url, "git+") orelse return error.MissingGitPin;
                if (!ps.isGitUrl(url)) return error.InvalidGitDependency;
                return .{ .name = name, .version = "", .source = source, .url = url, .commit = rev };
            }
        }
        return error.MissingGitPin;
    }

    /// Whether some version of `name` may be chosen, before anything asks the index for it.
    pub fn allows(self: *const Lock, name: S) bool {
        if (!self.only) return true;
        var ids = self.registry.keyIterator();
        return while (ids.next()) |id| {
            if (mem.eql(u8, id.name, name)) break true;
        } else false;
    }

    /// A version of `name` that is pinned and that `req` takes, but that `records` lack.
    pub fn lost(self: *const Lock, name: S, req: semver.Req, records: []const Record) !?S {
        var ids = self.registry.keyIterator();
        pins: while (ids.next()) |id| {
            if (!mem.eql(u8, id.name, name)) continue;
            // A pin from Git has its source here.
            const version = semver.Version.parse(id.version) catch continue;
            if (!req.matches(version)) continue;
            for (records) |r| if (mem.eql(u8, r.text, id.version)) continue :pins;
            return id.version;
        }
        return null;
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

    /// Source-aware edge lookup: distinguishes local, registry, and Git parents even when `(name, version)` collide.
    pub fn edgeFor(
        self: *const Lock,
        parent_name: S,
        parent_version: S,
        parent_git_source: ?S,
        parent_is_registry: bool,
        name: S,
        version: S,
    ) bool {
        const from = if (parent_git_source) |src|
            self.git_index.get(.{ .name = parent_name, .version = parent_version, .source = src }) orelse return false
        else if (parent_is_registry)
            self.registry.get(.{ .name = parent_name, .version = parent_version }) orelse return false
        else
            self.local.get(.{ .name = parent_name, .version = parent_version }) orelse return false;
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
        const count = math.cast(u32, pkgs.len) orelse return error.LockTooLarge;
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
                    const pin_source = raw_source[0 .. raw_source.len - g.commit.len - 1];
                    try result.git.append(a, .{
                        .name = p.name,
                        .version = p.version,
                        .source = pin_source,
                        .url = g.url,
                        .commit = g.commit,
                    });
                    const g_entry = try result.git_index.getOrPut(a, .{
                        .name = p.name,
                        .version = p.version,
                        .source = pin_source,
                    });
                    if (g_entry.found_existing) return error.DuplicateLockedPackage;
                    g_entry.value_ptr.* = index;
                    n_edges = math.add(
                        u32,
                        n_edges,
                        math.cast(u32, p.dependencies.items.len) orelse return error.LockTooLarge,
                    ) catch return error.LockTooLarge;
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
            n_edges = math.add(
                u32,
                n_edges,
                math.cast(u32, p.dependencies.items.len) orelse return error.LockTooLarge,
            ) catch return error.LockTooLarge;
        }
        try result.edges.ensureTotalCapacity(a, n_edges);
        for (pkgs, 0..) |p, i| {
            const id: Id = .{ .name = p.name, .version = p.version };
            const source = try manifest.Source.parse(p.source);
            const owner = if (source) |s| switch (s) {
                .registry => result.registry.get(id),
                .git => |g| blk: {
                    const raw_source = p.source.?;
                    const pin_source = raw_source[0 .. raw_source.len - g.commit.len - 1];
                    break :blk result.git_index.get(.{ .name = p.name, .version = p.version, .source = pin_source });
                },
            } else result.local.get(id);
            if ((owner orelse continue) != i) continue;
            for (p.dependencies.items) |ref| {
                var words = mem.tokenizeScalar(u8, ref, ' ');
                const name = words.next() orelse return error.InvalidLockEdge;
                const child = if (words.next()) |version| blk: {
                    const index = result.registry.get(.{ .name = name, .version = version }) orelse continue;
                    if (words.next()) |edge_source| {
                        if (!manifest.Source.named(pkgs[index].source, edge_source)) continue;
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

test "rust.package lock matches canonical git URLs, explicit revs and git dependency edges" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rev = "0123456789abcdef0123456789abcdef01234567";
    const other = "fedcba9876543210fedcba9876543210fedcba98";
    const lock = try parse(a,
        \\version = 4
        \\[[package]]
        \\name = "tool"
        \\version = "0.2.0"
        \\source = "git+https://example.org/team/repo.git?branch=main#0123456789abcdef0123456789abcdef01234567"
        \\dependencies = [
        \\ "dep 1.0.0",
        \\]
        \\[[package]]
        \\name = "dep"
        \\version = "1.0.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
        \\[[package]]
        \\name = "dep"
        \\version = "2.0.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
    );
    const pin = try lock.gitPin("tool", "git+https://example.org/team/repo?branch=main");
    try testing.expectEqualStrings(rev, pin.commit);
    try testing.expectEqualStrings("0.2.0", pin.version);
    try testing.expectError(error.MissingGitPin, lock.gitPin("tool", "git+https://example.org/team/repo?tag=main"));
    // Locked dependency edges from a git package select its locked registry dependency by source identity.
    try testing.expect(lock.edgeFor("tool", "0.2.0", pin.source, false, "dep", "1.0.0"));
    try testing.expect(!lock.edgeFor("tool", "0.2.0", pin.source, false, "dep", "2.0.0"));
    // An explicit 40-char commit rev works even without a lockfile entry.
    const empty: Lock = .{};
    const direct = try empty.gitPin("tool", "git+file:///tmp/repo?rev=" ++ other);
    try testing.expectEqualStrings(other, direct.commit);
    try testing.expectEqualStrings("", direct.version);
    try testing.expectError(error.MissingGitPin, empty.gitPin("tool", "git+file:///tmp/repo?branch=main"));

    // Distinct Git repos and a registry package with identical (name, version) keep separate edges.
    const dup_git = try parse(a,
        \\version = 4
        \\[[package]]
        \\name = "shared"
        \\version = "1.0.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
        \\dependencies = [ "dep 1.0.0" ]
        \\[[package]]
        \\name = "shared"
        \\version = "1.0.0"
        \\source = "git+https://example.org/a/repo?branch=main#0123456789abcdef0123456789abcdef01234567"
        \\dependencies = [ "dep 1.0.0" ]
        \\[[package]]
        \\name = "shared"
        \\version = "1.0.0"
        \\source = "git+https://example.org/b/repo?branch=main#fedcba9876543210fedcba9876543210fedcba98"
        \\dependencies = [ "dep 2.0.0" ]
        \\[[package]]
        \\name = "dep"
        \\version = "1.0.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
        \\[[package]]
        \\name = "dep"
        \\version = "2.0.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
    );
    const src_a = "git+https://example.org/a/repo?branch=main";
    const src_b = "git+https://example.org/b/repo?branch=main";
    try testing.expect(dup_git.edgeFor("shared", "1.0.0", src_a, false, "dep", "1.0.0"));
    try testing.expect(!dup_git.edgeFor("shared", "1.0.0", src_a, false, "dep", "2.0.0"));
    try testing.expect(!dup_git.edgeFor("shared", "1.0.0", src_b, false, "dep", "1.0.0"));
    try testing.expect(dup_git.edgeFor("shared", "1.0.0", src_b, false, "dep", "2.0.0"));
    try testing.expect(dup_git.edgeFor("shared", "1.0.0", null, true, "dep", "1.0.0"));
    try testing.expect(!dup_git.edgeFor("shared", "1.0.0", null, true, "dep", "2.0.0"));
}
