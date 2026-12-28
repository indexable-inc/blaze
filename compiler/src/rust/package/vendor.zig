//! A vendored name has its own set of candidates. Keep it separate from
//! the shared registry cache, which can serve many unrelated projects.
const std = @import("std");
const m = @import("model.zig");
const Cache = @import("mod.zig").Cache;
const Record = @import("index.zig").Record;
const sv = @import("semver.zig");
const remote = @import("gh_fetch.zig");
const A = std.mem.Allocator;
const S = m.S;
const mem = std.mem;
const fs = std.fs;

const Versions = struct {
    dirs: std.StringHashMapUnmanaged(S) = .empty,
    records: std.ArrayList(Record) = .empty,

    fn higher(_: void, x: Record, y: Record) bool {
        const order = x.version.order(y.version);
        if (order == .eq) return mem.lessThan(u8, x.text, y.text);
        return order == .gt;
    }
};

pub const Vendor = struct {
    a: A,
    cache: *Cache,
    root: S,
    folders: std.StringArrayHashMapUnmanaged(void) = .empty,
    crates: std.StringHashMapUnmanaged(Versions) = .empty,

    pub fn init(a: A, c: *Cache, root: S) !Vendor {
        var v: Vendor = .{ .a = a, .cache = c, .root = try fs.path.join(a, &.{ root, "vendor" }) };
        const dir = std.Io.Dir.cwd().openDir(c.io, v.root, .{ .iterate = true, .follow_symlinks = false }) catch |err| {
            if (err == error.FileNotFound) return v;
            return err;
        };
        defer dir.close(c.io);
        var it = dir.iterate();
        while (try it.next(c.io)) |entry| {
            if (entry.kind == .directory) try v.folders.put(a, try a.dupe(u8, entry.name), {});
        }
        return v;
    }

    fn candidates(v: *Vendor, name: S) !Versions {
        var result: Versions = .{};
        var folders: std.ArrayList(S) = .empty;
        for (v.folders.keys()) |folder| {
            if (!mem.startsWith(u8, folder, name)) continue;
            const suffix = folder[name.len..];
            if (suffix.len > 0) {
                if (suffix[0] != '-') continue;
                _ = sv.Version.parse(suffix[1..]) catch continue;
            }
            try folders.append(v.a, folder);
        }
        // A broken manifest must fail in the same order on every filesystem.
        mem.sortUnstable(S, folders.items, {}, struct {
            fn less(_: void, x: S, y: S) bool {
                return mem.lessThan(u8, x, y);
            }
        }.less);
        for (folders.items) |folder| {
            const path = try fs.path.join(v.a, &.{ v.root, folder });
            const p = try v.cache.local(path);
            if (!mem.eql(u8, p.name, name) or
                (folder.len > name.len and !mem.eql(u8, folder[name.len + 1 ..], p.version)))
            {
                return error.RegistryMismatch;
            }
            if (result.dirs.contains(p.version)) return error.DuplicateVendoredVersion;
            try result.dirs.put(v.a, p.version, path);
            try result.records.append(v.a, .{
                .version = try sv.Version.parse(p.version),
                .text = p.version,
                .rust_version = p.rust_version,
                .line = "",
                .yanked = false,
            });
        }
        mem.sortUnstable(Record, result.records.items, {}, Versions.higher);
        return result;
    }

    pub fn records(v: *Vendor, name: S) ![]const Record {
        if (v.crates.get(name)) |entry| return entry.records.items;
        const entry = try v.candidates(name);
        if (entry.records.items.len == 0) {
            const c = v.cache.common();
            if (c.download) |download| {
                if (!c.headers.contains(name)) {
                    try @import("fetch.zig").batch(download.allocator, c.io, c.index_dir, &.{name});
                }
            }
            return c.records(name);
        }
        try v.crates.put(v.a, name, entry);
        return entry.records.items;
    }

    pub fn registry(v: *Vendor, name: S, r: Record) !m.Package {
        if (v.crates.get(name)) |entry| {
            return v.cache.local(entry.dirs.get(r.text) orelse return error.RegistryMismatch);
        }
        const c = v.cache.common();
        return c.registry(name, r) catch |err| {
            if (err != error.MissingRegistrySource) return err;
            const download = c.download orelse return err;
            const missing = c.last_missing orelse return err;
            const base = fs.path.dirname(c.src_dir) orelse return error.InvalidPath;
            try std.Io.Dir.cwd().createDirPath(c.io, c.src_dir);
            try @import("corpus.zig").install(
                v.a,
                c.io,
                base,
                c.src_dir,
                c,
                &.{fs.path.basename(missing)},
                download.log,
            );
            _ = c.missing.remove(missing);
            c.last_missing = null;
            return c.registry(name, r);
        };
    }

    pub fn git(v: *Vendor, name: S, spec: S) !S {
        const target: struct { url: S, commit: S } = if (mem.startsWith(u8, spec, "github:")) blk: {
            const parsed = try remote.parseRemoteSpec(spec) orelse return error.InvalidRemoteSpec;
            if (!remote.isCommit(parsed.ref) or parsed.subpath.len != 0) return error.InvalidRemoteSpec;
            break :blk .{
                .url = try std.fmt.allocPrint(v.a, "https://github.com/{s}/{s}", .{ parsed.owner, parsed.repo }),
                .commit = parsed.ref,
            };
        } else blk: {
            const parsed = @import("package_source.zig").Source.parse(spec) catch return error.InvalidRemoteSpec;
            const g = if (parsed) |s| switch (s) {
                .git => |g| g,
                else => return error.InvalidRemoteSpec,
            } else return error.InvalidRemoteSpec;
            if (!remote.isGitCommit(g.commit)) return error.InvalidRemoteSpec;
            break :blk .{ .url = g.url, .commit = g.commit };
        };
        const folder = try std.fmt.allocPrint(v.a, "{s}-{s}", .{ name, target.commit });
        if (v.folders.contains(folder)) {
            const dir = try fs.path.join(v.a, &.{ v.root, folder });
            if (!mem.eql(u8, (try v.cache.local(dir)).name, name)) return error.RegistryMismatch;
            return dir;
        }
        return v.cache.resolveGit(target.url, target.commit, name, "", "*") catch |err| switch (err) {
            error.MissingGitHome, error.MissingRegistrySource => {
                v.cache.clash = try std.fmt.allocPrint(v.a, "place {s} in vendor/{s} or run blaze lock", .{
                    spec,
                    folder,
                });
                return error.MissingRegistrySource;
            },
            else => return err,
        };
    }

    pub fn newest(v: *Vendor, name: S, range: S) !?S {
        const req = sv.Req.parse(range) catch return null;
        // Suggestions never refresh the index, even in the download pass.
        const local = try v.candidates(name);
        for (local.records.items) |r| if (req.matches(r.version)) return r.text;
        const c = v.cache.common();
        const previous = c.last_missing;
        defer c.last_missing = previous;
        const available: []const Record = c.records(name) catch |err| blk: {
            if (err != error.MissingIndex) return err;
            break :blk &.{};
        };
        var best: ?S = null;
        for (available) |r| {
            if (!r.yanked and req.matches(r.version)) {
                best = r.text;
                break;
            }
        }
        const root = fs.path.dirname(v.root) orelse return error.InvalidPath;
        const pins = try @import("project_lock.zig").preferences(v.a, c.io, root);
        var ids = pins.registry.keyIterator();
        while (ids.next()) |id| {
            if (!mem.eql(u8, id.name, name)) continue;
            const version = sv.Version.parse(id.version) catch continue;
            if (!req.matches(version)) continue;
            if (best) |prior| {
                const order = version.order(try sv.Version.parse(prior));
                if (order == .lt or (order == .eq and !mem.lessThan(u8, prior, id.version))) continue;
            }
            best = id.version;
        }
        return best;
    }
};

test "rust.package vendor suggests the newest matching local version and reads its Rust library" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    inline for (.{ "1.9.0", "2.0.0", "1.10.0" }) |version| {
        const path = "vendor/a-b-" ++ version;
        try tmp.dir.createDirPath(t.io, path ++ "/src");
        try tmp.dir.writeFile(t.io, .{
            .sub_path = path ++ "/Cargo.toml",
            .data = "[package]\nname='a-b'\nversion='" ++ version ++ "'\n",
        });
        try tmp.dir.writeFile(t.io, .{ .sub_path = path ++ "/src/lib.rs", .data = "" });
    }
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var cache: Cache = .{ .a = a, .io = t.io, .index_dir = root, .src_dir = root, .until = null };
    var v = try Vendor.init(a, &cache, root);
    try t.expectEqualStrings("1.10.0", (try v.newest("a-b", "^1")).?);
    const list = try v.records("a-b");
    try t.expectEqualStrings("2.0.0", (try v.registry("a-b", list[0])).version);
    try t.expect(try v.newest("absent", "*") == null);
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "blaze.lock",
        .data = "known 2.4.0 " ++ "0000000000000000000000000000000000000000000000000000000000000000" ++ "\n",
    });
    try t.expectEqualStrings("2.4.0", (try v.newest("known", "2")).?);
}
