const std = @import("std");
const os_fast = @import("os_fast.zig");
const builtin = @import("builtin");
const Io = std.Io;
const cwd = Io.Dir.cwd;
const A = std.mem.Allocator;
const fmt = std.fmt.allocPrint;
const S = []const u8;
const Source = @import("../rust/package/package_source.zig").Source;
pub const RemoteSpec = struct { owner: S, repo: S, ref: S, subpath: S };
pub const FetchOptions = struct { refresh: bool = false, cache_root_override: ?S = null, cargo_home_override: ?S = null };
pub const ResolvedRemote = struct { path: []u8, repo_root: []u8, has_cargo_lock: bool, cache_hit: bool, prefetched_crates: usize };
fn prefix(raw: S) ?S {
    for ([_]S{ "gh:", "github:", "https://github.com/" }) |p| if (std.mem.startsWith(u8, raw, p)) return p;
    return null;
}

pub fn isRemoteSpec(raw: S) bool {
    return prefix(raw) != null;
}

fn eq(a: S, b: S) bool {
    return std.mem.eql(u8, a, b);
}

fn valid(s: S, extra: S) bool {
    if (s.len == 0 or eq(s, ".") or eq(s, "..")) return false;
    for (s) |c| if (!std.ascii.isAlphanumeric(c) and std.mem.indexOfScalar(u8, extra, c) == null) return false;
    return true;
}

pub fn parseRemoteSpec(raw: S) error{InvalidRemoteSpec}!?RemoteSpec {
    const p = prefix(raw) orelse return null;
    var body = raw[p.len..];
    if (p[0] == 'h' and std.mem.endsWith(u8, body, "/")) body = body[0 .. body.len - 1];
    var parts = std.mem.splitScalar(u8, body, '/');
    const owner = parts.first();
    var pair = std.mem.splitScalar(u8, parts.next() orelse return error.InvalidRemoteSpec, '@');
    var repo = pair.first();
    if (p[0] == 'h' and std.mem.endsWith(u8, repo, ".git")) repo = repo[0 .. repo.len - 4];
    const ref = pair.next() orelse "HEAD";
    if (pair.next() != null or !valid(owner, "._-") or !valid(repo, "._-") or !valid(ref, "._-") or owner[0] == '-' or repo[0] == '-' or ref[0] == '-' or std.mem.indexOf(u8, ref, "..") != null) return error.InvalidRemoteSpec;
    const subpath = parts.rest();
    while (parts.next()) |part| if (!valid(part, "._-")) return error.InvalidRemoteSpec;
    return .{ .owner = owner, .repo = repo, .ref = ref, .subpath = subpath };
}

fn env(e: std.process.Environ, comptime name: [:0]const u8) ?S {
    if (builtin.os.tag != .windows) if (e.getPosix(name)) |v| return v;
    return if (os_fast.getenv(name)) |v| std.mem.span(v) else null;
}

fn home(a: A, e: std.process.Environ, comptime key: [:0]const u8, comptime suffix: S) !S {
    if (env(e, key)) |v| return v;
    const base = env(e, "HOME") orelse (if (builtin.os.tag == .windows) env(e, "USERPROFILE") else null) orelse return error.MissingHome;
    return fmt(a, "{s}/" ++ suffix, .{base});
}

fn exists(io: Io, path: S) !bool {
    cwd().access(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
}

fn run(a: A, io: Io, argv: []const S) !void {
    const res = try std.process.run(a, io, .{ .argv = argv });
    defer a.free(res.stdout);
    defer a.free(res.stderr);
    if (res.term != .exited or res.term.exited != 0) return error.FetchCommandFailed;
}

pub fn extract(a: A, io: Io, tmp: S, url: S, checksum: ?S) !void {
    const tar = try fmt(a, "{s}.tar.gz", .{tmp});
    defer cwd().deleteFile(io, tar) catch {};
    try run(a, io, &.{ "curl", "-fsSL", "--retry", "3", "-o", tar, url });
    if (checksum) |expected| {
        const bytes = try cwd().readFileAlloc(io, tar, a, .limited(512 * 1024 * 1024));
        defer a.free(bytes);
        var digest: [32]u8 = undefined;
        std.crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
        if (!eq(expected, &std.fmt.bytesToHex(digest, .lower))) return error.CrateChecksumMismatch;
    }
    // Extract through the directory handle. Host tar tools disagree about
    // drive letters, backslashes and long paths on Windows.
    const dir = try cwd().openDir(io, tmp, .{});
    defer dir.close(io);
    const file = try cwd().openFile(io, tar, .{});
    defer file.close(io);
    var input_buffer: [16384]u8 = undefined;
    var input = file.reader(io, &input_buffer);
    const window = try a.alloc(u8, std.compress.flate.max_window_len);
    defer a.free(window);
    var gzip: std.compress.flate.Decompress = .init(&input.interface, .gzip, window);
    try std.tar.extract(io, dir, &gzip.reader, .{ .strip_components = 1 });
}

fn clone(a: A, io: Io, tmp: S, s: RemoteSpec) !void {
    try cwd().deleteTree(io, tmp);
    const url = try fmt(a, "https://github.com/{s}/{s}.git", .{ s.owner, s.repo });
    if (eq(s.ref, "HEAD")) return run(a, io, &.{ "git", "clone", "--depth", "1", "--", url, tmp });
    run(a, io, &.{ "git", "clone", "--depth", "1", "--branch", s.ref, "--", url, tmp }) catch {
        try cwd().deleteTree(io, tmp);
        try run(a, io, &.{ "git", "clone", "--no-checkout", "--", url, tmp });
        try run(a, io, &.{ "git", "-C", tmp, "checkout", "--quiet", s.ref });
    };
}

var stage_seq: std.atomic.Value(u64) = .init(0);

pub fn stage(a: A, io: Io, dest: S) !S {
    try cwd().createDirPath(io, std.fs.path.dirname(dest).?);
    const id = stage_seq.fetchAdd(1, .monotonic);
    const tmp = try fmt(a, "{s}.tmp.{d}.{d}", .{ dest, Io.Clock.Timestamp.now(io, .boot).raw.nanoseconds, id });
    try cwd().createDir(io, tmp, .default_dir);
    return tmp;
}

pub fn publish(io: Io, tmp: S, dest: S, marker: S) !void {
    cwd().rename(tmp, cwd(), dest, io) catch |err| {
        if (!try exists(io, marker)) return err;
        try cwd().deleteTree(io, tmp);
    };
}

const sentinel = "/.blaze-fetched-ok";
pub fn resolve(gpa: A, io: Io, e: std.process.Environ, s: RemoteSpec, opts: FetchOptions) !ResolvedRemote {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const base = opts.cache_root_override orelse try home(a, e, "BLAZE_HOME", ".blaze");
    const key = try std.ascii.allocLowerString(a, try fmt(a, "{s}/{s}", .{ s.owner, s.repo }));
    const safe = try std.mem.replaceOwned(u8, a, s.ref, "/", "__");
    const root = try fmt(a, "{s}/gh/{s}/{s}", .{ base, key, safe });
    const marker = try fmt(a, "{s}" ++ sentinel, .{root});
    const hit = !opts.refresh and try exists(io, marker);
    if (!hit) {
        const tmp = try stage(a, io, root);
        errdefer cwd().deleteTree(io, tmp) catch {};
        const url = try fmt(a, "https://codeload.github.com/{s}/{s}/tar.gz/{s}", .{ s.owner, s.repo, s.ref });
        extract(a, io, tmp, url, null) catch try clone(a, io, tmp, s);
        const stamp = try fmt(a, "{s}" ++ sentinel, .{tmp});
        try cwd().writeFile(io, .{ .sub_path = stamp, .data = "", .flags = .{ .exclusive = true } });
        if (opts.refresh and try exists(io, root)) try cwd().deleteTree(io, root);
        try publish(io, tmp, root, marker);
    }
    const path = if (s.subpath.len == 0) root else try fmt(a, "{s}/{s}", .{ root, s.subpath });
    if (!try exists(io, path)) return error.MissingSubpath;
    var dir: S = if (s.subpath.len != 0 and (try cwd().statFile(io, path, .{})).kind != .directory) std.fs.path.dirname(path).? else path;
    var count: ?usize = null;
    while (true) {
        const lock = try fmt(a, "{s}/Cargo.lock", .{dir});
        if (try exists(io, lock)) {
            const bytes = try cwd().readFileAlloc(io, lock, a, .limited(64 * 1024 * 1024));
            const cargo = opts.cargo_home_override orelse try home(a, e, "CARGO_HOME", ".cargo");
            count = try fetchLocked(a, io, cargo, bytes);
            break;
        }
        if (dir.len <= root.len) break;
        dir = std.fs.path.dirname(dir).?;
    }
    const owned = try gpa.dupe(u8, path);
    errdefer gpa.free(owned);
    return .{ .path = owned, .repo_root = try gpa.dupe(u8, root), .cache_hit = hit, .has_cargo_lock = count != null, .prefetched_crates = count orelse 0 };
}

/// Caller owns the scratch arena. A cold cache may need several downloads.
pub fn fetchLocked(a: A, io: Io, cargo: S, bytes: S) !usize {
    return prefetch(a, io, cargo, try parseLock(a, bytes));
}

const Crate = struct { name: S = "", version: S = "", source: S = "", checksum: ?S = null, id: S = "" };
fn parseLock(a: A, bytes: S) ![]Crate {
    var list: std.ArrayList(Crate) = .empty;
    errdefer {
        for (list.items) |c| a.free(c.id);
        list.deinit(a);
    }
    var entries = std.mem.splitSequence(u8, bytes, "[[package]]");
    _ = entries.first();
    while (entries.next()) |entry| {
        var c: Crate = .{};
        var lines = std.mem.splitScalar(u8, entry, '\n');
        while (lines.next()) |raw| {
            const line = std.mem.trim(u8, raw, " \t\r");
            if (std.mem.startsWith(u8, line, "[")) break;
            const i = std.mem.indexOfScalar(u8, line, '=') orelse continue;
            const key = std.mem.trim(u8, line[0..i], " \t");
            const val = std.mem.trim(u8, line[i + 1 ..], " \t");
            if (val.len < 2 or val[0] != '"' or val[val.len - 1] != '"') continue;
            inline for (.{ "name", "version", "source", "checksum" }) |field| {
                if (eq(key, field)) @field(c, field) = val[1 .. val.len - 1];
            }
        }
        if (c.source.len == 0 or !try Source.isRegistry(c.source)) continue;
        if (!valid(c.name, "_-") or !valid(c.version, ".+-_")) return error.InvalidCrate;
        c.id = try fmt(a, "{s}-{s}", .{ c.name, c.version });
        errdefer a.free(c.id);
        try list.append(a, c);
    }
    return list.toOwnedSlice(a);
}

fn fetchCrate(io: Io, base: S, c: Crate) !void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const checksum = c.checksum orelse return error.MissingRegistryChecksum;
    if (checksum.len != 64) return error.InvalidRegistryChecksum;
    for (checksum) |ch| if (!std.ascii.isHex(ch)) return error.InvalidRegistryChecksum;
    const source = try Source.parse(c.source) orelse return error.UnsupportedRegistry;
    if (source != .registry or !source.registry.crates_io) return error.UnsupportedRegistry;
    const dest = try fmt(a, "{s}/blaze-crates-io/{s}", .{ base, c.id });
    const tmp = try stage(a, io, dest);
    errdefer cwd().deleteTree(io, tmp) catch {};
    const url = try fmt(a, "https://static.crates.io/crates/{s}/{s}.crate", .{ c.name, c.id });
    try extract(a, io, tmp, url, checksum);
    if (!try exists(io, try fmt(a, "{s}/Cargo.toml", .{tmp}))) return error.MissingManifest;
    try publish(io, tmp, dest, try fmt(a, "{s}/Cargo.toml", .{dest}));
}

const Worker = struct {
    io: Io,
    base: S,
    jobs: []Crate,
    next: *std.atomic.Value(usize),
    failure: ?anyerror = null,
    fn work(w: *Worker) void {
        while (true) {
            const n = w.next.fetchAdd(1, .monotonic);
            if (n >= w.jobs.len) return;
            fetchCrate(w.io, w.base, w.jobs[n]) catch |err| {
                w.failure = err;
                return;
            };
        }
    }
};
fn prefetch(a: A, io: Io, cargo: S, crates: []Crate) !usize {
    if (crates.len == 0) return 0;
    const base = try fmt(a, "{s}/registry/src", .{cargo});
    var dirs: std.ArrayList(S) = .empty;
    if (try exists(io, base)) {
        var d = try cwd().openDir(io, base, .{ .iterate = true });
        defer d.close(io);
        var it = d.iterate();
        while (try it.next(io)) |entry| {
            if (entry.kind == .directory or entry.kind == .sym_link) try dirs.append(a, try a.dupe(u8, entry.name));
        }
    }
    var n: usize = 0;
    outer: for (crates) |c| {
        for (dirs.items) |dir| if (try exists(io, try fmt(a, "{s}/{s}/{s}/Cargo.toml", .{ base, dir, c.id }))) continue :outer;
        crates[n] = c;
        n += 1;
    }
    if (n == 0) return 0;
    try cwd().createDirPath(io, try fmt(a, "{s}/blaze-crates-io", .{base}));
    var workers: [8]Worker = undefined;
    var threads: [8]std.Thread = undefined;
    var next = std.atomic.Value(usize).init(0);
    const active = workers[0..@min(n, 8)];
    {
        var spawned: usize = 0;
        defer for (threads[0..spawned]) |thread| thread.join();
        for (active) |*w| {
            w.* = .{ .io = io, .base = base, .jobs = crates[0..n], .next = &next };
            threads[spawned] = try std.Thread.spawn(.{}, Worker.work, .{w});
            spawned += 1;
        }
    }
    for (active) |w| if (w.failure) |err| return err;
    return n;
}

const t = std.testing;
test "warm hit and parent lock" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = ".zig-cache/tmp/" ++ tmp.sub_path;
    const opts: FetchOptions = .{ .cache_root_override = root, .cargo_home_override = root };
    const repo = "gh/a/b/HEAD";
    try tmp.dir.createDirPath(t.io, repo ++ "/sub");
    try tmp.dir.writeFile(t.io, .{ .sub_path = repo ++ sentinel, .data = "" });
    const pkg = "registry/src/another-index/sample-1.0.0";
    try tmp.dir.createDirPath(t.io, pkg);
    try tmp.dir.writeFile(t.io, .{ .sub_path = pkg ++ "/Cargo.toml", .data = "" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = repo ++ "/Cargo.lock", .data = "[[package]]\nname = \"sample\"\nversion = \"1.0.0\"\nsource = \"registry+test\"" });
    const result = try resolve(t.allocator, t.io, .empty, (try parseRemoteSpec("gh:A/B/sub")).?, opts);
    defer t.allocator.free(result.path);
    defer t.allocator.free(result.repo_root);
    try t.expect(result.cache_hit and result.has_cargo_lock);
    try t.expectEqualStrings(root ++ "/" ++ repo ++ "/sub", result.path);
    try t.expectError(error.MissingSubpath, resolve(t.allocator, t.io, .empty, (try parseRemoteSpec("gh:a/b/missing")).?, opts));
}

test "remote spellings" {
    for ([_][3]S{
        .{ "gh:a/b", "HEAD", "" },
        .{ "gh:a/b@v1", "v1", "" },
        .{ "gh:a/b/c/d", "HEAD", "c/d" },
        .{ "gh:a/b@v1/c/d", "v1", "c/d" },
        .{ "github:a/b", "HEAD", "" },
        .{ "https://github.com/a/b.git", "HEAD", "" },
        .{ "https://github.com/a/b.git@v1/c/", "v1", "c" },
    }) |case| {
        const spec = (try parseRemoteSpec(case[0])).?;
        try t.expectEqualStrings("a", spec.owner);
        try t.expectEqualStrings("b", spec.repo);
        try t.expectEqualStrings(case[1], spec.ref);
        try t.expectEqualStrings(case[2], spec.subpath);
    }
    try t.expect(try parseRemoteSpec("./a") == null);
}

test "reject unsafe specs" {
    for ([_]S{
        "gh:",        "gh:/b",     "gh:a/",    "gh:a/b@",   "gh:a/b@.",   "gh:a/b@-x",   "gh:-a/b",    "gh:a/-b",
        "gh:../b",    "gh:a/b/..", "gh:a/b/.", "gh:a/b//x", "gh:a/b/",    "gh:a/b@a..b", "gh:a/b@a@b", "gh:a/b/x\\y",
        "gh:a/b/x;y", "gh:a/b|",   "gh:a/b&",  "gh:a/b$",   "gh:a/b\x60", "gh:a/b'",     "gh:a/b\"",   "gh:a/b c",
    }) |raw| try t.expectError(error.InvalidRemoteSpec, parseRemoteSpec(raw));
}

test "registry entries only" {
    const packages = "[[package]]\nname = \"local\"\n[[package]]\nsource = \"registry+test\"\nversion = \"1.0.0+meta\"\n";
    const crates = try parseLock(t.allocator, packages ++ "name = \"foo-bar\"");
    defer t.allocator.free(crates);
    defer for (crates) |c| t.allocator.free(c.id);
    try t.expectEqual(@as(usize, 1), crates.len);
    try t.expectEqualStrings("foo-bar-1.0.0+meta", crates[0].id);
    try t.expectError(error.InvalidCrate, parseLock(t.allocator, packages ++ "name = \"../bad\""));
}

test "cold fetch rejects unverified or foreign crates before downloading" {
    const pkg: Crate = .{ .name = "demo", .version = "1", .id = "demo-1", .source = "registry+test" };
    try t.expectError(error.MissingRegistryChecksum, fetchCrate(t.io, ".", pkg));
    var foreign = pkg;
    const digest: [64]u8 = @splat(48);
    foreign.checksum = &digest;
    try t.expectError(error.UnsupportedRegistry, fetchCrate(t.io, ".", foreign));
}
