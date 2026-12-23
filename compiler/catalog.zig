//! A folder names one pinned GitHub binary. Only the user supplies arguments.
const std = @import("std");
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;

const Package = struct {
    repo: S,
    commit: S,
    path: S,
    bin: S,
    summary: S,
    maintainers: []const u64,

    fn validate(p: Package) !void {
        var parts = std.mem.splitScalar(u8, p.repo, '/');
        const owner = parts.first();
        const repo = parts.next() orelse return error.InvalidRepo;
        if (parts.next() != null or !name(owner, 39, "-") or !name(repo, 100, "._-")) return error.InvalidRepo;
        if (p.commit.len != 40) return error.ExpectedFullCommit;
        for (p.commit) |c| if (!(std.ascii.isDigit(c) or (c >= 'a' and c <= 'f'))) return error.ExpectedFullCommit;
        if (p.path.len > 1024) return error.InvalidPath;
        if (p.path.len > 0) {
            var folders = std.mem.splitScalar(u8, p.path, '/');
            while (folders.next()) |part| if (!name(part, 255, "._-")) return error.InvalidPath;
        }
        if (!name(p.bin, 128, "_-")) return error.InvalidBin;
        if (p.summary.len == 0 or p.summary.len > 120 or std.mem.trim(u8, p.summary, " ").len != p.summary.len) return error.InvalidSummary;
        for (p.summary) |c| if (c < 32 or c > 126) return error.InvalidSummary;
        if (p.maintainers.len > 32) return error.TooManyMaintainers;
        for (p.maintainers, 0..) |id, i| {
            if (id == 0 or id > 9007199254740991) return error.InvalidGitHubId;
            if (std.mem.findScalar(u64, p.maintainers[0..i], id) != null) return error.DuplicateMaintainer;
        }
    }
};

fn name(s: S, max: usize, extra: S) bool {
    if (s.len == 0 or s.len > max or !std.ascii.isAlphanumeric(s[0])) return false;
    for (s) |c| if (!std.ascii.isAlphanumeric(c) and std.mem.findScalar(u8, extra, c) == null) return false;
    return true;
}

fn slug(s: S) bool {
    if (!name(s, 64, "-") or !std.ascii.isLower(s[0]) or s[s.len - 1] == '-' or std.mem.find(u8, s, "--") != null) return false;
    for (s) |c| if (std.ascii.isUpper(c)) return false;
    return true;
}

fn load(a: A, io: Io, root: std.Io.Dir, key: S) !Package {
    var dir = try root.openDir(io, key, .{ .iterate = true, .follow_symlinks = false });
    defer dir.close(io);
    var it = dir.iterate();
    const entry = try it.next(io) orelse return error.MissingPackage;
    if (entry.kind != .file or !std.mem.eql(u8, entry.name, "package.json") or try it.next(io) != null) return error.ExpectedOnlyPackageJson;
    const bytes = try dir.readFileAlloc(io, "package.json", a, .limited(16384));
    const p = try std.json.parseFromSliceLeaky(Package, a, bytes, .{});
    try p.validate();
    return p;
}

pub fn main(init: std.process.Init) !void {
    var text: std.ArrayList(u8) = .empty;
    try emit(init.arena.allocator(), init.io, "pkgs", &text);
}

/// Embed a sorted snapshot. Never load a catalog from the runner's working directory.
pub fn emit(a: A, io: Io, path: S, text: *std.ArrayList(u8)) !void {
    var root = try Io.Dir.cwd().openDir(io, path, .{ .iterate = true, .follow_symlinks = false });
    defer root.close(io);
    var keys: std.ArrayList(S) = .empty;
    var it = root.iterate();
    while (try it.next(io)) |e| {
        if (e.kind != .directory or !slug(e.name)) return error.ExpectedLowercasePackageFolder;
        try keys.append(a, try a.dupe(u8, e.name));
    }
    std.mem.sort(S, keys.items, {}, struct {
        fn less(_: void, x: S, y: S) bool {
            return std.mem.lessThan(u8, x, y);
        }
    }.less);
    var seen: std.StringHashMapUnmanaged(S) = .empty;
    try text.appendSlice(a, "pub const packages = [_]struct { name: []const u8, spec: []const u8, bin: []const u8, summary: []const u8 }{\n");
    for (keys.items) |key| {
        const p = load(a, io, root, key) catch |err| {
            std.debug.print("pkgs/{s}/package.json: {s}\n", .{ key, @errorName(err) });
            return err;
        };
        const identity = try std.fmt.allocPrint(a, "{s}/{s}/{s}", .{ try std.ascii.allocLowerString(a, p.repo), p.path, p.bin });
        const slot = try seen.getOrPut(a, identity);
        if (slot.found_existing) {
            std.debug.print("pkgs/{s} duplicates pkgs/{s}\n", .{ key, slot.value_ptr.* });
            return error.DuplicateBinary;
        }
        slot.value_ptr.* = key;
        const slash: S = if (p.path.len == 0) "" else "/";
        try text.print(a, ".{{ .name = \"{s}\", .spec = \"github:{s}@{s}{s}{s}\", .bin = \"{s}\", .summary = \"{f}\" }},\n", .{ key, p.repo, p.commit, slash, p.path, p.bin, std.zig.fmtString(p.summary) });
    }
    try text.appendSlice(a, "};\n");
}

test "catalog admits only stable names, pinned sources and distinct account IDs" {
    const t = std.testing;
    for ([_]S{ "", "foo--bar", "Foo", "1x", "foo-", "../x", "--help" }) |s| try t.expect(!slug(s));
    try t.expect(slug("rust-tool2"));
    var p: Package = .{ .repo = "user/repo", .commit = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", .path = "tools/foo", .bin = "foo", .summary = "Example", .maintainers = &.{1} };
    try p.validate();
    p.maintainers = &.{ 1, 1 };
    try t.expectError(error.DuplicateMaintainer, p.validate());
    p.maintainers = &.{};
    p.path = "../foo";
    try t.expectError(error.InvalidPath, p.validate());
    p.path = "";
    p.bin = "--allow";
    try t.expectError(error.InvalidBin, p.validate());
    p.bin = "foo";
    p.commit = "main";
    try t.expectError(error.ExpectedFullCommit, p.validate());
}

test "catalog emits sorted pins and refuses extra package files" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const path = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "zed", "abc" }) |key| {
        try tmp.dir.createDirPath(t.io, key);
        const json = try std.fmt.allocPrint(a,
            \\{{"repo":"upstream/project","path":"tools/sub","commit":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","bin":"{s}","summary":"Tool","maintainers":[]}}
        , .{key});
        try tmp.dir.writeFile(t.io, .{ .sub_path = try std.fs.path.join(a, &.{ key, "package.json" }), .data = json });
    }
    var entries: std.ArrayList(u8) = .empty;
    try emit(a, t.io, path, &entries);
    const first = std.mem.find(u8, entries.items, "\"abc\"") orelse return error.NoFirst;
    const second = std.mem.find(u8, entries.items, "\"zed\"") orelse return error.NoSecond;
    try t.expect(first < second);
    try t.expect(std.mem.find(u8, entries.items, "github:upstream/project@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/tools/sub") != null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "abc/setup", .data = "" });
    try t.expectError(error.ExpectedOnlyPackageJson, emit(a, t.io, path, &entries));
}
