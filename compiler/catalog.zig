//! A folder of packages/ with a `package.bl` names one pinned GitHub binary. The others hold source and are skipped.
//! Only the user supplies arguments. Verify the upstream owner, commit, manifest and binary source independently of the
//! metadata. Compare pins on updates. Get consent before listing maintainers. Include the exact pin, platform,
//! sandboxed smoke command and result in the PR. Labels grant no access or merge rights. For selection changes, give a
//! catalog entry, directory and workspace member the same name and different outputs. Check which runs for each
//! spelling.
const std = @import("std");
const remote = @import("src/rust/package/gh_fetch.zig");
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const ArrayList = std.ArrayList;
const ascii = std.ascii;
const debug = std.debug;
const mem = std.mem;

const Package = struct {
    source: S,
    bin: S = "",
    summary: S,

    fn parse(p: Package) !remote.RemoteSpec {
        if (!mem.startsWith(u8, p.source, "github:")) return error.ExpectedGitHubSource;
        const spec = try remote.parseRemoteSpec(p.source) orelse return error.ExpectedGitHubSource;
        if (!name(spec.owner, 39, "-") or !name(spec.repo, 100, "._-")) return error.InvalidRepo;
        if (!remote.isCommit(spec.ref)) return error.ExpectedFullCommit;
        if (spec.subpath.len > 1024) return error.InvalidPath;
        if (spec.subpath.len > 0) {
            var folders = mem.splitScalar(u8, spec.subpath, '/');
            while (folders.next()) |part| if (!name(part, 255, "._-")) return error.InvalidPath;
        }
        if (p.bin.len != 0 and !name(p.bin, 128, "_-")) return error.InvalidBin;
        if (p.summary.len == 0 or p.summary.len > 120 or mem.trim(u8, p.summary, " ").len != p.summary.len) {
            return error.InvalidSummary;
        }
        for (p.summary) |c| if (c < 32 or c > 126) return error.InvalidSummary;
        return spec;
    }
};

fn name(s: S, max: usize, extra: S) bool {
    if (s.len == 0 or s.len > max or !ascii.isAlphanumeric(s[0])) return false;
    for (s) |c| if (!ascii.isAlphanumeric(c) and mem.findScalar(u8, extra, c) == null) return false;
    return true;
}

fn slug(s: S) bool {
    if (!name(s, 64, "-") or !ascii.isLower(s[0]) or s[s.len - 1] == '-' or mem.find(u8, s, "--") != null) return false;
    for (s) |c| if (ascii.isUpper(c)) return false;
    return true;
}

/// Null where package.bl only has facts about source in its folder.
fn literal(a: A, bytes: S) !?Package {
    var why: S = "";
    const p = @import("src/rust/package/package_file.zig").parse(a, bytes, &why) catch |err| {
        if (why.len != 0 and !@import("builtin").is_test) debug.print("{s}\n", .{why});
        return err;
    };
    if (p.source == null) {
        if (p.bin != null) return error.MissingSource;
        return null;
    }
    if (p.features.len + p.default.len + p.@"test".len != 0) return error.FactsOfPinnedPackage;
    return .{ .source = p.source.?, .summary = p.summary orelse return error.MissingSummary, .bin = p.bin orelse "" };
}

fn owners(data: S) !void {
    var ids: [32]u64 = undefined;
    var count: usize = 0;
    var lines = mem.splitScalar(u8, mem.cutSuffix(u8, data, "\n") orelse data, '\n');
    while (lines.next()) |line| {
        const digits = if (lines.index != null or mem.endsWith(u8, data, "\n"))
            mem.cutSuffix(u8, line, "\r") orelse line
        else
            line;
        if (count == ids.len) return error.TooManyMaintainers;
        if (digits.len == 0 or digits[0] == '0') return error.InvalidGitHubId;
        for (digits) |c| if (!ascii.isDigit(c)) return error.InvalidGitHubId;
        const id = try std.fmt.parseUnsigned(u64, digits, 10);
        if (id > 9007199254740991) return error.InvalidGitHubId;
        if (mem.findScalar(u64, ids[0..count], id) != null) return error.DuplicateMaintainer;
        ids[count] = id;
        count += 1;
    }
}

fn load(a: A, io: Io, root: Io.Dir, key: S) !Package {
    var dir = try root.openDir(io, key, .{ .iterate = true, .follow_symlinks = false });
    defer dir.close(io);
    var it = dir.iterate();
    var pkg: ?Package = null;
    while (try it.next(io)) |entry| {
        if (entry.kind != .file) return error.ExpectedRegularFile;
        if (mem.eql(u8, entry.name, "package.bl")) {
            pkg = try literal(a, try dir.readFileAlloc(io, "package.bl", a, .limited(package_limit)));
        } else if (mem.eql(u8, entry.name, "maintainers")) {
            try owners(try dir.readFileAlloc(io, "maintainers", a, .limited(1024)));
        } else return error.UnexpectedPackageFile;
    }
    return pkg orelse error.MissingPackage;
}

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    const list = args.len == 2 and mem.eql(u8, args[1], "--tsv");
    if (!list and args.len != 1) return error.Usage;
    var text: ArrayList(u8) = .empty;
    try generate(a, init.io, "packages", &text, list);
    if (list) try Io.File.stdout().writeStreamingAll(init.io, text.items);
}

pub fn emit(a: A, io: Io, path: S, text: *ArrayList(u8)) !void {
    try generate(a, io, path, text, false);
}

const package_limit = 64 << 10;

fn pinned(a: A, io: Io, root: Io.Dir, key: S) !bool {
    var dir = try root.openDir(io, key, .{ .follow_symlinks = false });
    defer dir.close(io);
    const bytes = dir.readFileAlloc(io, "package.bl", a, .limited(package_limit)) catch |err|
        return if (err == error.FileNotFound) false else err;
    return try literal(a, bytes) != null;
}

/// Embed a sorted snapshot. Never load a catalog from the runner's working directory.
fn generate(a: A, io: Io, path: S, text: *ArrayList(u8), list: bool) !void {
    var root = try Io.Dir.cwd().openDir(io, path, .{ .iterate = true, .follow_symlinks = false });
    defer root.close(io);
    var keys: ArrayList(S) = .empty;
    var it = root.iterate();
    while (try it.next(io)) |e| {
        if (e.kind != .directory) continue;
        const pin = pinned(a, io, root, e.name) catch |err| {
            debug.print("packages/{s}: {s}\n", .{ e.name, @errorName(err) });
            return err;
        };
        if (!pin) continue;
        if (!slug(e.name)) return error.ExpectedLowercasePackageFolder;
        try keys.append(a, try a.dupe(u8, e.name));
    }
    mem.sort(S, keys.items, {}, struct {
        fn less(_: void, x: S, y: S) bool {
            return mem.lessThan(u8, x, y);
        }
    }.less);
    var seen: std.StringHashMapUnmanaged(S) = .empty;
    if (!list) {
        try text.appendSlice(
            a,
            "pub const packages = [_]struct { name: []const u8, spec: []const u8, bin: []const u8, summary: []const u8 }{\n",
        );
    }
    for (keys.items) |key| {
        const p = load(a, io, root, key) catch |err| {
            debug.print("packages/{s}: {s}\n", .{ key, @errorName(err) });
            return err;
        };
        const spec = p.parse() catch |err| {
            debug.print("packages/{s}: {s}\n", .{ key, @errorName(err) });
            return err;
        };
        const bin = if (p.bin.len == 0) key else p.bin;
        const identity = try std.fmt.allocPrint(a, "{s}/{s}/{s}/{s}", .{
            try ascii.allocLowerString(a, spec.owner),
            try ascii.allocLowerString(a, spec.repo),
            spec.subpath,
            bin,
        });
        const slot = try seen.getOrPut(a, identity);
        if (slot.found_existing) {
            debug.print("packages/{s} duplicates packages/{s}\n", .{ key, slot.value_ptr.* });
            return error.DuplicateBinary;
        }
        slot.value_ptr.* = key;
        if (list) {
            try text.print(a, "{s}\t{s}/{s}\t{s}\t{s}\t{s}\n", .{
                key,
                spec.owner,
                spec.repo,
                spec.ref,
                spec.subpath,
                bin,
            });
            continue;
        }
        try text.print(a, ".{{ .name = \"{s}\", .spec = \"{s}\", .bin = \"{s}\", .summary = \"{f}\" }},\n", .{
            key,                          p.source, bin,
            std.zig.fmtString(p.summary),
        });
    }
    if (!list) try text.appendSlice(a, "};\n");
}

test "catalog admits only stable names, pinned sources and distinct account IDs" {
    const t = std.testing;
    for ([_]S{ "", "foo--bar", "Foo", "1x", "foo-", "../x", "--help" }) |s| try t.expect(!slug(s));
    try t.expect(slug("rust-tool2"));
    var p: Package = .{
        .source = "github:user/repo@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/tools/foo",
        .bin = "foo",
        .summary = "Example",
    };
    _ = try p.parse();
    try owners("1\n2\n");
    try owners("1\r\n2\r\n");
    try t.expectError(error.InvalidGitHubId, owners("1\n\n"));
    try t.expectError(error.InvalidGitHubId, owners("1\r"));
    try t.expectError(error.DuplicateMaintainer, owners("1\n1"));
    try t.expectError(error.InvalidGitHubId, owners("0"));
    p.source = "github:user/repo@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/../foo";
    try t.expectError(error.InvalidRemoteSpec, p.parse());
    p.source = "github:user/repo@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    p.bin = "--allow";
    try t.expectError(error.InvalidBin, p.parse());
    p.bin = "foo";
    p.source = "github:user/repo@main";
    try t.expectError(error.ExpectedFullCommit, p.parse());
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
        const record = try std.fmt.allocPrint(a,
            \\source: "github:upstream/project@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/tools/sub", summary: "Tool {s}"
        , .{key});
        try tmp.dir.writeFile(t.io, .{ .sub_path = try std.fs.path.join(a, &.{ key, "package.bl" }), .data = record });
    }
    var entries: ArrayList(u8) = .empty;
    try emit(a, t.io, path, &entries);
    const first = mem.find(u8, entries.items, "\"abc\"") orelse return error.NoFirst;
    const second = mem.find(u8, entries.items, "\"zed\"") orelse return error.NoSecond;
    try t.expect(first < second);
    try t.expect(mem.find(
        u8,
        entries.items,
        "github:upstream/project@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/tools/sub",
    ) != null);
    // A package with its source here is no pin.
    try tmp.dir.createDirPath(t.io, "local_one/src");
    entries.clearRetainingCapacity();
    try emit(a, t.io, path, &entries);
    try t.expect(mem.find(u8, entries.items, "local_one") == null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "abc/setup", .data = "" });
    try t.expectError(error.UnexpectedPackageFile, emit(a, t.io, path, &entries));
}

test "catalog accepts one bare record" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fields = "source: \"github:owner/repo@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\", summary: \"Example\"";
    const valid = fields;
    const p = (try literal(a, valid)).?;
    try t.expect(try literal(a, "summary: \"Source is here\"") == null);
    try t.expectError(error.FactsOfPinnedPackage, literal(a, fields ++ ", default: [\"x\"]"));
    try t.expectEqualStrings("github:owner/repo@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", p.source);
    try t.expectEqualStrings("Example", p.summary);
    try t.expectEqualStrings("", p.bin);
    try t.expectError(error.DuplicateField, literal(a, fields ++ ", summary: \"Again\""));
    try t.expectError(error.ExpectedString, literal(a, fields ++ ", bin: choose()"));
    try t.expectError(error.ExpectedComma, literal(a, fields ++ " bin: \"x\""));
    try t.expectError(error.InvalidBin, literal(a, fields ++ ", bin: \"\""));
    try t.expectError(error.ExpectedRecord, literal(a, "Other { " ++ fields ++ " }"));
    try t.expectError(error.ExpectedComma, literal(a, valid ++ "; run()"));
}

test "catalog TSV defaults the binary to the folder name" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "tool");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "tool/package.bl", .data =
        \\source: "github:owner/repo@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/apps/cli", summary: "Example"
    });
    var tsv: ArrayList(u8) = .empty;
    try generate(a, t.io, try tmp.dir.realPathFileAlloc(t.io, ".", a), &tsv, true);
    try t.expectEqualStrings("tool\towner/repo\taaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\tapps/cli\ttool\n", tsv.items);
}
