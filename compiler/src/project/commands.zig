//! `blaze check`, `blaze build` and `blaze run` for a package on disk.
const std = @import("std");
const builtin = @import("builtin");
const project = @import("package.zig");
const files = @import("files.zig");
const report = @import("report.zig");
const Library = @import("library.zig").Library;
const Replay = @import("scripts.zig").Replay;
const checker = @import("../rust/check.zig");
const session = @import("../rust/session.zig");
const pool = @import("../fast/work_pool.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

/// A package with every body checked.
const Loaded = struct { dir: S, package: project.Package, db: *session.Database, report: checker.Report };

fn threads() !u32 {
    if (builtin.is_test) return 2;
    const value = @import("../store/os_fast.zig").envVar("BLAZE_JOBS") orelse return @intCast(try std.Thread.getCpuCount());
    const n = std.fmt.parseInt(u32, value, 10) catch return error.InvalidBlazeJobs;
    if (n == 0 or n > 64) return error.InvalidBlazeJobs;
    return n;
}

fn load(a: A, io: Io, given: S, workers: *pool.WorkPool, w: *Io.Writer) !Loaded {
    const backing = std.heap.smp_allocator;
    const dir = try Io.Dir.cwd().realPathFileAlloc(io, given, a);
    var cache = try project.registry(a, io);
    errdefer if (cache.last_missing) |name| w.print("not found among the fetched sources: {s}\n", .{name}) catch {};
    // Tests write packages that need no library.
    const lib: ?Library = if (builtin.is_test) null else try Library.load(a, backing, io, workers);
    var replay: ?Replay = if (builtin.is_test) null else try Replay.open(a, io, try files.corpus(a));
    defer if (replay) |*r| r.close();
    var p = try project.Package.open(a, if (lib) |*l| l else null, &cache, if (replay) |*r| r else null, .{ .dir = dir, .goal = .targets, .pool = workers });
    const db = try a.create(session.Database);
    db.* = try p.front.queries(@intCast(workers.threadCount()));
    return .{ .dir = dir, .package = p, .db = db, .report = try checker.program(a, backing, db, try p.crates(a), .{ .pool = workers }) };
}

/// 0 when every body was checked, 1 for an error, 2 when something was skipped.
pub fn check(io: Io, dir: S, w: *Io.Writer) !u8 {
    var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const lease = try pool.acquirePool(io, try threads());
    defer lease.release();
    const l = load(a, io, dir, lease.pool, w) catch |err| {
        try w.print("not checked: {s}: {t}\n", .{ dir, err });
        return 2;
    };
    try report.write(a, w, l.dir, std.fs.path.basename(l.dir), l.report);
    return l.report.status();
}

test "rust.check workspace checks all targets and dependencies, separating faults from gaps" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[workspace]\nmembers=['app']\nexclude=['dep']\n" });
    inline for (.{ "app", "dep" }) |name| {
        try tmp.dir.createDirPath(t.io, name ++ "/src");
        const deps = if (comptime std.mem.eql(u8, name, "app")) "[dependencies]\ndep={path='../dep'}\n" else "";
        try tmp.dir.writeFile(t.io, .{ .sub_path = name ++ "/Cargo.toml", .data = "[package]\nname='" ++ name ++ "'\nversion='1.0.0'\nedition='2021'\n" ++ deps });
    }
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() { dep::f(); }" });
    const Case = struct { src: []const u8, code: u8, text: []const u8 };
    for ([_]Case{
        .{ .src = "pub fn f() {}", .code = 0, .text = "" },
        .{ .src = "pub fn f() -> bool { 1u8 }", .code = 1, .text = "error[E0308]: this has type `u8`, but `bool` is expected here\n --> dep/src/lib.rs:1:22\n" },
        .{ .src = "pub fn f() { let x: u8; let y = x; }", .code = 1, .text = "error[E0381]: " },
        .{ .src = "pub fn f() {}", .code = 2, .text = "needs the output of its build script" },
    }) |case| {
        if (case.code == 2) try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/build.rs", .data = "fn main() {}" });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/src/lib.rs", .data = case.src });
        var out = Io.Writer.Allocating.init(a);
        errdefer std.debug.print("{s}", .{out.written()});
        try t.expectEqual(case.code, try check(t.io, root, &out.writer));
        if (case.code != 0) {
            try t.expect(std.mem.indexOf(u8, out.written(), "lib.rs") != null);
            try t.expect(std.mem.indexOf(u8, out.written(), case.text) != null);
        }
    }
}
