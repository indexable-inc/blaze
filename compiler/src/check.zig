const std = @import("std");
const Io = std.Io;

pub fn command(a: std.mem.Allocator, io: Io, dir: []const u8, w: *Io.Writer) !u8 {
    const jobs: u32 = if (@import("builtin").is_test) 2 else if (@import("store/os_fast.zig").envVar("BLAZE_JOBS")) |value| blk: {
        const n = std.fmt.parseInt(u32, value, 10) catch return error.InvalidBlazeJobs;
        if (n == 0 or n > 64) return error.InvalidBlazeJobs;
        break :blk n;
    } else @intCast(try std.Thread.getCpuCount());
    return @import("ladder/names.zig").runStage(a, io, &.{dir}, 0, null, jobs, false, .check, true, w) catch |err| {
        try w.print("{s}: {s}\n", .{ dir, @errorName(err) });
        return 2;
    };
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
        .{ .src = "pub fn f() -> bool { 1u8 }", .code = 1, .text = "mismatched_types" },
        .{ .src = "pub fn f() { let x: u8; let y = x; }", .code = 1, .text = "uninitialized" },
        .{ .src = "pub fn f() {}", .code = 2, .text = "build outputs" },
    }) |case| {
        if (case.code == 2) try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/build.rs", .data = "fn main() {}" });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/src/lib.rs", .data = case.src });
        var out = Io.Writer.Allocating.init(a);
        errdefer std.debug.print("{s}", .{out.written()});
        try t.expectEqual(case.code, try command(a, t.io, root, &out.writer));
        if (case.code != 0) {
            try t.expect(std.mem.indexOf(u8, out.written(), "lib.rs") != null);
            try t.expect(std.mem.indexOf(u8, out.written(), case.text) != null);
        }
    }
}
