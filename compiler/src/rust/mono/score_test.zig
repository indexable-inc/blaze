const std = @import("std");
const ladder = @import("../../ladder/mod.zig");

test "rust.mono code rung scores shared demands once in a package" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "sample"
        \\version = "0.1.0"
        \\edition = "2024"
        \\[lib]
        \\path = "root.rs"
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "root.rs", .data =
        \\fn leaf() -> i32 { 37 }
        \\pub fn left() -> i32 { leaf() }
        \\pub fn right() -> i32 { leaf() }
    });
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var out = std.Io.Writer.Allocating.init(a);
    errdefer std.debug.print("{s}", .{out.written()});
    try t.expectEqual(0, try ladder.command(a, t.io, &.{ root, "--rung=code", "--jobs=1" }, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "3 instances") != null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "root.rs", .data =
        \\fn broken() -> i32 { false }
        \\fn leaf() -> i32 { 37 }
        \\pub fn left() -> i32 { leaf() }
        \\pub fn right() -> i32 { leaf() }
    });
    out = std.Io.Writer.Allocating.init(a);
    try t.expectEqual(1, try ladder.command(a, t.io, &.{ root, "--rung=code", "--jobs=1", "--failures" }, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "4 demands, 3 instances") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "broken token") != null);
}
