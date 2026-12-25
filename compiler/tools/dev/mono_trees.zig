//! How fast one process compiles a tree of functions from nothing, and that it makes each instance once.
const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev mono-trees                compile trees of 31, 511 and 4,095 functions, each in a new process; check their counts
    \\  Needs `zig build -Doptimize=ReleaseFast`. No program that it makes runs.
    \\
;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 0) return error.Usage;
    const dir = try d.scratch();
    defer d.discard(dir);
    const entry = try d.read(try d.path(&.{ d.compiler, "src", "rust", "mono", "entry.rs" }));
    const before, const after = std.mem.cut(u8, entry, "leaf() }") orelse return error.EntryWithoutLeaf;
    const source = try d.path(&.{ dir, "tree.rs" });
    for ([_]u6{ 5, 9, 12 }) |levels| {
        const count = (@as(usize, 1) << levels) - 1;
        var out: std.Io.Writer.Allocating = .init(d.a);
        try out.writer.print("{s}branch0() }}{s}", .{ before, after });
        for (0..count) |i| {
            // Every last branch asks for the same leaf.
            if (2 * i + 1 < count) {
                try out.writer.print(
                    "fn branch{d}() -> i32 {{ if true {{ branch{d}() }} else {{ branch{d}() }} }}\n",
                    .{ i, 2 * i + 1, 2 * i + 2 },
                );
            } else {
                try out.writer.print("fn branch{d}() -> i32 {{ leaf() }}\n", .{i});
            }
        }
        try d.write(source, out.written());
        const said = try d.text(.{ .argv = &.{
            try d.path(&.{ d.compiler, "zig-out", "bin", "blaze" }),
            "mono",
            source,
            "-o",
            try d.path(&.{ dir, "tree" }),
        } });
        try d.say("{d} bytes, {s}\n", .{ out.written().len, said });
        // The entry and the leaf too.
        for ([_]S{
            try d.fmt("{d} instances", .{count + 2}),
            try d.fmt("longest demand chain {d},", .{levels + 2}),
        }) |fact| {
            if (r.has(said, fact)) continue;
            try d.note("mono-trees: expected {s}\n", .{fact});
            return .fail;
        }
    }
    return .ok;
}
