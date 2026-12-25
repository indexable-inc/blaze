//! Makes a library directory for Zig that is the given one, by links, but for std/mem/Allocator.zig.
//!   zig_lib LIB ALLOCATOR.zig OUT
//! A checked build fills memory with 0xaa when it is allocated and when it is freed, so that a read of either is found.
//! Our memory is mostly large lists that grow, and to fill all of it took a tenth of the time of a score. Only the
//! start of an allocation is filled here: a wrong read further on is not found. The tests use Zig's own library.
const std = @import("std");
const S = []const u8;
const fs = std.fs;
const mem = std.mem;
const testing = std.testing;

const limit = "256";
const file = "Allocator.zig";
/// The bytes that each fill takes: every line of the file that fills must be one of these, once.
const fills = [_]S{ "byte_ptr[0..byte_count]", "old_byte_slice", "bytes" };
const lengths = [_]S{ "byte_count", "old_byte_slice.len", "bytes.len" };
const starts = [_]S{ "byte_ptr", "old_byte_slice", "bytes" };

fn limited(a: mem.Allocator, source: S) !S {
    var out = source;
    for (fills, lengths, starts) |fill, length, start| {
        const old = try std.fmt.allocPrint(a, "    @memset({s}, undefined);\n", .{fill});
        if (mem.count(u8, out, old) != 1) return error.UnknownFill;
        const new = try std.fmt.allocPrint(a, "    @memset({s}[0..@min({s}, {s})], undefined);\n", .{
            start,
            length,
            limit,
        });
        out = try mem.replaceOwned(u8, a, out, old, new);
    }
    if (mem.count(u8, out, "@memset(") != fills.len) return error.UnknownFill;
    return out;
}

/// `out`/`path` holds a link to each thing in `lib`/`path` but `except`.
fn link(a: mem.Allocator, io: std.Io, lib: S, out: S, path: S, except: S) !void {
    const from = try fs.path.join(a, &.{ lib, path });
    const to = try fs.path.join(a, &.{ out, path });
    const cwd = std.Io.Dir.cwd();
    try cwd.createDirPath(io, to);
    var dir = try cwd.openDir(io, from, .{ .iterate = true });
    defer dir.close(io);
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (mem.eql(u8, entry.name, except)) continue;
        try cwd.symLink(
            io,
            try fs.path.join(a, &.{ from, entry.name }),
            try fs.path.join(a, &.{ to, entry.name }),
            .{},
        );
    }
}

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    if (args.len != 4) return error.ExpectedLibraryAllocatorAndOutput;
    const cwd = std.Io.Dir.cwd();
    const lib = try cwd.realPathFileAlloc(init.io, args[1], a);
    try link(a, init.io, lib, args[3], "", "std");
    try link(a, init.io, lib, args[3], "std", "mem");
    try link(a, init.io, lib, args[3], "std/mem", file);
    const source = try cwd.readFileAlloc(init.io, args[2], a, .limited(1 << 20));
    try cwd.writeFile(init.io, .{
        .sub_path = try fs.path.join(a, &.{ args[3], "std/mem", file }),
        .data = try limited(a, source),
    });
}

test "each fill of the library is limited, and a library with another fill is refused" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const known =
        \\    @memset(byte_ptr[0..byte_count], undefined);
        \\    @memset(old_byte_slice, undefined);
        \\    @memset(bytes, undefined);
        \\
    ;
    try testing.expectEqualStrings(
        \\    @memset(byte_ptr[0..@min(byte_count, 256)], undefined);
        \\    @memset(old_byte_slice[0..@min(old_byte_slice.len, 256)], undefined);
        \\    @memset(bytes[0..@min(bytes.len, 256)], undefined);
        \\
    , try limited(a, known));
    try testing.expectError(error.UnknownFill, limited(a, known ++ "    @memset(more, undefined);\n"));
    try testing.expectError(error.UnknownFill, limited(a, known[1..]));
}
