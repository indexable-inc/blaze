const std = @import("std");
const ids = @import("../ids.zig");
const front = @import("crate.zig");
const Code = @import("defs.zig").Code;
const heap = std.heap;
const testing = std.testing;
const debug = std.debug;
const Str = []const u8;

/// A crate of one file, given as its text, for the tests of names. `crate` points to `symbols`, so do not move it after
/// `init`.
pub const Sample = struct {
    arena: heap.ArenaAllocator,
    symbols: front.Symbols,
    crate: front.Crate,

    pub fn init(s: *Sample, source: Str, edition: ids.Edition) !void {
        s.arena = .init(testing.allocator);
        errdefer s.arena.deinit();
        const a = s.arena.allocator();
        try s.symbols.init(a);
        errdefer s.symbols.deinit();
        s.crate = try front.build(a, .{
            .symbols = &s.symbols,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = source,
            .read = read,
            .edition = edition,
        });
    }

    pub fn deinit(s: *Sample) void {
        s.symbols.deinit();
        s.arena.deinit();
    }

    /// For an `errdefer`: the source and what is wrong with it.
    pub fn print(s: *const Sample) void {
        debug.print("{s}\n", .{s.crate.options.file});
        for (s.crate.faults()) |f| debug.print("{t} {s}\n", .{ f.code, f.text });
    }

    fn read(_: std.mem.Allocator, source: Str) anyerror!Str {
        return source;
    }
};

/// Builds `source` and compares the codes of its faults, in their order.
pub fn expectCodes(source: Str, edition: ids.Edition, want: []const Code) !void {
    var sample: Sample = undefined;
    try sample.init(source, edition);
    defer sample.deinit();
    errdefer sample.print();
    const faults = sample.crate.faults();
    try testing.expectEqual(want.len, faults.len);
    for (want, faults) |code, fault| try testing.expectEqual(code, fault.code);
}
