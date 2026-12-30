const std = @import("std");
const ids = @import("../ids.zig");
const front = @import("crate.zig");
const heap = std.heap;
const Str = []const u8;

pub const Sample = struct {
    arena: heap.ArenaAllocator,
    symbols: front.Symbols,
    crate: front.Crate,

    pub fn init(s: *Sample, source: Str, edition: ids.Edition) !void {
        s.arena = .init(std.testing.allocator);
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

    fn read(_: std.mem.Allocator, source: Str) anyerror!Str {
        return source;
    }
};
