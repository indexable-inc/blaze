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
        try s.symbols.init(s.arena.allocator());
        errdefer s.symbols.deinit();
        s.crate = try s.build(0, "sample", source, edition, &.{});
    }

    /// Another crate, which depends on `crate`. It lives as long as the sample.
    pub fn user(s: *Sample, source: Str, edition: ids.Edition) !front.Crate {
        return s.build(1, "user", source, edition, &.{.{ .name = "sample", .crate = &s.crate }});
    }

    fn build(
        s: *Sample,
        id: u32,
        name: Str,
        source: Str,
        edition: ids.Edition,
        deps: []const front.Dependency,
    ) !front.Crate {
        const a = s.arena.allocator();
        return front.build(a, .{
            .symbols = &s.symbols,
            .id = @fromBackingInt(id),
            .name = name,
            .file = source,
            .read = read,
            .edition = edition,
            .deps = try a.dupe(front.Dependency, deps),
        });
    }

    pub fn deinit(s: *Sample) void {
        s.symbols.deinit();
        s.arena.deinit();
    }

    /// For an `errdefer`: the source and what is wrong with it.
    pub fn print(s: *const Sample) void {
        printCrate(&s.crate);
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
    try expectFaults(&sample.crate, want);
}

/// Compares the codes of the faults of `crate`, in their order, and prints the crate if they differ.
pub fn expectFaults(crate: *const front.Crate, want: []const Code) !void {
    errdefer printCrate(crate);
    const faults = crate.faults();
    try testing.expectEqual(want.len, faults.len);
    for (want, faults) |code, fault| try testing.expectEqual(code, fault.code);
}

fn printCrate(crate: *const front.Crate) void {
    debug.print("{s}\n", .{crate.options.file});
    for (crate.faults()) |f| debug.print("{t} {s}\n", .{ f.code, f.text });
}
