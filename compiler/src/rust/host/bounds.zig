//! What a run may use, as the driver tells its worker.
const std = @import("std");
const fmt = std.fmt;
const mem = std.mem;
const assert = std.debug.assert;
const testing = std.testing;
const time = std.time;

/// The worker's first argument is these numbers in this order. `bounded` in `worker.c` reads them too.
pub const Bounds = struct {
    /// Of the processor.
    cpu_s: u64,
    /// Of one written file.
    file_bytes: u64,
    /// Without work, and of the clock.
    wall_ns: u64,
    all_ns: u64,
    /// Resident.
    memory_bytes: u64,
    processes: u64,
    /// What has to be ready before the run starts, beside what the machine keeps for other programs.
    awaited_bytes: u64,
    spare_bytes: u64,

    pub const processes_max: u64 = 1024;

    pub fn valid(b: Bounds) bool {
        return b.processes >= 1 and b.processes <= processes_max and b.awaited_bytes <= b.memory_bytes;
    }

    pub fn text(b: Bounds, a: mem.Allocator) ![:0]const u8 {
        assert(b.valid());
        return fmt.allocPrintSentinel(a, "{d},{d},{d},{d},{d},{d},{d},{d}", b, 0);
    }

    /// Null for what `text` never writes.
    pub fn parse(given: []const u8) ?Bounds {
        var b: Bounds = undefined;
        var parts = mem.splitScalar(u8, given, ',');
        inline for (comptime std.meta.fieldNames(Bounds)) |name| {
            @field(b, name) = fmt.parseInt(u64, parts.next() orelse return null, 10) catch return null;
        }
        return if (parts.next() == null and b.valid()) b else null;
    }

    /// The one that ended a run, with its size. Null when none did.
    pub fn met(b: Bounds, a: mem.Allocator, term: std.process.Child.Term) !?[]const u8 {
        return switch (term) {
            .exited => |code| switch (code) {
                73 => try fmt.allocPrint(a, "the limit of {d} s without work, or {d} s of the clock", .{
                    b.wall_ns / time.ns_per_s,
                    b.all_ns / time.ns_per_s,
                }),
                74 => try fmt.allocPrint(a, "the limit of {d} MiB of memory", .{b.memory_bytes >> 20}),
                75 => try fmt.allocPrint(
                    a,
                    "this machine had no room for more processes or memory; a run like this starts once {d} MiB are " ++
                        "ready, {d} of them for other programs",
                    .{ (b.awaited_bytes + b.spare_bytes) >> 20, b.spare_bytes >> 20 },
                ),
                76 => try fmt.allocPrint(a, "the limit of {d} processes", .{b.processes}),
                78 => try fmt.allocPrint(a, "the limit of {d} s of the processor", .{b.cpu_s}),
                79 => try fmt.allocPrint(a, "the limit of {d} MiB for one file", .{b.file_bytes >> 20}),
                else => null,
            },
            else => null,
        };
    }
};

test "rust.host.bounds a worker reads what the driver wrote" {
    const bounds: Bounds = .{
        .cpu_s = 1,
        .file_bytes = 2,
        .wall_ns = 3,
        .all_ns = 4,
        .memory_bytes = 8,
        .processes = 6,
        .awaited_bytes = 7,
        .spare_bytes = 5,
    };
    const text = try bounds.text(testing.allocator);
    defer testing.allocator.free(text);
    // As `worker.c` reads it.
    try testing.expectEqualStrings("1,2,3,4,8,6,7,5", text);
    try testing.expectEqual(bounds, Bounds.parse(text));
    for ([_][]const u8{
        "",                "1,1,1,1,1,16,1",     "1,1,1,1,1,16,1,1,1", "1,1,1,1,1,x,1,1",
        "1,1,1,1,1,0,1,1", "1,1,1,1,1,1025,1,1", "1,1,1,1,1,16,2,1",
    }) |bad| try testing.expectEqual(null, Bounds.parse(bad));
}

test "rust.host.bounds a run that met one is told which" {
    const bounds: Bounds = .{
        .cpu_s = 600,
        .file_bytes = 64 << 20,
        .wall_ns = 180 * time.ns_per_s,
        .all_ns = 3600 * time.ns_per_s,
        .memory_bytes = 4 << 30,
        .processes = 256,
        .awaited_bytes = 2 << 30,
        .spare_bytes = 1 << 30,
    };
    for ([_]struct { u8, ?[]const u8 }{
        .{ 0, null },
        .{ 73, "the limit of 180 s without work, or 3600 s of the clock" },
        .{ 74, "the limit of 4096 MiB of memory" },
        .{
            75,
            "this machine had no room for more processes or memory; a run like this starts once 3072 MiB are ready, " ++
                "1024 of them for other programs",
        },
        .{ 76, "the limit of 256 processes" },
        .{ 78, "the limit of 600 s of the processor" },
        .{ 79, "the limit of 64 MiB for one file" },
    }) |case| {
        const said = try bounds.met(testing.allocator, .{ .exited = case[0] });
        defer if (said) |text| testing.allocator.free(text);
        try testing.expectEqualDeep(case[1], said);
    }
}
