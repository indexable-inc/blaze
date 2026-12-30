//! What a run may use, as the driver tells its worker.
const std = @import("std");
const fmt = std.fmt;
const mem = std.mem;
const testing = std.testing;

/// The worker's first argument is these numbers in this order. `bounded` in `worker.c` reads them too.
pub const Bounds = struct {
    /// Seconds of the processor.
    cpu: u64,
    /// Bytes of one written file.
    file: u64,
    /// Nanoseconds without work, and of the clock.
    wall: u64,
    all: u64,
    /// Resident bytes.
    memory: u64,
    processes: u64,
    /// Bytes that have to be ready before the run starts, beside those that the machine keeps for other programs.
    awaited_bytes: u64,
    spare_bytes: u64,

    pub const processes_max: u64 = 1024;

    pub fn valid(b: Bounds) bool {
        return b.processes >= 1 and b.processes <= processes_max and b.awaited_bytes <= b.memory;
    }

    pub fn text(b: Bounds, a: mem.Allocator) ![:0]const u8 {
        std.debug.assert(b.valid());
        return fmt.allocPrintSentinel(a, "{d},{d},{d},{d},{d},{d},{d},{d}", .{
            b.cpu,
            b.file,
            b.wall,
            b.all,
            b.memory,
            b.processes,
            b.awaited_bytes,
            b.spare_bytes,
        }, 0);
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
};

test "rust.host.bounds a worker reads what the driver wrote" {
    const bounds: Bounds = .{
        .cpu = 1,
        .file = 2,
        .wall = 3,
        .all = 4,
        .memory = 8,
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
