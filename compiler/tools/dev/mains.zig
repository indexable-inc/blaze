//! Heavy work waits here instead of draining the battery or pushing the person's programs into swap.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev mains                     return when this Mac has mains power and memory to spare; call it before a built ladder
    \\  BATTERY=1 goes on without mains power, MEMORY=0 without looking at memory. MEMORY: the GB that must be free of
    \\  programs' data (default: 24, or a third of a smaller Mac). On other systems it returns at once.
    \\
;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 0) return error.Usage;
    try wait(d);
    return .ok;
}

pub fn wait(d: *Dev) !void {
    if (builtin.os.tag != .macos) return;
    const total = try std.process.totalSystemMemory() >> 30;
    const need = try d.number("MEMORY") orelse @min(24, total / 3);
    var told = false;
    while (try reason(d, total, need)) |why| {
        if (!told) try d.note("mains: {s}\n", .{why});
        told = true;
        // Not all in the same second, so that the first to go on is seen by the next.
        var random: [1]u8 = undefined;
        d.io.random(&random);
        try d.sleep(10 + random[0] % 20);
    }
}

fn reason(d: *Dev, total: u64, need: u64) !?S {
    if (!d.isSet("BATTERY")) {
        const power = try d.text(.{ .argv = &.{ "/usr/bin/pmset", "-g", "batt" } });
        var lines = r.lines(power);
        if (r.has(lines.first(), "Battery Power")) {
            return "on battery, waiting for power before heavy work (BATTERY=1 to go on)";
        }
    }
    if (need == 0) return null;
    const spare = total -| (try used(try d.text(.{ .argv = &.{"/usr/bin/vm_stat"} })) >> 30);
    if (spare >= need) return null;
    return try d.fmt("{d} GB of memory to spare, waiting for {d} before heavy work (MEMORY=0 to go on)", .{
        spare,
        need,
    });
}

/// The bytes of programs' own data, the kernel's and what is compressed; cached files give way.
fn used(stat: S) !u64 {
    const size = try std.fmt.parseInt(u64, r.between(stat, "page size of ", " ") orelse return error.UnknownVmStat, 10);
    var pages: u64 = 0;
    for ([_]S{ "\nAnonymous pages:", "\nPages wired down:", "\nPages occupied by compressor:" }) |name| {
        const count = r.between(stat, name, ".") orelse return error.UnknownVmStat;
        pages += try std.fmt.parseInt(u64, std.mem.trim(u8, count, " "), 10);
    }
    return pages * size;
}

test "used memory is what does not give way" {
    const stat =
        \\Mach Virtual Memory Statistics: (page size of 16384 bytes)
        \\Pages free:                               10.
        \\Pages wired down:                          3.
        \\Anonymous pages:                           4.
        \\Pages occupied by compressor:              5.
    ;
    try std.testing.expectEqual(12 * 16384, try used(stat));
    try std.testing.expectError(error.UnknownVmStat, used("Pages free: 1."));
}
