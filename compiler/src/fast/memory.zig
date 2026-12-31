//! How much memory the machine has, and how much of it is free.
const std = @import("std");
const Io = std.Io;
const os = @import("builtin").os.tag;
const t = std.testing;

/// Bytes of memory of this machine, or of the container that has a `/proc/meminfo` of its own.
pub fn total(io: Io) (Io.Cancelable || std.fmt.ParseIntError || std.process.TotalSystemMemoryError)!u64 {
    return try rowOfSystem(io, "MemTotal:") orelse std.process.totalSystemMemory();
}

/// What Linux says of its memory under this name. Null on other systems and where it does not say.
fn rowOfSystem(io: Io, name: []const u8) !?u64 {
    if (os != .linux) return null;
    var buffer: [4096]u8 = undefined;
    const text = Io.Dir.cwd().readFile(io, "/proc/meminfo", &buffer) catch |err| switch (err) {
        error.Canceled => return error.Canceled,
        else => return null,
    };
    return rowBytes(text, name);
}

fn rowBytes(text: []const u8, name: []const u8) !?u64 {
    var lines = std.mem.tokenizeScalar(u8, text, '\n');
    while (lines.next()) |line| {
        if (!std.mem.startsWith(u8, line, name)) continue;
        var words = std.mem.tokenizeScalar(u8, line[name.len..], ' ');
        return try std.math.mul(u64, try std.fmt.parseInt(u64, words.next() orelse return null, 10), 1024);
    }
    return null;
}

/// Bytes that the system can give to programs without taking them from others. Half of all where it does not say.
pub fn available(io: Io) !u64 {
    if (try rowOfSystem(io, "MemAvailable:")) |free_bytes| return free_bytes;
    const all = try total(io);
    if (os == .macos) {
        var percent: c_int = 0;
        var size: usize = @sizeOf(c_int);
        if (std.c.sysctlbyname("kern.memorystatus_level", &percent, &size, null, 0) == 0 and
            percent >= 0 and
            percent <= 100)
        {
            return atPercent(all, @intCast(percent));
        }
    }
    return all / 2;
}

fn atPercent(all: u64, percent: u8) u64 {
    return @intCast(@as(u128, all) * percent / 100);
}

test "fast.memory a quarter of the machine is enough to start a worker" {
    try t.expectEqual(2 << 30, atPercent(8 << 30, 25));
    try t.expectEqual(1, atPercent(7, 25));
    try t.expectEqual(std.math.maxInt(u64), atPercent(std.math.maxInt(u64), 100));
}

test "fast.memory says the memory of the machine in bytes" {
    const text = "MemTotal:       16 kB\nMemFree:         4 kB\nMemAvailable:    8 kB\n";
    try t.expectEqual(16384, try rowBytes(text, "MemTotal:"));
    try t.expectEqual(8192, try rowBytes(text, "MemAvailable:"));
    try t.expectEqual(null, try rowBytes(text, "SwapFree:"));
    try t.expect(try available(t.io) <= try total(t.io));
}
