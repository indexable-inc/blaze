const std = @import("std");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const path = std.fs.path;
const now = @import("../accel/platform.zig").now;
const Meter = @import("../fast/meter.zig").Meter;
const Front = @import("../rust/front.zig");
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const os_fast = @import("../fast/os_fast.zig");

const sources = @import("../rust/package/source_files.zig");
pub const Reader = sources.Reader;
pub const Witness = sources.Witness;
pub const enter = sources.enter;
pub const again = sources.again;

/// Readies a thread of `Plan.all`.
const Entry = struct {
    reader: Reader,
    pub fn enter(e: Entry) void {
        _ = sources.enter(e.reader);
    }
    pub fn leave(_: Entry) void {
        _ = sources.enter(null);
    }
};

/// Builds every crate that the plan needs, in the plan's order when there is no pool.
/// Returns the instructions that took; with a pool, also whatever else the process did meanwhile.
pub fn build(plan: *Front.Plan, front: anytype, reader: Reader, pool: ?*WorkPool) !u64 {
    const total = Meter.start(if (pool == null) .thread else .process);
    const previous = enter(reader);
    defer _ = enter(previous);
    if (pool) |p| {
        try plan.all(front, p, Reader.read, Entry{ .reader = reader }, null);
        // This thread took part too, and left with no reader.
        _ = enter(reader);
    }
    while (true) {
        const start = now();
        const meter = Meter.start(.thread);
        _ = try plan.next(front, Reader.read) orelse return total.spent();
        const ns = &plan.ns[plan.cursor - 1];
        if (ns.* != 0) continue;
        ns.* = @max(1, now() - start);
        plan.instructions[plan.cursor - 1] = meter.spent();
    }
}

/// Builds the units that `part` marks, before the others.
pub fn some(plan: *Front.Plan, front: anytype, reader: Reader, pool: *WorkPool, part: []const bool) !void {
    const previous = enter(reader);
    defer _ = enter(previous);
    try plan.all(front, pool, Reader.read, Entry{ .reader = reader }, part);
}

pub fn hasFile(io: Io, file: []const u8) !bool {
    const stat = Io.Dir.cwd().statFile(io, file, .{ .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return stat.kind == .file;
}

/// Published sources, their index and the outputs of their build scripts.
pub fn corpus(a: A) !S {
    const home = os_fast.home() orelse return error.MissingHome;
    return path.join(a, &.{ home, ".blaze", "corpus" });
}
