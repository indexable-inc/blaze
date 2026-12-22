//! Flow consumes each typed body while its scratch arena is still live.
const std = @import("std");
const rust = @import("../rust/mod.zig");
const ladder = @import("mod.zig");
const names = @import("names.zig");
const S = []const u8;
const A = std.mem.Allocator;

pub const Counts = struct {
    fault: ?rust.flow.Fault = null,
    known: usize = 0,
    typed: usize = 0,
    lowered: usize = 0,
    nodes: usize = 0,
    ns: u64 = 0,
    instructions: u64 = 0,
    success_ns: u64 = 0,

    pub fn total(self: Counts) usize {
        return self.known;
    }

    pub fn done(self: Counts) usize {
        return self.lowered;
    }

    pub fn add(self: *Counts, other: Counts) void {
        inline for (.{ "known", "typed", "lowered", "nodes", "ns", "instructions", "success_ns" }) |key| @field(self, key) += @field(other, key);
    }

    pub fn print(self: Counts, w: *std.Io.Writer, wall: u64, threads: usize) !void {
        try w.print("flow: {d} known bodies, {d} typed, {d} lowered and validated, {d} nodes, {d:.3} M nodes/s per core on successes\n", .{ self.known, self.typed, self.lowered, self.nodes, ladder.rate(self.nodes, self.success_ns) });
        try w.print("wall {d:.1} ms on {d} threads\n", .{ @as(f64, @floatFromInt(wall)) / 1e6, threads });
    }
};

pub fn run(a: A, io: std.Io, roots: []const S, opts: ladder.Options, w: *std.Io.Writer) !u8 {
    if (opts.oracle or opts.all_files) return error.FlowRequiresPackageRoots;
    return names.runStage(a, io, roots, opts.top, opts.names_root, opts.jobs, opts.unlocked, opts.target, .flow, opts.failures, w);
}
