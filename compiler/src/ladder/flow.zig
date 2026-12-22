//! Flow consumes each typed body while its scratch arena is still live.
const std = @import("std");
const rust = @import("../rust/mod.zig");
const now = @import("../accel/platform.zig").now;
const ladder = @import("mod.zig");
const names = @import("names.zig");
const Meter = @import("meter.zig").Meter;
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

    pub fn lower(c: *Counts, a: A, ts: rust.ty.Types, q: *rust.session.Database.Worker, cache: *rust.flow.Cache, d: rust.ids.Def, h: *const rust.hir.Body, t: *const rust.typed.Typed) !?S {
        c.typed += 1;
        const start = now();
        const meter = Meter.start(.thread);
        defer {
            c.ns += now() - start;
            c.instructions += meter.spent();
        }
        const output = switch (q.kind(d)) {
            .fn_, .assoc_fn => blk: {
                const sig = try q.signature(d);
                const args = ts.items(ts.get(sig.sig).sig.tys);
                break :blk args[args.len - 1].term();
            },
            .const_, .assoc_const, .anon_const, .static => try q.typeOf(d),
            else => return error.UnexpectedBodyOwner,
        };
        const erased = try rust.types.fold.erase(ts, output);
        const edition = q.db.crates[d.crate].options.edition;
        const result = try rust.flow.runWithItems(a, ts, q, cache, h, t, erased, edition, true);
        if (result == .fault) {
            c.fault = result.fault;
            return @tagName(result.fault.code);
        }
        c.success_ns += now() - start;
        c.nodes += t.expr_ty.len + t.pat_ty.len;
        c.lowered += 1;
        return null;
    }
};

pub fn run(a: A, io: std.Io, roots: []const S, opts: ladder.Options, w: *std.Io.Writer) !u8 {
    if (opts.oracle or opts.all_files) return error.FlowRequiresPackageRoots;
    return names.runStage(a, io, roots, opts.top, opts.names_root, opts.jobs, opts.unlocked, .flow, opts.failures, w);
}
