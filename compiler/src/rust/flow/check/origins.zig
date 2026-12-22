//! Only mixed-origin bodies need a forward pass. Store the reaching loans
//! at exits and before kills, so backwards liveness can undo each write.
const std = @import("std");
const g = @import("../graph.zig");
const Loan = @import("borrow.zig").Loan;
const Edge = struct { target: usize, next: ?usize };
const Block = struct { next: ?usize = null, seen: bool = false, queued: bool = false };

pub const State = struct {
    loans: std.ArrayList(Loan) = .empty,
    exits: []u64 = &.{},
    before: []u64 = &.{},

    pub fn restore(self: State, s: anytype, index: usize) void {
        const width = s.carriers.items.len;
        for (s.carriers.items, self.exits[index * width ..][0..width]) |local, set| s.locals[@backingInt(local)].origins = set;
    }

    pub fn solve(self: *State, s: anytype) !void {
        const a = s.a;
        const width = s.carriers.items.len;
        const n = s.blocks.len;
        const size = try std.math.mul(usize, n, width);
        const entries = try a.alloc(u64, size);
        @memset(entries, 0);
        self.exits = try a.alloc(u64, size);
        self.before = try a.alloc(u64, s.events.items.len);
        const blocks = try a.alloc(Block, n);
        @memset(blocks, .{});
        const edges = try a.alloc(Edge, s.edges.items.len);
        for (s.blocks, 0..) |block, i| {
            var pred = block.pred;
            while (pred) |j| {
                const edge = s.edges.items[j];
                edges[j] = .{ .target = i, .next = blocks[edge.to].next };
                blocks[edge.to].next = j;
                pred = edge.next;
            }
        }
        for (s.carriers.items) |l| {
            const c = s.locals[@backingInt(l)];
            if (c.captures != null or c.loan.?.indirect or c.loan.?.kind == .two_phase) return error.GapMixedReborrow;
        }
        const gen = try a.alloc(u64, s.events.items.len);
        @memset(gen, 0);
        for (s.events.items, 0..) |event, i| {
            if (event.access != .write or event.source == null) continue;
            const c = s.locals[@backingInt(event.local)];
            if (c.loan == null) continue;
            const src = s.events.items[event.source.?];
            switch (src.access) {
                .shared, .mutable, .unique => {
                    if (self.loans.items.len == 64) return error.GapMixedLoanCount;
                    gen[i] = @as(u64, 1) << @intCast(self.loans.items.len);
                    try self.loans.append(a, .{ .root = src.local, .path = src.path, .kind = c.loan.?.kind, .indirect = false });
                },
                .move, .read => if (s.locals[@backingInt(src.local)].loan == null or src.indirect or src.path != @backingInt(src.local)) return error.GapMixedSource,
                else => return error.GapMixedSource,
            }
        }
        try s.work.append(a, 0);
        blocks[0].seen = true;
        while (s.work.pop()) |i| {
            blocks[i].queued = false;
            const out = self.exits[i * width ..][0..width];
            @memcpy(out, entries[i * width ..][0..width]);
            const block = s.blocks[i];
            for (s.events.items[block.first..block.end], block.first..) |ev, j| {
                const c = s.locals[@backingInt(ev.local)];
                if (c.loan == null) continue;
                self.before[j] = out[c.slot];
                switch (ev.access) {
                    .live, .dead => out[c.slot] = 0,
                    .write => {
                        const src = s.events.items[ev.source orelse return error.GapMixedSource];
                        out[c.slot] = if (gen[j] != 0) gen[j] else out[s.locals[@backingInt(src.local)].slot];
                    },
                    else => {},
                }
            }
            var next = blocks[i].next;
            while (next) |j| {
                const to = edges[j].target;
                var changed = !blocks[to].seen;
                for (entries[to * width ..][0..width], out) |*dst, v| {
                    changed = changed or v & ~dst.* != 0;
                    dst.* |= v;
                }
                blocks[to].seen = true;
                if (changed and !blocks[to].queued) {
                    blocks[to].queued = true;
                    try s.work.append(a, to);
                }
                next = edges[j].next;
            }
        }
    }
};
