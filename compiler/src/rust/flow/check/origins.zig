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

test "rust.flow direct loans cross blocks through aliases and end on last use" {
    const Origin = @import("../../body/hir.zig").Origin;
    const Fault = @import("../fault.zig").Fault;
    const check = @import("borrow.zig").check;
    const origin: Origin = .{ .place = .{ .buffer = @fromBackingInt(0), .node = @fromBackingInt(0) }, .token = @fromBackingInt(0) };
    const x = g.Place.of(@fromBackingInt(1));
    const r = g.Place.of(@fromBackingInt(2));
    const alias = g.Place.of(@fromBackingInt(3));
    const gl = try std.testing.allocator.create(@import("../../types/ty.zig").Global);
    defer std.testing.allocator.destroy(gl);
    try gl.init(std.testing.allocator);
    defer gl.deinit();
    const ts: @import("../../types/ty.zig").Types = .{ .global = gl };
    const Code = @FieldType(Fault, "code");
    const Case = struct { target: g.Place = .of(@fromBackingInt(1)), reborrow: bool = false, kind: g.BorrowKind, access: g.Statement, last_use_first: bool = false, expected: ?Code };
    const write: g.Statement = .{ .assign = .{ .place = x, .value = .{ .use = .{ .constant = .{ .ty = .unit, .value = .zero_sized } } } } };
    const read: g.Statement = .{ .fake_read = .{ .cause = .let, .place = x } };
    const use: g.Statement = .{ .fake_read = .{ .cause = .let, .place = alias } };
    const first: g.Place = .{ .local = x.local, .path = .{ .len = 1 } };
    const second: g.Place = .{ .local = x.local, .path = .{ .start = 1, .len = 1 } };
    const through: g.Place = .{ .local = r.local, .path = .{ .start = 2, .len = 1 } };
    const pair = try ts.make(.{ .tuple = .{ .elems = try ts.list(&.{ .of(.ty, .unit), .of(.ty, .unit) }) } });
    for ([_]Case{
        .{ .target = first, .kind = .mutable, .access = .{ .fake_read = .{ .cause = .let, .place = second } }, .expected = null },
        .{ .target = first, .kind = .mutable, .access = .{ .fake_read = .{ .cause = .let, .place = first } }, .expected = .borrowed_use },
        .{ .target = first, .kind = .mutable, .access = read, .expected = .borrowed_use },
        .{ .reborrow = true, .kind = .mutable, .access = read, .expected = .borrowed_use },
        .{ .reborrow = true, .kind = .mutable, .access = read, .last_use_first = true, .expected = null },
        .{ .reborrow = true, .kind = .shared, .access = read, .expected = null },
        .{ .reborrow = true, .kind = .shared, .access = write, .expected = .borrowed_assign },
        .{ .kind = .unique_capture, .access = read, .expected = .borrowed_use },
        .{ .kind = .unique_capture, .access = write, .last_use_first = true, .expected = null },
        .{ .kind = .mutable, .access = read, .expected = .borrowed_use },
        .{ .kind = .shared, .access = read, .expected = null },
        .{ .kind = .shared, .access = write, .expected = .borrowed_assign },
        .{ .kind = .shared, .access = write, .last_use_first = true, .expected = null },
        .{ .kind = .shared, .access = .{ .storage_dead = x.local }, .expected = .dangling },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const ref = try ts.make(.{ .ref = .{ .ty = .unit, .mutability = if (case.kind == .mutable) .mut else .not, .region = .re_erased } });
        const local: g.LocalInfo = .{ .ty = .unit, .mutable = true, .origin = origin };
        const root: g.LocalInfo = .{ .ty = if (case.target.path.len != 0) pair else .unit, .mutable = case.kind != .unique_capture, .origin = origin };
        const carrier: g.LocalInfo = .{ .ty = ref, .mutable = false, .origin = origin };
        const b: g.Body = .{
            .phase = .built,
            .owner = .fromRaw(1),
            .args = 1,
            .locals = &.{ local, root, carrier, carrier },
            .blocks = &.{
                .{ .statements = .{ .len = 2 }, .origin = origin, .terminator = .{ .goto = @fromBackingInt(1) } },
                .{ .statements = .{ .start = 2, .len = 2 }, .origin = origin, .terminator = .{ .goto = @fromBackingInt(2) } },
                .{ .statements = .{ .start = 4, .len = 1 }, .origin = origin, .terminator = .unreachable_ },
            },
            .statements = &.{
                .{ .assign = .{ .place = r, .value = .{ .ref = .{ .region = @fromBackingInt(1), .kind = case.kind, .place = case.target } } } },
                if (case.reborrow) .{ .assign = .{ .place = alias, .value = .{ .ref = .{ .region = @fromBackingInt(2), .kind = case.kind, .place = through } } } } else .{ .assign = .{ .place = alias, .value = .{ .use = .{ .move = r } } } },
                .{ .storage_dead = r.local },
                if (case.last_use_first) use else case.access,
                if (case.last_use_first) case.access else use,
            },
            .statement_origins = &@as([5]Origin, @splat(origin)),
            .projections = &.{ .{ .field = .{ .index = 0, .ty = .unit } }, .{ .field = .{ .index = 1, .ty = .unit } }, .deref },
            .operands = &.{},
            .targets = &.{},
            .promoted = &.{},
            .asms = &.{},
            .annotations = &.{},
        };
        const result = try check(arena.allocator(), &b, null, false, .{}, null, null);
        try std.testing.expectEqual(case.expected, if (result) |f| @as(?Code, f.code) else null);
        if (case.kind == .shared and !case.reborrow and case.expected == null) {
            var suspended = b;
            const blocks = try arena.allocator().dupe(g.BlockInfo, b.blocks);
            suspended.blocks = blocks;
            blocks[1].terminator = .{ .yield = .{ .value = .{ .constant = .{ .ty = .unit, .value = .zero_sized } }, .resume_at = @fromBackingInt(2), .resume_arg = .of(.ret), .on_drop = null } };
            const answer = check(arena.allocator(), &suspended, ts, false, .{}, null, null);
            if (case.last_use_first) try std.testing.expect(try answer == null) else try std.testing.expectError(error.SuspendedLoan, answer);
        }
    }
}
