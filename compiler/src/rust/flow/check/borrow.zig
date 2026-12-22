//! A direct loan is live where a carrier can still be used before being
//! overwritten. Solve backwards, then replay with per-root counters so a
//! conflict test never scans the outstanding loans.
const std = @import("std");
const g = @import("../graph.zig");
const Fault = @import("../fault.zig").Fault;
const Origin = @import("../../body/hir.zig").Origin;
const Ty = @import("../../types/ty.zig").Ty;
const A = std.mem.Allocator;

const Loan = struct {
    root: g.Local,
    kind: g.BorrowKind,
};
const Counts = struct {
    total: usize = 0,
    exclusive: usize = 0,
    reserved: usize = 0,

    fn adjust(c: *Counts, kind: g.BorrowKind, add: bool) void {
        if (add) c.total += 1 else c.total -= 1;
        switch (kind) {
            .mutable, .unique_capture => if (add) {
                c.exclusive += 1;
            } else {
                c.exclusive -= 1;
            },
            .two_phase => if (add) {
                c.reserved += 1;
            } else {
                c.reserved -= 1;
            },
            .shared, .fake => {},
        }
    }
};
const Carrier = struct {
    loan: ?Loan = null,
    slot: usize = 0,
    next: ?usize = null,
    unknown_source: bool = false,
};
const Link = struct { to: usize, next: ?usize };
const Access = enum { read, move, write, live, dead, shared, mutable, reserve, argument, activate, indirect_write };
const Event = struct { origin: Origin, local: g.Local, access: Access };
const Block = struct {
    pred: ?usize = null,
    seen: bool = false,
    queued: bool = false,
    first: usize = 0,
    end: usize = 0,
    out: []u64 = &.{},
};

const Analysis = struct {
    a: A,
    b: *const g.Body,
    locals: []Carrier,
    blocks: []Block,
    events: std.ArrayList(Event) = .empty,
    edges: std.ArrayList(Link) = .empty,
    aliases: std.ArrayList(Link) = .empty,
    carriers: std.ArrayList(g.Local) = .empty,
    work: std.ArrayList(usize) = .empty,
    current: usize = 0,
    origin: Origin,

    fn propagate(s: *Analysis, local: g.Local, loan: Loan) !void {
        const c = &s.locals[@backingInt(local)];
        if (c.unknown_source) return error.MixedLoanOrigins;
        if (c.loan) |old| {
            if (old.root != loan.root or old.kind != loan.kind) return error.MixedLoanOrigins;
            return;
        }
        c.loan = loan;
        c.slot = s.carriers.items.len;
        try s.carriers.append(s.a, local);
    }

    fn event(s: *Analysis, local: g.Local, access: Access) !void {
        try s.events.append(s.a, .{ .origin = s.origin, .local = local, .access = access });
    }

    fn place(s: *Analysis, p: g.Place, access: Access) !void {
        for (s.b.projection(p)) |proj| switch (proj) {
            .index => |i| try s.event(i, .read),
            .deref => {
                if (access == .move) return error.MoveThroughReference;
                if (access == .write) return s.event(p.local, .indirect_write);
            },
            .field, .downcast, .constant_index, .subslice => {},
        };
        if (p.path.len != 0 and access == .write) return error.ProjectedLoanWrite;
        try s.event(p.local, access);
    }

    fn operand(s: *Analysis, op: g.Operand) !void {
        switch (op) {
            .constant => {},
            .copy => |p| try s.place(p, .read),
            .move => |p| try s.place(p, .move),
        }
    }

    fn assign(s: *Analysis, dest: g.Place, value: g.Rvalue) !void {
        const local = dest.local;
        switch (value) {
            .ref => |r| {
                if (r.place.path.len != 0 or dest.path.len != 0) return error.ProjectedLoan;
                const access: Access = switch (r.kind) {
                    .mutable => .mutable,
                    .shared => .shared,
                    .two_phase => .reserve,
                    .fake, .unique_capture => return error.CaptureOrGuardLoan,
                };
                try s.event(r.place.local, access);
                try s.propagate(local, .{ .root = r.place.local, .kind = r.kind });
            },
            .use => |op| {
                switch (op) {
                    .copy, .move => |p| if (p.path.len == 0) {
                        if (dest.path.len != 0) return error.ProjectedLoanWrite;
                        const c = &s.locals[@backingInt(p.local)];
                        try s.aliases.append(s.a, .{ .to = @backingInt(local), .next = c.next });
                        c.next = s.aliases.items.len - 1;
                    },
                    .constant => if (dest.path.len == 0) {
                        s.locals[@backingInt(local)].unknown_source = true;
                    },
                }
                try s.operand(op);
            },
            inline .binary, .unchecked, .checked => |op| {
                try s.operand(op.lhs);
                try s.operand(op.rhs);
            },
            .unary => |op| try s.operand(op.value),
            .discriminant => |p| try s.place(p, .read),
            .size_of, .align_of, .runtime_check => {},
            .aggregate => |ag| {
                if (ag.fields.len != 0) return error.AggregateLoan;
            },
            .repeat, .raw_ref, .thread_local, .cast => return error.IndirectLoan,
        }
        try s.place(dest, .write);
    }

    fn edge(s: *Analysis, target: g.Block) !void {
        const index = @backingInt(target);
        const t = &s.blocks[index];
        try s.edges.append(s.a, .{ .to = s.current, .next = t.pred });
        t.pred = s.edges.items.len - 1;
        if (!t.seen) {
            try s.work.append(s.a, index);
            t.seen = true;
        }
    }

    fn unwind(s: *Analysis, u: g.Unwind) !void {
        if (u == .cleanup) try s.edge(u.cleanup);
    }

    fn collect(s: *Analysis, block: g.BlockInfo) !void {
        const r = block.statements;
        for (s.b.statements[r.start..][0..r.len], s.b.statement_origins[r.start..][0..r.len]) |stmt, origin| {
            s.origin = origin;
            switch (stmt) {
                .assign => |v| try s.assign(v.place, v.value),
                .storage_dead => |l| try s.event(l, .dead),
                .storage_live => |l| try s.event(l, .live),
                .assume => |op| try s.operand(op),
                .mention => |p| try s.place(p, .read),
                .fake_read => |f| try s.place(f.place, .read),
                .ascribe, .copy_nonoverlapping, .set_discriminant => return error.IndirectLoan,
            }
        }
        s.origin = block.origin;
        switch (block.terminator) {
            .goto => |t| try s.edge(t),
            .switch_int => |sw| {
                try s.operand(sw.value);
                for (s.b.targets[sw.targets.start..][0..sw.targets.len]) |t| try s.edge(t.block);
                if (sw.otherwise) |t| try s.edge(t);
            },
            .assert => |v| {
                try s.operand(v.cond);
                try s.edge(v.target);
                try s.unwind(v.unwind);
            },
            .call => |v| {
                try s.operand(v.callee);
                const args = s.b.operands[v.args.start..][0..v.args.len];
                if (args.len != 0) switch (args[0]) {
                    .move, .copy => |p| try s.event(p.local, .activate),
                    .constant => {},
                };
                for (args, 0..) |op, index| switch (op) {
                    .move, .copy => |p| {
                        if (p.path.len != 0) return error.ProjectedLoanArgument;
                        if (index != 0) try s.event(p.local, .argument);
                        try s.operand(op);
                    },
                    .constant => {},
                };
                if (v.dest.path.len != 0) return error.ProjectedLoanWrite;
                const ty = s.b.locals[@backingInt(v.dest.local)].ty;
                if (@backingInt(ty) > @backingInt(Ty.unit)) return error.CallResultRegions;
                try s.event(v.dest.local, .write);
                if (v.target) |t| try s.edge(t);
                try s.unwind(v.unwind);
            },
            .drop => |v| {
                try s.place(v.place, .move);
                try s.edge(v.target);
                try s.unwind(v.unwind);
            },
            .false_edge => |e| {
                try s.edge(e.real);
                try s.edge(e.imaginary);
            },
            .false_unwind => |e| {
                try s.edge(e.real);
                try s.unwind(e.unwind);
            },
            .return_, .unwind_resume, .unwind_terminate, .unreachable_ => {},
            .yield, .asm_, .tail_call => return error.SuspendedLoan,
        }
    }

    fn resolve(s: *Analysis) !void {
        var index: usize = 0;
        while (index < s.carriers.items.len) : (index += 1) {
            const c = s.locals[@backingInt(s.carriers.items[index])];
            var next = c.next;
            while (next) |i| {
                const link = s.aliases.items[i];
                try s.propagate(@fromBackingInt(@as(u32, @intCast(link.to))), c.loan.?);
                next = link.next;
            }
        }
        for (s.locals) |c| {
            if (c.loan) |loan| {
                if (c.unknown_source) return error.MixedLoanOrigins;
                if (s.locals[@backingInt(loan.root)].loan != null) return error.NestedLoan;
            }
            var next = c.next;
            while (next) |i| {
                const link = s.aliases.items[i];
                if (c.loan == null and s.locals[link.to].loan != null) return error.MixedLoanOrigins;
                next = link.next;
            }
        }
    }

    fn transfer(s: *Analysis, events: []const Event, bits: []u64, counts: ?[]Counts) !?Fault {
        var i = events.len;
        while (i != 0) {
            i -= 1;
            const ev = events[i];
            const id = @backingInt(ev.local);
            const c = s.locals[id];
            if (c.loan) |loan| {
                const add = switch (ev.access) {
                    .write, .live, .dead => false,
                    .read, .move, .mutable, .reserve, .shared, .argument, .activate, .indirect_write => true,
                };
                const mask = @as(u64, 1) << @as(u6, @truncate(c.slot));
                const word = &bits[c.slot / 64];
                if ((word.* & mask != 0) != add) {
                    word.* ^= mask;
                    if (counts) |cs| cs[@backingInt(loan.root)].adjust(loan.kind, add);
                }
            }
            const cs = counts orelse continue;
            const n = cs[id];
            const code: ?@FieldType(Fault, "code") = switch (ev.access) {
                .live, .dead => if (n.total != 0) .dangling else null,
                .write => if (id == 0 and c.loan != null) .escape else if (n.total != 0) .borrowed_assign else null,
                .move => if (n.total != 0) .borrowed_move else null,
                .read => if (n.exclusive != 0) .borrowed_use else null,
                .shared => if (n.exclusive != 0) .conflict else null,
                .reserve, .mutable => if (!s.b.locals[id].mutable) .borrow_mut else if (n.exclusive + n.reserved != 0) .double_mut else if (ev.access == .mutable and n.total != 0) .conflict else null,
                .activate => if (c.loan) |l| (if (l.kind == .two_phase and cs[@backingInt(l.root)].total > 1) .conflict else null) else null,
                .indirect_write => if (c.loan) |l| (if (l.kind == .shared) return error.WriteThroughShared else null) else return error.IndirectLoan,
                .argument => if (c.loan != null and c.loan.?.kind == .two_phase) return error.NonReceiverReservation else null,
            };
            if (code) |v| return .{ .code = v, .origin = ev.origin };
        }
        return null;
    }

    fn run(s: *Analysis) !?Fault {
        s.blocks[0].seen = true;
        try s.work.append(s.a, 0);
        while (s.work.pop()) |i| {
            s.current = i;
            const start = s.events.items.len;
            try s.collect(s.b.blocks[i]);
            s.blocks[i].first = start;
            s.blocks[i].end = s.events.items.len;
        }
        try s.resolve();
        const width = (s.carriers.items.len + 63) / 64;
        const words = try std.math.mul(usize, width, s.blocks.len);
        const sets = try s.a.alloc(u64, words);
        @memset(sets, 0);
        const bits = try s.a.alloc(u64, width);
        for (s.blocks, 0..) |*block, i| {
            if (!block.seen) continue;
            block.out = sets[i * width ..][0..width];
            block.queued = true;
            try s.work.append(s.a, i);
        }
        while (s.work.pop()) |i| {
            const block = &s.blocks[i];
            block.queued = false;
            @memcpy(bits, block.out);
            _ = try s.transfer(s.events.items[block.first..block.end], bits, null);
            var next = block.pred;
            while (next) |j| {
                const link = s.edges.items[j];
                const pred = &s.blocks[link.to];
                var changed = false;
                for (pred.out, bits) |*out, in| {
                    changed = changed or (in & ~out.* != 0);
                    out.* |= in;
                }
                if (changed and !pred.queued) {
                    pred.queued = true;
                    try s.work.append(s.a, link.to);
                }
                next = link.next;
            }
        }
        const counts = try s.a.alloc(Counts, s.locals.len);
        @memset(counts, .{});
        for (s.blocks) |block| {
            if (!block.seen) continue;
            @memcpy(bits, block.out);
            s.seed(bits, counts, true);
            if (try s.transfer(s.events.items[block.first..block.end], bits, counts)) |fault| return fault;
            s.seed(bits, counts, false);
        }
        return null;
    }

    fn seed(s: *Analysis, bits: []const u64, counts: []Counts, add: bool) void {
        for (bits, 0..) |word, i| {
            var w = word;
            while (w != 0) : (w &= w - 1) {
                const local = s.carriers.items[64 * i + @ctz(w)];
                const loan = s.locals[@backingInt(local)].loan.?;
                counts[@backingInt(loan.root)].adjust(loan.kind, add);
            }
        }
    }
};

pub fn check(a: A, b: *const g.Body) !?Fault {
    for (b.statements) |stmt| {
        if (stmt == .assign and stmt.assign.value == .ref) break;
    } else return null;

    const locals = try a.alloc(Carrier, b.locals.len);
    @memset(locals, .{});
    for (locals[1..][0..b.args]) |*c| c.unknown_source = true;
    const blocks = try a.alloc(Block, b.blocks.len);
    @memset(blocks, .{});
    var s: Analysis = .{ .a = a, .b = b, .blocks = blocks, .locals = locals, .origin = b.blocks[0].origin };
    return s.run();
}

test "rust.flow direct loans cross blocks through aliases and end on last use" {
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
    const Case = struct { kind: g.BorrowKind, access: g.Statement, last_use_first: bool = false, expected: ?Code };
    const write: g.Statement = .{ .assign = .{ .place = x, .value = .{ .use = .{ .constant = .{ .ty = .unit, .value = .zero_sized } } } } };
    const read: g.Statement = .{ .fake_read = .{ .cause = .let, .place = x } };
    const use: g.Statement = .{ .fake_read = .{ .cause = .let, .place = alias } };
    for ([_]Case{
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
        const carrier: g.LocalInfo = .{ .ty = ref, .mutable = false, .origin = origin };
        const b: g.Body = .{
            .phase = .built,
            .owner = .fromRaw(1),
            .args = 1,
            .locals = &.{ local, local, carrier, carrier },
            .blocks = &.{
                .{ .statements = .{ .len = 2 }, .origin = origin, .terminator = .{ .goto = @fromBackingInt(1) } },
                .{ .statements = .{ .start = 2, .len = 2 }, .origin = origin, .terminator = .{ .goto = @fromBackingInt(2) } },
                .{ .statements = .{ .start = 4, .len = 1 }, .origin = origin, .terminator = .unreachable_ },
            },
            .statements = &.{
                .{ .assign = .{ .place = r, .value = .{ .ref = .{ .region = @fromBackingInt(1), .kind = case.kind, .place = x } } } },
                .{ .assign = .{ .place = alias, .value = .{ .use = .{ .move = r } } } },
                .{ .storage_dead = r.local },
                if (case.last_use_first) use else case.access,
                if (case.last_use_first) case.access else use,
            },
            .statement_origins = &@as([5]Origin, @splat(origin)),
            .projections = &.{},
            .operands = &.{},
            .targets = &.{},
            .promoted = &.{},
            .asms = &.{},
            .annotations = &.{},
        };
        const result = try check(arena.allocator(), &b);
        try std.testing.expectEqual(case.expected, if (result) |f| @as(?Code, f.code) else null);
    }
}
