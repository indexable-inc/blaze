//! Two phis of one block that always have the same value become one.
//!
//! Each may differ from the other only by itself: `i` and `j` start at the same word, and one turn makes `i + 1` and
//! `j + 1`. Whoever looks at one operand after the other never finds out, because the question is its own answer. So
//! all values that could be equal are taken as equal first, and are told apart when their operands are. What nothing
//! tells apart is equal.
//!
//! Why that is right (Alpern, Wegman, Zadeck: "Detecting equality of variables in programs"): at the end each two
//! values of one class have the same operation and operands of one class each, place by place. Suppose that such a pair
//! differs while both are there, and take the first time that it happens in a run. For phis of one block the operands
//! were read on the same way in, where both were there, and differed before. For an operation without effects it is the
//! same with its operands. So there is no first time.
//!
//! Loops get such phis when two passes keep the same word as a value, each its own.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;

/// Chains of values are told apart by one link in a round. A function that needs more keeps its phis.
const rounds = 16;

const Classes = struct {
    f: *const ssa.Function,
    /// The first value of the class of each.
    of: []Id,
    /// The block of each phi, which tells phis apart from the start.
    home: []const ssa.BlockId,

    const Set = std.HashMapUnmanaged(Id, void, Eql, 80);

    /// A copy is what it copies.
    fn class(c: *const Classes, v: Id) Id {
        var at = v;
        while (c.f.insts.items(.op)[at] == .copy) at = c.f.insts.items(.lhs)[at];
        return c.of[at];
    }

    /// The operation of `i` with classes in the place of its operands.
    fn key(c: *const Classes, i: Id, first: bool) ssa.Inst {
        var x = c.f.insts.get(i);
        var inputs = x.directOperands();
        while (inputs.next()) |input| input.setDirect(&x, if (first) 0 else c.class(input.value));
        if (x.op == .phi) {
            x.lhs = c.home[i];
            x.aux = 0;
        }
        return x;
    }

    const Eql = struct {
        c: *const Classes,
        first: bool,

        pub fn hash(e: Eql, i: Id) u64 {
            const c = e.c;
            var h = std.hash.Wyhash.init(if (e.first) 0 else c.of[i]);
            const x = c.key(i, e.first);
            h.update(std.mem.asBytes(&[_]u32{ @backingInt(x.op), x.lhs, x.rhs, x.aux }));
            if (!e.first and x.op == .phi) {
                for (c.f.phiArgsOf(i)) |inc| {
                    h.update(std.mem.asBytes(&[_]u32{ inc.block, c.class(inc.value) }));
                }
            }
            return h.final();
        }

        pub fn eql(e: Eql, a: Id, b: Id) bool {
            const c = e.c;
            if (!e.first and c.of[a] != c.of[b]) return false;
            if (!std.meta.eql(c.key(a, e.first), c.key(b, e.first))) return false;
            if (e.first or c.f.insts.items(.op)[a] != .phi) return true;
            return for (c.f.phiArgsOf(a), c.f.phiArgsOf(b)) |x, y| {
                if (x.block != y.block or c.class(x.value) != c.class(y.value)) break false;
            } else true;
        }
    };

    /// Whether a value is told apart by what it is made of. All others are only equal to themselves.
    fn compared(op: ssa.Op) bool {
        return op == .phi or op.isPureValue();
    }

    /// Whether some class fell apart. `next` is room for the classes after this round.
    fn split(c: *Classes, a: Allocator, set: *Set, next: []Id, first: bool) !bool {
        set.clearRetainingCapacity();
        var changed = false;
        for (c.f.insts.items(.op), 0..) |op, k| {
            const i: Id = @intCast(k);
            next[i] = i;
            if (compared(op)) next[i] = (try set.getOrPutContext(a, i, .{ .c = c, .first = first })).key_ptr.*;
            changed = changed or next[i] != c.of[i];
        }
        @memcpy(c.of, next);
        return changed;
    }
};

pub fn run(f: *ssa.Function, scratch: Allocator) !bool {
    const home = try scratch.alloc(ssa.BlockId, f.insts.len);
    const ops = f.insts.items(.op);
    var pairs = false;
    for (f.blocks.items, 0..) |block, b| {
        @memset(home[block.inst_start..block.inst_end], @intCast(b));
        pairs = pairs or
            block.inst_end - block.inst_start > 3 and
                ops[block.inst_start + 1] == .phi and
                ops[block.inst_start + 2] == .phi;
    }
    if (!pairs) return false;
    var c: Classes = .{ .f = f, .of = try scratch.alloc(Id, f.insts.len), .home = home };
    const next = try scratch.alloc(Id, f.insts.len);
    var set: Classes.Set = .empty;
    @memset(c.of, ssa.NONE);
    _ = try c.split(scratch, &set, next, true);
    for (0..rounds) |_| {
        if (!try c.split(scratch, &set, next, false)) break;
    } else return false;
    var any = false;
    for (0..f.insts.len) |user| {
        var inputs = f.operands(user);
        while (inputs.next()) |input| {
            if (ops[input.value] != .phi or c.of[input.value] == input.value) continue;
            input.set(f, @intCast(user), c.of[input.value]);
            any = true;
        }
    }
    return any;
}

test "phis that differ only by themselves become one, and others stay" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Case = enum { same, start, step, late_step, load };
    for (std.enums.values(Case)) |case| {
        var b = try ssa.SsaBuilder.init(a, "count", &.{ .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        for (0..3) |v| try b.declareVar(@intCast(v), .u64);
        b.switchToBlock(entry);
        const at = try b.param(0);
        const end = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(4));
        try b.writeVar(1, entry, try b.constU64(if (case == .start) 5 else 4));
        try b.writeVar(2, entry, end);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const j = try b.readVar(1, head);
        const left = try b.readVar(2, head);
        try b.branch(try b.cmp(.cmp_ult, i, end), body, exit);
        b.switchToBlock(body);
        const one = try b.constU64(1);
        const by = switch (case) {
            .same, .start => one,
            .step => try b.constU64(2),
            // Equal in the first turn.
            .late_step => try b.sub(try b.add(end, one), left),
            .load => try b.load64(at, 0),
        };
        try b.writeVar(0, body, try b.add(i, if (case == .load) try b.load64(at, 0) else one));
        try b.writeVar(1, body, try b.add(j, by));
        try b.writeVar(2, body, try b.sub(left, one));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(try b.sub(i, j));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        try t.expectEqual(case == .same, try run(&f, a));
        try ssa.validateFunc(a, &f, null);
        const last = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        try t.expectEqual(case == .same, last.lhs == last.rhs);
        try t.expect(!try run(&f, a));
    }
}
