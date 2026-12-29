//! Loops run in lanes do what they did turn by turn. Random loops over two stretches of memory, which may lie on each
//! other, run in the interpreter before and after. A fault that is planted in the emitter must be found.
const std = @import("std");
const ssa = @import("../../ssa/mod.zig");
const loop_lanes = @import("../loop_lanes.zig");
const random = ssa.testing.random;
const A = std.mem.Allocator;
const Id = ssa.ValueId;
const Op = ssa.Op;
const Random = std.Random;
const debug = std.debug;
const math = std.math;
const testing = std.testing;
const heap = std.heap;

test "loop lanes give a whole local copy one home only for disjoint lives" {
    const Case = enum {
        forward,
        reverse,
        overlap,
        short,
        beyond,
        different,
        held,
        escaped,
        aliased,
        bypass,
        cycle,
        live_out,
        other_work,
        offset,
        alignment,
        source_call,
        dest_call,
        identity,
    };
    for (std.enums.values(Case)) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "move", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const done = try b.createBlock();
        const out = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const zero = try b.constU64(0);
        const step = try b.constU64(8);
        const end = try b.constU64(if (case == .short) 56 else if (case == .beyond) 72 else 64);
        const x = try b.stackAlloc(64, 8);
        const y = try b.stackAlloc(if (case == .different) 80 else 64, if (case == .alignment) 16 else 8);
        const src = if (case == .reverse) y else x;
        const dst = if (case == .reverse) x else if (case == .overlap) x else y;
        const word = try b.reinterpret(src, .u64);
        if (case == .source_call or case == .dest_call) {
            _ = try b.call(1, .u64, &.{if (case == .source_call) src else dst});
        }
        for (0..8) |i| try b.store64(src, try b.constU64(i + 1), @intCast(8 * i));
        if (case == .escaped) try b.store64(dst, word, 0);
        if (case == .bypass) try b.store64(dst, n, 56);
        try b.writeVar(0, entry, zero);
        if (case == .bypass) try b.branch(n, head, done) else try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const v = try b.load64(try b.add(word, i), 0);
        try b.store64(try b.add(dst, i), v, if (case == .offset) 8 else 0);
        if (case == .other_work) try b.store64(src, n, 8);
        const next = try b.add(i, step);
        try b.writeVar(0, head, next);
        try b.branch(try b.cmp(.cmp_ult, next, end), head, done);
        b.switchToBlock(done);
        if (case == .cycle) try b.branch(n, head, out) else try b.jump(out);
        try b.sealBlock(head);
        try b.sealBlock(done);
        try b.sealBlock(out);
        b.switchToBlock(out);
        if (case == .held) try b.store64(src, n, 56);
        if (case == .aliased) try b.store64(try b.add(word, step), n, 48);
        try b.ret(switch (case) {
            .live_out => v,
            .identity => try b.reinterpret(dst, .u64),
            else => try b.add(try b.load64(dst, 0), try b.load64(dst, 56)),
        });
        var m: ssa.Module = .{};
        _ = try m.addFunction(a, try b.finish());
        if (case == .source_call or case == .dest_call) {
            var save = try ssa.SsaBuilder.init(a, "keep", &.{.ptr}, .u64);
            defer save.deinit();
            save.switchToBlock(try save.createBlock());
            try save.ret(try save.reinterpret(try save.param(0), .u64));
            _ = try m.addFunction(a, try save.finish());
        }
        const f = &m.functions.items[0];
        try ssa.validateModule(a, &m);
        const should = case == .forward or case == .reverse;
        if (should) try movedResult(a, &m);
        _ = try loop_lanes.run(a, f, a);
        try ssa.validateModule(a, &m);
        if (should) try movedResult(a, &m);
        try testing.expectEqual(
            if (should) @as(usize, 1) else 2,
            std.mem.countScalar(Op, f.insts.items(.op), .stack_alloc),
        );
    }
}

fn movedResult(a: A, m: *ssa.Module) !void {
    var interp = ssa.Interp.init(a, m, .{});
    const value = try interp.run(&m.functions.items[0], &.{.{ .word = 0 }});
    try testing.expectEqual(9, try value.bits());
}

test "loop lanes move through a join only when the other arm cannot see the source" {
    for ([_]bool{ false, true }) |shared| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        var read = try ssa.SsaBuilder.init(a, "read", &.{.ptr}, .u64);
        defer read.deinit();
        read.switchToBlock(try read.createBlock());
        try read.ret(try read.load32(try read.param(0), 12));
        const callee = try m.addFunction(a, try read.finish());
        var b = try ssa.SsaBuilder.init(a, "pick", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const make = try b.createBlock();
        const other = try b.createBlock();
        const join = try b.createBlock();
        const out = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const dest = try b.stackAlloc(16, 4);
        const saved = try b.constU64(47);
        const value = try b.constU64(81);
        const src = if (shared) try b.stackAlloc(16, 4) else ssa.NONE;
        if (shared) {
            for (0..4) |i| try b.store32(dest, saved, @intCast(4 * i));
            try b.store32(src, value, 12);
        }
        try b.branch(n, make, other);
        b.switchToBlock(other);
        if (!shared) for (0..4) |i| try b.store32(dest, saved, @intCast(4 * i));
        try b.jump(join);
        b.switchToBlock(make);
        const local = if (shared) src else try b.stackAlloc(16, 4);
        for (0..4) |i| try b.store32(local, value, @intCast(i * 4));
        try transfer(&b, make, join, local, dest);
        b.switchToBlock(join);
        const last = try b.stackAlloc(16, 4);
        try transfer(&b, join, out, dest, last);
        b.switchToBlock(out);
        try b.ret(try b.call(callee, .u64, &.{last}));
        const id = try m.addFunction(a, try b.finish());
        const f = &m.functions.items[id];
        for ([_]bool{ false, true }) |optimized| {
            if (optimized) try testing.expect(try loop_lanes.run(a, f, a));
            try ssa.validateModule(a, &m);
            for ([_]u64{ 47, 81 }, 0..) |want, arg| {
                var interp = ssa.Interp.init(a, &m, .{});
                const result = try interp.run(f, &.{.{ .word = arg }});
                try testing.expectEqual(want, try result.bits());
            }
        }
        try testing.expectEqual(
            if (shared) @as(usize, 2) else 1,
            std.mem.countScalar(Op, f.insts.items(.op), .stack_alloc),
        );
    }
}

fn transfer(b: *ssa.SsaBuilder, entry: ssa.BlockId, end: ssa.BlockId, src: Id, dest: Id) !void {
    const head = try b.createBlock();
    const step = try b.constU64(4);
    const limit = try b.constU64(16);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const v = try b.load32(try b.add(src, i), 0);
    try b.store32(try b.add(dest, i), v, 0);
    const next = try b.add(i, step);
    try b.writeVar(0, head, next);
    try b.branch(try b.cmp(.cmp_ult, next, limit), head, end);
    try b.sealBlock(head);
}

test "loop lanes pair independent double fields without reordering a horizontal sum" {
    try pairedFields(false);
    try pairedFields(true);
}

fn pairedFields(broadcast: bool) !void {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "steps", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    const n = try b.param(3);
    const one = try b.constU64(1);
    const step = try b.reinterpret(try b.constU64(@bitCast(@as(f64, 0.125))), .f64);
    try b.writeVar(0, entry, try b.constU64(0));
    for (0..2) |k| try b.writeVar(@intCast(k + 1), entry, try b.reinterpret(try b.load64(p, @intCast(8 * k)), .f64));
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const x = try b.readVar(1, head);
    const y = try b.readVar(2, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
    try b.sealBlock(body);
    b.switchToBlock(body);
    for ([_]Id{ x, y }, 1..) |v, k| {
        const shifted = try b.fsub(v, if (broadcast) x else step);
        try b.writeVar(@intCast(k), body, try b.fadd(v, try b.fmul(shifted, shifted)));
    }
    try b.writeVar(0, body, try b.add(i, one));
    try b.jump(head);
    try b.sealBlock(head);
    try b.sealBlock(done);
    b.switchToBlock(done);
    try b.store64(p, try b.reinterpret(x, .u64), 0);
    try b.store64(p, try b.reinterpret(y, .u64), 8);
    try b.ret(try b.reinterpret(try b.fadd(x, y), .u64));
    var m: ssa.Module = .{};
    _ = try m.addFunction(a, try b.finish());
    const f = &m.functions.items[0];
    const trials = [_]u64{ 0, 1, 3, 7 };
    var expected: [trials.len]Outcome = undefined;
    for (trials, &expected) |turns, *want| {
        want.* = (try outcome(a, &m, .{ .n = turns, .x = 0, .p = 0, .q = 0, .fill = 2 })).?;
    }
    try testing.expect(try loop_lanes.run(a, f, a));
    try ssa.validateModule(a, &m);
    try testing.expectEqual(1, std.mem.countScalar(Op, f.insts.items(.op), .fadd));
    try testing.expectEqual(0, std.mem.countScalar(Op, f.insts.items(.op), .fmul));
    const header = f.blocks.items[head];
    var unpacked = false;
    for (header.inst_start..header.inst_end) |index| {
        const inst = f.insts.get(index);
        if (inst.op == .v128 and inst.aux == ssa.VectorOp.vword0.encode()) unpacked = true;
    }
    try testing.expectEqual(broadcast, unpacked);
    for (trials, &expected) |turns, want| {
        const got = (try outcome(a, &m, .{ .n = turns, .x = 0, .p = 0, .q = 0, .fill = 2 })).?;
        try testing.expectEqualDeep(want, got);
    }
}

/// All memory of a loop. Its two stretches start somewhere in the middle.
pub const bytes = 1024;
const longest = 90;

pub const Input = struct {
    /// Where the stretches start.
    p: u64,
    q: u64,
    n: u64,
    x: u64,
    fill: u64,

    /// Equal bytes and zeros are often what is asked for.
    pub fn memory(in: Input) [bytes]u8 {
        var fill = Random.DefaultPrng.init(in.fill);
        var out: [bytes]u8 = undefined;
        for (&out) |*byte| {
            byte.* = if (in.fill % 3 == 0) fill.random().int(u8) else fill.random().uintLessThan(u8, 3) *% 85;
        }
        return out;
    }
};

/// `fn(object, p, q, n, x)`.
const Generator = struct {
    b: *ssa.SsaBuilder,
    r: Random,
    p: Id = undefined,
    q: Id = undefined,
    x: Id = undefined,
    /// The number of elements before this turn's.
    i: Id = undefined,
    /// The turn's number from the end, for loops that go down.
    down: bool,
    values: [16]Id = undefined,
    len: usize = 0,
    fault: ssa.BlockId = undefined,

    fn below(g: *Generator, n: u64) u64 {
        return g.r.uintLessThan(u64, n);
    }

    fn some(g: *Generator) Id {
        return g.values[g.below(g.len)];
    }

    fn know(g: *Generator, v: Id) void {
        if (g.len == g.values.len) g.values[g.below(g.len)] = v else {
            g.values[g.len] = v;
            g.len += 1;
        }
    }

    fn place(g: *Generator, log: u2) !struct { Id, u32 } {
        const b = g.b;
        const width = @as(u32, 1) << log;
        const base = if (g.below(2) == 0) g.p else g.q;
        const more: u32 = if (g.below(4) == 0) @intCast(g.below(20)) else 0;
        const at = if (g.below(8) == 0)
            try b.add(try b.gep(base, g.i, width), try b.constU64(more))
        else
            try b.gep(try b.gep(base, try b.constU64(more), 1), g.i, width);
        return .{ at, @intCast(g.below(2) * g.below(20)) };
    }

    fn load(g: *Generator, log: u2) !void {
        const at, const more = try g.place(log);
        g.know(switch (log) {
            0 => try g.b.load8(at, more),
            1 => try g.b.load16(at, more),
            2 => try g.b.load32(at, more),
            3 => try g.b.load64(at, more),
        });
    }

    fn store(g: *Generator, log: u2) !void {
        const at, const more = try g.place(log);
        const v = g.some();
        switch (log) {
            0 => try g.b.store8(at, v, more),
            1 => try g.b.store16(at, v, more),
            2 => try g.b.store32(at, v, more),
            3 => try g.b.store64(at, v, more),
        }
    }

    fn compute(g: *Generator) !void {
        const b = g.b;
        const l = g.some();
        const r = g.some();
        g.know(switch (g.below(16)) {
            0, 1 => try b.add(l, r),
            2 => try b.sub(l, r),
            3 => try b.mul(l, r),
            4 => try b.bitAnd(l, r),
            5 => try b.bitOr(l, r),
            6 => try b.bitXor(l, r),
            7 => try b.shl(l, try b.constU64(g.below(20))),
            8 => try b.lsr(l, try b.constU64(g.below(40))),
            9, 10 => try b.bitAnd(l, try b.constU64(([_]u64{ 0xff, 0xffff, 0xffff_ffff, 0x7f })[g.below(4)])),
            11, 12 => try g.ones(l, g.below(2) == 0),
            13, 14 => try b.select(.u64, try g.question(), l, r),
            else => try b.cmp(([_]Op{ .cmp_eq, .cmp_ult })[g.below(2)], l, r),
        });
    }

    /// How many bits are one, of a word or of its lower half.
    fn ones(g: *Generator, v: Id, wide: bool) !Id {
        const b = g.b;
        const all: u64 = if (wide) math.maxInt(u64) else math.maxInt(u32);
        const Each = struct {
            fn get(to: *ssa.SsaBuilder, x: Id, c: u64) !Id {
                return to.bitAnd(x, try to.constU64(c));
            }
        };
        const x = if (wide) v else try Each.get(b, v, all);
        const pairs = try b.sub(x, try Each.get(b, try b.lsr(x, try b.constU64(1)), 0x5555_5555_5555_5555 & all));
        const fours = 0x3333_3333_3333_3333 & all;
        const nibbles = try b.add(
            try Each.get(b, pairs, fours),
            try Each.get(b, try b.lsr(pairs, try b.constU64(2)), fours),
        );
        const eight = try Each.get(
            b,
            try b.add(nibbles, try b.lsr(nibbles, try b.constU64(4))),
            0x0f0f_0f0f_0f0f_0f0f & all,
        );
        const product = try b.mul(eight, try b.constU64(0x0101_0101_0101_0101 & all));
        return b.lsr(if (wide) product else try Each.get(b, product, all), try b.constU64(if (wide) 56 else 24));
    }

    fn question(g: *Generator) !Id {
        const ops = [_]Op{ .cmp_eq, .cmp_ne, .cmp_ult, .cmp_ule };
        return g.b.cmp(ops[g.below(ops.len)], g.some(), g.some());
    }

    /// Goes on where `cond` holds, and else to the block that says at which turn.
    fn insist(g: *Generator, cond: Id) !void {
        const on = try g.b.createBlock();
        try g.b.branch(cond, on, g.fault);
        try g.b.sealBlock(on);
        g.b.switchToBlock(on);
    }

    fn function(g: *Generator) !void {
        const b = g.b;
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const done = try b.createBlock();
        g.fault = try b.createBlock();
        b.switchToBlock(entry);
        const object = try b.param(0);
        g.p = try b.gep(object, try b.param(1), 1);
        g.q = try b.gep(object, try b.param(2), 1);
        const n = try b.param(3);
        g.x = try b.param(4);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        // 0 is the counter, 1 a sum, 2 one that must stay a word, 3 a second counter.
        const checked = g.below(2) == 0;
        const signed = g.below(3) == 0;
        // One in fewer bits. What stands above them is of no interest until the end.
        const bits: u6 = if (g.below(3) == 0) ([_]u6{ 32, 16 })[g.below(2)] else 0;
        try b.writeVar(0, entry, if (g.down) n else zero);
        try b.writeVar(1, entry, zero);
        try b.writeVar(2, entry, g.x);
        // It takes its step before the turn reads it, as the index of a ring does.
        const ring: u64 = if (g.below(3) == 0) 1 + g.below(9) else 0;
        try b.writeVar(3, entry, if (g.below(2) == 0) g.x else zero);
        try b.branch(try b.cmp(.cmp_eq, n, zero), done, head);
        b.switchToBlock(head);
        const from = try b.readVar(0, head);
        g.i = if (g.down) try b.sub(from, one) else from;
        for ([_]Id{ g.x, g.i, try b.constU64(g.below(300)) }) |v| g.know(v);
        if (ring != 0) {
            const old = try b.readVar(3, head);
            const next = if (g.below(4) == 0)
                try b.sub(old, try b.constU64(ring))
            else
                try b.add(old, try b.constU64(ring));
            try b.writeVar(3, head, next);
            // The number of the next turn too.
            for ([_]Id{ old, next, next, try b.add(from, one) }) |v| g.know(v);
        }
        // Most loops have one width, or two.
        const logs = [_]u2{ @intCast(g.below(4)), @intCast(g.below(4)) };
        if (g.below(4) == 0) try g.insist(try b.cmp(.cmp_ult, g.i, try b.bitAnd(g.x, try b.constU64(63))));
        for (0..1 + g.below(3)) |_| try g.load(logs[g.below(2)]);
        for (0..g.below(6)) |_| try g.compute();
        const added = if (g.below(4) == 0) g.some() else try b.bitAnd(g.some(), try b.constU64(0xffff));
        const s = try b.readVar(1, b.current_block);
        try b.writeVar(1, b.current_block, try b.add(s, added));
        if (checked) {
            const old = try b.readVar(2, b.current_block);
            const new = try b.add(old, added);
            try b.writeVar(2, b.current_block, new);
            if (bits != 0) {
                const mask = try b.constU64((@as(u64, 1) << bits) - 1);
                const low = try b.bitAnd(new, mask);
                const before = try b.bitAnd(if (g.below(2) == 0) old else added, mask);
                try g.insist(if (g.below(2) == 0)
                    try b.cmp(.cmp_ule, before, low)
                else
                    try b.cmp(.cmp_eq, try b.cmp(.cmp_ult, low, before), zero));
            } else try g.insist(if (signed)
                try b.cmp(
                    .cmp_ult,
                    try b.bitAnd(try b.bitXor(new, old), try b.bitXor(new, added)),
                    try b.constU64(1 << 63),
                )
            else if (g.below(2) == 0)
                try b.cmp(.cmp_ule, old, new)
            else
                try b.cmp(.cmp_eq, try b.cmp(.cmp_ult, new, added), zero));
        }
        for (0..g.below(3)) |_| try g.store(logs[g.below(2)]);
        const last = b.current_block;
        const next = if (g.down) g.i else try b.add(from, one);
        try b.writeVar(0, last, next);
        const end = if (g.down) zero else n;
        const more = switch (g.below(3)) {
            0 => try b.cmp(.cmp_ne, next, end),
            1 => if (g.down) try b.cmp(.cmp_ult, end, next) else try b.cmp(.cmp_ult, next, end),
            else => if (g.down) try b.cmp(.cmp_lt, end, next) else try b.cmp(.cmp_lt, next, end),
        };
        try b.branch(more, head, done);
        for ([_]ssa.BlockId{ head, g.fault, done }) |block| try b.sealBlock(block);
        b.switchToBlock(g.fault);
        // It left in this turn, with this in the memory.
        try b.ret(try b.add(try b.mul(try b.readVar(0, g.fault), try b.constU64(1 << 40)), try b.readVar(1, g.fault)));
        b.switchToBlock(done);
        const words = try b.bitXor(try b.readVar(1, done), try b.mul(try b.readVar(2, done), try b.constU64(31)));
        try b.ret(if (ring == 0) words else try b.add(words, try b.readVar(3, done)));
    }
};

pub fn program(a: A, seed: u64) !ssa.Module {
    var m: ssa.Module = .{};
    errdefer m.deinit(a);
    var prng = Random.DefaultPrng.init(seed);
    var b = try ssa.SsaBuilder.init(a, "loop", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    for (0..4) |v| try b.declareVar(@intCast(v), .u64);
    var g: Generator = .{ .b = &b, .r = prng.random(), .down = false };
    g.down = g.below(4) == 0;
    try g.function();
    var f = try b.finish();
    errdefer f.deinit(a);
    _ = try m.addFunction(a, f);
    return m;
}

pub const Outcome = struct { returned: u64, mem: [bytes]u8 };

pub fn outcome(a: A, m: *const ssa.Module, input: Input) !?Outcome {
    var i = ssa.Interp.init(a, m, .{ .fuel = 1 << 18 });
    const object = i.allocate(bytes, 8) catch unreachable;
    for (input.memory(), 0..) |byte, k| {
        i.store(.{ .slot = object }, @intCast(k), 1, .{ .word = byte }) catch unreachable;
    }
    const args = [_]ssa.Interp.Value{
        .{ .slot = object },
        .{ .word = input.p },
        .{ .word = input.q },
        .{ .word = input.n },
        .{ .word = input.x },
    };
    const v = i.call(0, &args) catch |err| switch (err) {
        error.Unknown => return null,
        else => return err,
    };
    var out: Outcome = .{ .returned = v.word, .mem = undefined };
    @memcpy(&out.mem, i.mem[object.base..][0..bytes]);
    return out;
}

pub fn inputs(seed: u64) [6]Input {
    var prng = Random.DefaultPrng.init(~seed);
    const r = prng.random();
    var all: [6]Input = undefined;
    for (&all, 0..) |*in, k| {
        in.p = 64 + 8 * r.uintLessThan(u64, 8);
        // On each other, next to each other, or apart.
        in.q = switch (k % 3) {
            0 => in.p + r.uintLessThan(u64, 80) - 40,
            1 => in.p + (@as(u64, 32) << r.uintLessThan(u6, 4)),
            else => 500 + r.uintLessThan(u64, 64),
        };
        // Many turns of narrow elements, or few of wide ones.
        in.n = r.uintAtMost(u64, if (r.boolean()) longest else longest / 2);
        const all_ones: u64 = math.maxInt(u64);
        in.x = switch (r.uintLessThan(u8, 8)) {
            0 => r.int(u64),
            1 => all_ones - r.uintLessThan(u64, 1 << 18),
            2 => (all_ones >> 1) - r.uintLessThan(u64, 1 << 18),
            3 => (@as(u64, 1) << 62) - r.uintLessThan(u64, 1 << 12),
            // The last words of fewer bits, or where a group begins to ask.
            4 => (@as(u64, 1) << (([_]u6{ 14, 16, 30, 32 })[r.uintLessThan(u8, 4)])) - r.uintLessThan(u64, 1 << 12),
            5 => r.int(u64) << 32 | @as(u64, 0xffff_ffff) - r.uintLessThan(u64, 1 << 18),
            else => r.uintLessThan(u64, 300),
        };
        in.fill = r.int(u64);
    }
    return all;
}

const Count = struct { made: usize = 0, compared: usize = 0, different: usize = 0 };

/// The number of programs that came out in lanes, and the runs of them that were compared.
fn compare(a: A, first: u64, number: usize, optimized: bool) !Count {
    var n: Count = .{};
    for (first..first + number) |seed| {
        errdefer debug.print("random loop {d}\n", .{seed});
        var m = try program(a, seed);
        defer m.deinit(a);
        if (optimized) _ = try @import("../../opt.zig").optimizeModule(a, &m);
        try ssa.validateModule(a, &m);
        var before: [6]?Outcome = undefined;
        for (inputs(seed), &before) |input, *o| o.* = try outcome(a, &m, input);
        if (!try loop_lanes.run(a, &m.functions.items[0], a)) continue;
        n.made += 1;
        try ssa.validateModule(a, &m);
        for (inputs(seed), before) |input, o| {
            const want = o orelse continue;
            n.compared += 1;
            const got = try outcome(a, &m, input);
            if (got != null and std.meta.eql(want, got.?)) continue;
            n.different += 1;
            if (loop_lanes.planted != .nothing) break;
            var again = try program(a, seed);
            defer again.deinit(a);
            random.show(&again, "written");
            random.show(&m, "in lanes");
            debug.print("with {any}: {?d} for {d}\n", .{ input, if (got) |x| x.returned else null, want.returned });
            return error.Different;
        }
    }
    return n;
}

test "lanes reuse vector accumulators across a long stream and its tail" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "sum", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    const entry = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const data = try b.param(0);
    const n = try b.param(3);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, try b.param(4));
    try b.branch(try b.cmp(.cmp_eq, n, zero), done, body);
    b.switchToBlock(body);
    const index = try b.readVar(0, body);
    const sum = try b.readVar(1, body);
    const item = try b.load64(try b.gep(data, index, 8), 0);
    const next = try b.add(index, one);
    try b.writeVar(0, body, next);
    try b.writeVar(1, body, try b.add(sum, item));
    try b.branch(try b.cmp(.cmp_ne, next, n), body, done);
    try b.sealBlock(body);
    try b.sealBlock(done);
    b.switchToBlock(done);
    try b.ret(try b.readVar(1, done));
    var m: ssa.Module = .{};
    defer m.deinit(a);
    _ = try m.addFunction(a, try b.finish());
    const f = &m.functions.items[0];
    try testing.expect(try loop_lanes.run(a, f, a));
    try ssa.validateModule(a, &m);
    var largest: usize = 0;
    for (f.blocks.items) |block| {
        const ops = f.insts.items(.op)[block.inst_start..block.inst_end];
        largest = @max(largest, std.mem.countScalar(Op, ops, .load128));
    }
    try testing.expect(largest > 8);
    for (0..4 * largest + 4) |n_words| {
        const in: Input = .{ .p = 0, .q = 0, .n = n_words, .x = math.maxInt(u64) - 7, .fill = 17 };
        const mem = in.memory();
        var want = in.x;
        for (0..n_words) |k| want +%= std.mem.readInt(u64, mem[k * 8 ..][0..8], .little);
        const got = (try outcome(a, &m, in)).?;
        try testing.expectEqual(want, got.returned);
    }
}

test "random loops do in lanes what they do turn by turn" {
    const a = testing.allocator;
    const more = try random.number("BLAZE_RANDOM_SEEDS") orelse 0;
    for ([_]bool{ false, true }) |optimized| {
        const number = @max(more, 600);
        const n = try compare(a, 0, number, optimized);
        errdefer debug.print("{any} of {d}\n", .{ n, number });
        try testing.expect(n.made > number / 6 and n.compared > 4 * n.made);
    }
}

test "random programs do in lanes what they do turn by turn" {
    try random.check(testing.allocator, 400, struct {
        fn change(a: A, m: *ssa.Module) !void {
            for (m.functions.items) |*f| _ = try loop_lanes.run(a, f, a);
        }
    }.change);
}

test "a wrong emitter of lanes is found out" {
    defer loop_lanes.planted = .nothing;
    for (std.enums.values(loop_lanes.Plant)) |fault| {
        loop_lanes.planted = fault;
        const n = try compare(testing.allocator, 0, 600, false);
        errdefer debug.print("{t} was not found: {any}\n", .{ fault, n });
        try testing.expectEqual(fault == .nothing, n.different == 0);
    }
}

test "lanes widen a stream and keep scalar order when the two widths overlap" {
    const a = testing.allocator;
    for ([_]bool{ false, true }) |down| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "widen", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        try b.declareVar(0, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const memory = try b.param(0);
        const src = try b.gep(memory, try b.param(1), 1);
        const dst = try b.gep(memory, try b.param(2), 1);
        const n = try b.param(3);
        const high = try b.param(4);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        try b.writeVar(0, entry, if (down) n else zero);
        try b.branch(try b.cmp(.cmp_eq, n, zero), done, head);
        b.switchToBlock(head);
        const at = try b.readVar(0, head);
        const index = if (down) try b.sub(at, one) else at;
        const byte = try b.load8(try b.gep(src, index, 1), 0);
        try b.store64(try b.gep(dst, index, 8), try b.bitOr(byte, high), 0);
        const next = if (down) index else try b.add(index, one);
        try b.writeVar(0, head, next);
        try b.branch(try b.cmp(.cmp_ne, next, if (down) zero else n), head, done);
        try b.sealBlock(head);
        try b.sealBlock(done);
        b.switchToBlock(done);
        try b.ret(n);
        _ = try m.addFunction(a, try b.finish());
        const f = &m.functions.items[0];
        try testing.expect(try loop_lanes.run(a, f, a));
        try ssa.validateModule(a, &m);
        try testing.expect(std.mem.containsAtLeastScalar(Op, f.insts.items(.op), .store128, 8));
        // Test both orders of the streams, touching endpoints and partial overlap.
        for ([_]usize{ 0, 1, 15, 16, 17, 31, 32, 33, 63 }) |len| {
            const out = 192;
            for ([_]usize{ 0, out - len, out - 1, out, out + 1, out + 8 * len - 1, out + 8 * len, 800 }) |in| {
                const input: Input = .{ .p = in, .q = out, .n = len, .x = 0x2345_0000_0000_0000, .fill = 4 };
                var want = input.memory();
                for (0..len) |i| {
                    const j = if (down) len - 1 - i else i;
                    const word = input.x | want[in + j];
                    std.mem.writeInt(u64, want[out + j * 8 ..][0..8], word, .little);
                }
                const got = (try outcome(a, &m, input)).?;
                try testing.expectEqualSlices(u8, &want, &got.mem);
            }
        }
    }
}

const Cursor = struct {
    mask: u64 = 255,
    step: u64 = 1,
    second_bound: bool = false,
    direct: bool = false,
};

fn byteCursor(a: A, c: Cursor) !ssa.Function {
    var b = try ssa.SsaBuilder.init(a, "cursor", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const next = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const base = try b.param(0);
    const end = try b.param(2);
    try b.writeVar(0, entry, try b.param(1));
    try b.writeVar(1, entry, try b.constU64(0));
    try b.jump(head);
    b.switchToBlock(head);
    const cursor = try b.readVar(0, head);
    const count = try b.readVar(1, head);
    const at = try b.bitAnd(cursor, try b.constU64(c.mask));
    if (c.direct) {
        try b.branch(try b.cmp(.cmp_ne, at, end), body, done);
    } else try b.branch(try b.cmp(.cmp_eq, end, at), done, body);
    b.switchToBlock(body);
    const byte = try b.load8(if (c.direct) at else try b.gep(base, at, 1), 0);
    try b.branch(try b.cmp(.cmp_eq, byte, try b.constU64(42)), done, next);
    b.switchToBlock(next);
    try b.writeVar(0, next, try b.add(cursor, try b.constU64(c.step)));
    try b.writeVar(1, next, try b.add(count, try b.constU64(3)));
    if (c.second_bound) try b.branch(try b.cmp(.cmp_ult, count, try b.constU64(60)), head, done) else try b.jump(head);
    b.switchToBlock(done);
    try b.ret(try b.add(cursor, count));
    return b.finish();
}

test "a masked byte cursor searches only up to its bound and advances both counters" {
    const a = testing.allocator;
    for ([_]u64{ 1, math.maxInt(u64) }) |step| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const before = try m.addFunction(a, try byteCursor(a, .{ .step = step }));
        const after = try m.addFunction(a, try byteCursor(a, .{ .step = step }));
        try testing.expect(try loop_lanes.run(a, &m.functions.items[after], a));
        try ssa.validateModule(a, &m);
        var run: ssa.Interp = .init(a, &m, .{});
        run.place = 4032;
        const memory = try run.allocate(256, 1);
        for (0..256) |i| try run.store(.{ .slot = memory }, @intCast(i), 1, .{ .word = 0 });
        // With 300 the bound is unreachable. Only the planted byte may stop the loop.
        for ([_]u64{ 0, 15, 16, 63, 64, 65, 127, 254, 255, 300 }) |end| {
            for ([_]u64{ 0, 1, 17, 63, 64, 255 }) |from| {
                for ([_]u32{ 0, 16, 63, 64, 125, 255 }) |hit| {
                    try run.store(.{ .slot = memory }, hit, 1, .{ .word = 42 });
                    const args = [_]ssa.Interp.Value{
                        .{ .slot = memory },
                        .{ .word = 0x8000 + from },
                        .{ .word = end },
                    };
                    run.fuel = 100_000;
                    const want = try run.call(before, &args);
                    run.fuel = 100_000;
                    try testing.expectEqual(want.word, (try run.call(after, &args)).word);
                    try run.store(.{ .slot = memory }, hit, 1, .{ .word = 0 });
                }
            }
        }
    }
}

test "a masked byte cursor needs consecutive steps and a single counter bound" {
    const a = testing.allocator;
    for ([_]struct { Cursor, bool }{
        .{ .{ .direct = true, .mask = math.maxInt(u32) }, true },
        .{ .{ .mask = 0xef }, false },
        .{ .{ .step = 2 }, false },
        .{ .{ .second_bound = true }, false },
    }) |case| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const id = try m.addFunction(a, try byteCursor(a, case[0]));
        const f = &m.functions.items[id];
        _ = try loop_lanes.run(a, f, a);
        try ssa.validateModule(a, &m);
        try testing.expectEqual(case[1], std.mem.findScalar(Op, f.insts.items(.op), .peek128) != null);
    }
}

test "carry a scaled counter through a loop with wrapping stores" {
    try scatter(false, 0);
    try scatter(true, math.maxInt(u64) - 1);
}

test "a loop carries a calculation that the previous turn already did" {
    const a = testing.allocator;
    for (std.enums.values(enum { single, separate, different, skipped })) |case| {
        var b = try ssa.SsaBuilder.init(a, "rolling", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        try b.declareVar(0, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const work = if (case == .single) head else try b.createBlock();
        const latch = if (case == .single) head else try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const data = try b.param(0);
        const n = try b.param(3);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const factor = try b.constU64(0x4000000000000003);
        const bias = try b.constU64(29);
        try b.writeVar(0, entry, zero);
        try b.branch(try b.cmp(.cmp_eq, n, zero), done, head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const next = try b.add(i, one);
        if (work != head) {
            if (case == .skipped) try b.branch(try b.cmp(.cmp_eq, i, one), latch, work) else try b.jump(work);
            try b.sealBlock(work);
            b.switchToBlock(work);
        }
        const x = try b.bitXor(try b.mul(try b.add(i, bias), factor), bias);
        const y = try b.bitXor(try b.mul(try b.add(next, if (case == .different) factor else bias), factor), bias);
        try b.store64(data, x, 0);
        try b.store64(data, y, 8);
        if (work != latch) {
            try b.jump(latch);
            try b.sealBlock(latch);
            b.switchToBlock(latch);
        }
        try b.writeVar(0, latch, next);
        try b.branch(try b.cmp(.cmp_ne, next, n), head, done);
        try b.sealBlock(head);
        try b.sealBlock(done);
        b.switchToBlock(done);
        try b.ret(try b.readVar(0, done));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, try b.finish());
        const trials = [_]u64{ 0, 1, 2, 7, 61 };
        var expected: [trials.len]Outcome = undefined;
        for (trials, &expected) |count, *want| {
            want.* = (try outcome(a, &m, .{ .n = count, .x = 0, .p = 0, .q = 0, .fill = 2 })).?;
        }
        const f = &m.functions.items[0];
        const carry = case == .single or case == .separate;
        try testing.expectEqual(carry, try loop_lanes.run(a, f, a));
        try ssa.validateModule(a, &m);
        const store = std.mem.findScalar(Op, f.insts.items(.op), .store64).?;
        try testing.expectEqual(if (carry) Op.phi else Op.bit_xor, f.insts.items(.op)[f.insts.items(.rhs)[store]]);
        for (trials, &expected) |count, *want| {
            const got = (try outcome(a, &m, .{ .n = count, .x = 0, .p = 0, .q = 0, .fill = 2 })).?;
            try testing.expectEqualDeep(want.*, got);
        }
    }
}

fn scatter(test_first: bool, start: u64) !void {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "scatter", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    try b.declareVar(0, .u64);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = if (test_first) try b.createBlock() else head;
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const data = try b.param(0);
    const n = try b.param(3);
    const one = try b.constU64(1);
    try b.writeVar(0, entry, try b.constU64(start));
    if (test_first) try b.jump(head) else try b.branch(try b.cmp(.cmp_eq, n, try b.constU64(start)), done, head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    if (test_first) {
        try b.branch(try b.cmp(.cmp_ne, i, n), body, done);
        try b.sealBlock(body);
        b.switchToBlock(body);
    }
    const product = try b.sub(try b.shl(i, try b.constU64(4)), i);
    const slot = try b.bitAnd(product, try b.constU64(63));
    try b.store64(try b.gep(data, slot, 8), i, 0);
    const next = try b.add(i, one);
    try b.writeVar(0, body, next);
    if (test_first) try b.jump(head) else try b.branch(try b.cmp(.cmp_ne, next, n), head, done);
    try b.sealBlock(head);
    try b.sealBlock(done);
    b.switchToBlock(done);
    try b.ret(try b.readVar(0, done));
    var m: ssa.Module = .{};
    defer m.deinit(a);
    _ = try m.addFunction(a, try b.finish());
    const f = &m.functions.items[0];
    const trials = [_]u64{ 0, 1, 3, 64, 71, 256 };
    var expected: [trials.len]Outcome = undefined;
    for (trials, &expected) |n_words, *want| {
        want.* = (try outcome(a, &m, .{ .n = n_words, .x = 0, .p = 0, .q = 0, .fill = 2 })).?;
    }
    try testing.expect(try loop_lanes.run(a, f, a));
    try ssa.validateModule(a, &m);
    try testing.expectEqual(0, std.mem.countScalar(Op, f.insts.items(.op), .sub));
    const ops = f.insts.items(.op);
    const mask = std.mem.findScalar(Op, ops, .bit_and).?;
    const store = std.mem.findScalar(Op, ops, .store64).?;
    const scaled = f.insts.items(.lhs)[mask];
    try testing.expectEqual(Op.phi, ops[scaled]);
    for (f.phiArgsOf(scaled)) |arg| {
        if (arg.block == body) try testing.expect(arg.value > store);
    }
    for (trials, &expected) |n_words, *want| {
        const got = (try outcome(a, &m, .{ .n = n_words, .x = 0, .p = 0, .q = 0, .fill = 2 })).?;
        try testing.expectEqualDeep(want.*, got);
    }
}

test "a 64-bit sum loop interleaves loads with its four vector accumulators" {
    const a = testing.allocator;
    for ([_]bool{ false, true }) |down| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "sum64", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        try b.declareVar(0, .u64);
        try b.declareVar(1, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const mem = try b.param(0);
        const n = try b.param(3);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        try b.writeVar(0, entry, if (down) n else zero);
        try b.writeVar(1, entry, zero);
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(if (down) try b.cmp(.cmp_ne, i, zero) else try b.cmp(.cmp_ult, i, n), body, done);
        b.switchToBlock(body);
        const idx = if (down) try b.sub(i, one) else i;
        const val = try b.load64(try b.gep(mem, idx, 8), 0);
        try b.writeVar(1, body, try b.add(acc, val));
        try b.writeVar(0, body, if (down) idx else try b.add(i, one));
        try b.jump(head);
        try b.sealBlock(head);
        try b.sealBlock(body);
        try b.sealBlock(done);
        b.switchToBlock(done);
        try b.ret(acc);
        const id = try m.addFunction(a, try b.finish());
        const f = &m.functions.items[id];
        const lengths = [_]u64{ 0, 1, 2, 3, 7, 15, 16, 31, 32, 33, 64, 97 };
        var expected: [lengths.len]Outcome = undefined;
        for (lengths, &expected) |len, *want| {
            want.* = (try outcome(a, &m, .{ .n = len, .x = 0, .p = 0, .q = 0, .fill = 3 })).?;
        }
        try testing.expect(try loop_lanes.run(a, f, a));
        try ssa.validateModule(a, &m);
        // The 32-turn unrolled block must interleave each load128 with its vadd_u64x2 (never 2 loads in a row).
        var found_unrolled = false;
        for (f.blocks.items) |blk| {
            var loads: u32 = 0;
            var prev_load = false;
            for (blk.inst_start + 1..blk.inst_end) |k| {
                const inst = f.insts.get(k);
                if (inst.op == .load128) {
                    try testing.expect(!prev_load);
                    prev_load = true;
                    loads += 1;
                } else if (inst.op == .v128 and ssa.VectorOp.decode(inst.aux) == .vadd_u64x2) {
                    prev_load = false;
                }
            }
            if (loads == 16) found_unrolled = true;
        }
        try testing.expect(found_unrolled);
        for (lengths, &expected) |len, *want| {
            const got = (try outcome(a, &m, .{ .n = len, .x = 0, .p = 0, .q = 0, .fill = 3 })).?;
            try testing.expectEqualDeep(want.*, got);
        }
    }
    // A load shared by two vector reductions is materialized once and reused by the second sum.
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "sum64_shared", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.declareVar(2, .u64);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    const mem = try b.param(0);
    const n = try b.param(3);
    const k = try b.param(4);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, zero);
    try b.writeVar(2, entry, zero);
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    const s1 = try b.readVar(1, head);
    const s2 = try b.readVar(2, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
    b.switchToBlock(body);
    const val = try b.load64(try b.gep(mem, i, 8), 0);
    try b.writeVar(1, body, try b.add(s1, val));
    try b.writeVar(2, body, try b.add(s2, try b.bitXor(val, k)));
    try b.writeVar(0, body, try b.add(i, one));
    try b.jump(head);
    try b.sealBlock(head);
    try b.sealBlock(body);
    try b.sealBlock(done);
    b.switchToBlock(done);
    try b.ret(try b.add(s1, s2));
    const id = try m.addFunction(a, try b.finish());
    const f = &m.functions.items[id];
    const lengths = [_]u64{ 0, 1, 2, 7, 8, 9, 32, 41 };
    var expected: [lengths.len]Outcome = undefined;
    for (lengths, &expected) |len, *want| {
        want.* = (try outcome(a, &m, .{ .n = len, .x = 0x55aa_1234, .p = 0, .q = 0, .fill = 3 })).?;
    }
    try testing.expect(try loop_lanes.run(a, f, a));
    try ssa.validateModule(a, &m);
    // 4 loads in the 8-turn vector body + 1 load in the 2-turn vector tail (no duplicate loads for s2).
    try testing.expectEqual(@as(usize, 5), std.mem.countScalar(Op, f.insts.items(.op), .load128));
    for (lengths, &expected) |len, *want| {
        const got = (try outcome(a, &m, .{ .n = len, .x = 0x55aa_1234, .p = 0, .q = 0, .fill = 3 })).?;
        try testing.expectEqualDeep(want.*, got);
    }
}

test "loop lanes vectorize bitwise xor, or, and reductions across u8, u16, u32, and u64" {
    const a = testing.allocator;
    const ops = [_]Op{ .bit_xor, .bit_or, .bit_and };
    const widths = [_]u32{ 1, 2, 4, 8 };
    const lengths = [_]u64{ 0, 1, 2, 3, 7, 15, 16, 17, 31, 32, 63, 64, 65, 97 };

    for (ops) |rop| {
        for (widths) |w| {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            var b = try ssa.SsaBuilder.init(a, "bit_red", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
            defer b.deinit();
            try b.declareVar(0, .u64);
            try b.declareVar(1, .u64);
            const entry = try b.createBlock();
            const head = try b.createBlock();
            const body = try b.createBlock();
            const done = try b.createBlock();
            b.switchToBlock(entry);
            const ptr = try b.param(0);
            const n = try b.param(3);
            const init_acc = try b.param(4);
            const zero = try b.constU64(0);
            const one = try b.constU64(1);
            try b.writeVar(0, entry, zero);
            try b.writeVar(1, entry, init_acc);
            try b.jump(head);
            b.switchToBlock(head);
            const i = try b.readVar(0, head);
            const acc = try b.readVar(1, head);
            try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
            b.switchToBlock(body);
            const addr = try b.gep(ptr, i, w);
            const elem = switch (w) {
                1 => try b.load8(addr, 0),
                2 => try b.load16(addr, 0),
                4 => try b.load32(addr, 0),
                8 => try b.load64(addr, 0),
                else => unreachable,
            };
            const next_acc = switch (rop) {
                .bit_xor => try b.bitXor(acc, elem),
                .bit_or => try b.bitOr(acc, elem),
                .bit_and => try b.bitAnd(acc, elem),
                else => unreachable,
            };
            try b.writeVar(1, body, next_acc);
            try b.writeVar(0, body, try b.add(i, one));
            try b.jump(head);
            try b.sealBlock(head);
            try b.sealBlock(body);
            try b.sealBlock(done);
            b.switchToBlock(done);
            try b.ret(acc);
            const id = try m.addFunction(a, try b.finish());
            const f = &m.functions.items[id];

            const init_vals = [_]u64{ 0, math.maxInt(u64), 0xdead_beef_cafe_00aa };
            var expected: [init_vals.len][lengths.len]Outcome = undefined;
            for (init_vals, &expected) |iv, *row| {
                for (lengths, row) |len, *want| {
                    want.* = (try outcome(a, &m, .{ .n = len, .x = iv, .p = 0, .q = 0, .fill = 6 })).?;
                }
            }
            try testing.expect(try loop_lanes.run(a, f, a));
            try ssa.validateModule(a, &m);
            try testing.expect(std.mem.countScalar(Op, f.insts.items(.op), .load128) >= 1);
            for (init_vals, &expected) |iv, *row| {
                for (lengths, row) |len, *want| {
                    const got = (try outcome(a, &m, .{ .n = len, .x = iv, .p = 0, .q = 0, .fill = 6 })).?;
                    try testing.expectEqualDeep(want.*, got);
                }
            }
        }
    }
}

test "loop lanes vectorize unsigned min and max reductions across u8, u16, and u32" {
    const a = testing.allocator;
    const widths = [_]u32{ 1, 2, 4 };
    const lengths = [_]u64{ 0, 1, 2, 3, 7, 15, 16, 17, 31, 32, 64, 65, 97 };

    for ([_]bool{ true, false }) |is_min| {
        for (widths) |w| {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            var b = try ssa.SsaBuilder.init(a, "ext_red", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
            defer b.deinit();
            try b.declareVar(0, .u64);
            try b.declareVar(1, .u64);
            const entry = try b.createBlock();
            const head = try b.createBlock();
            const body = try b.createBlock();
            const done = try b.createBlock();
            b.switchToBlock(entry);
            const ptr = try b.param(0);
            const n = try b.param(3);
            const init_acc = try b.param(4);
            try b.writeVar(0, entry, try b.constU64(0));
            try b.writeVar(1, entry, init_acc);
            try b.jump(head);
            b.switchToBlock(head);
            const i = try b.readVar(0, head);
            const acc = try b.readVar(1, head);
            try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
            b.switchToBlock(body);
            const addr = try b.gep(ptr, i, w);
            const elem = switch (w) {
                1 => try b.load8(addr, 0),
                2 => try b.load16(addr, 0),
                4 => try b.load32(addr, 0),
                else => unreachable,
            };
            const cond = try b.cmp(.cmp_ult, elem, acc);
            const next_acc = if (is_min)
                try b.select(.u64, cond, elem, acc)
            else
                try b.select(.u64, cond, acc, elem);
            try b.writeVar(1, body, next_acc);
            try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
            try b.jump(head);
            try b.sealBlock(head);
            try b.sealBlock(body);
            try b.sealBlock(done);
            b.switchToBlock(done);
            try b.ret(acc);
            const id = try m.addFunction(a, try b.finish());
            const f = &m.functions.items[id];

            const init_vals = [_]u64{ 0, 42, 500, math.maxInt(u64) };
            var expected: [init_vals.len][lengths.len]Outcome = undefined;
            for (init_vals, &expected) |iv, *row| {
                for (lengths, row) |len, *want| {
                    want.* = (try outcome(a, &m, .{ .n = len, .x = iv, .p = 0, .q = 0, .fill = 9 })).?;
                }
            }
            try testing.expect(try loop_lanes.run(a, f, a));
            try ssa.validateModule(a, &m);
            try testing.expect(std.mem.countScalar(Op, f.insts.items(.op), .load128) >= 1);
            for (init_vals, &expected) |iv, *row| {
                for (lengths, row) |len, *want| {
                    const got = (try outcome(a, &m, .{ .n = len, .x = iv, .p = 0, .q = 0, .fill = 9 })).?;
                    try testing.expectEqualDeep(want.*, got);
                }
            }
        }
    }
}

test "loop lanes vectorize f32 and f64 element-wise saxpy/daxpy bit-exactly" {
    const a = testing.allocator;
    const lengths = [_]u64{ 0, 1, 2, 3, 4, 7, 8, 15, 16, 17, 33 };
    inline for (.{ 4, 8 }) |w| {
        const fty: ssa.IrType = if (w == 4) .f32 else .f64;
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "axpy", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        try b.declareVar(0, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const base_mem = try b.param(0);
        const p_off = try b.param(1);
        const q_off = try b.param(2);
        const n = try b.param(3);
        const alpha_bits = try b.param(4);
        const alpha = try b.reinterpret(alpha_bits, fty);
        const px = try b.gep(base_mem, p_off, 1);
        const py = try b.gep(base_mem, q_off, 1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
        b.switchToBlock(body);
        const ax = try b.gep(px, i, w);
        const ay = try b.gep(py, i, w);
        const lx = if (w == 4) try b.load32(ax, 0) else try b.load64(ax, 0);
        const ly = if (w == 4) try b.load32(ay, 0) else try b.load64(ay, 0);
        const fx = try b.reinterpret(lx, fty);
        const fy = try b.reinterpret(ly, fty);
        const res = try b.fadd(try b.fmul(alpha, fx), try b.fneg(fy));
        const res_bits = try b.reinterpret(res, .u64);
        if (w == 4) try b.store32(ay, res_bits, 0) else try b.store64(ay, res_bits, 0);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        try b.sealBlock(body);
        try b.sealBlock(done);
        b.switchToBlock(done);
        try b.ret(n);
        const id = try m.addFunction(a, try b.finish());
        const f = &m.functions.items[id];

        const alpha_raw: u64 = if (w == 4)
            @as(u32, @bitCast(@as(f32, 1.75)))
        else
            @bitCast(@as(f64, 1.75));
        var expected: [lengths.len]Outcome = undefined;
        for (lengths, &expected) |len, *want| {
            want.* = (try outcome(a, &m, .{ .n = len, .x = alpha_raw, .p = 0, .q = 384, .fill = 12 })).?;
        }
        try testing.expect(try loop_lanes.run(a, f, a));
        try ssa.validateModule(a, &m);
        try testing.expect(std.mem.countScalar(Op, f.insts.items(.op), .store128) >= 2);
        for (lengths, &expected) |len, *want| {
            const got = (try outcome(a, &m, .{ .n = len, .x = alpha_raw, .p = 0, .q = 384, .fill = 12 })).?;
            try testing.expectEqualDeep(want.*, got);
        }
    }
}

test "constant single-group inner loop vectorizes straight-line and promotes outer stack accumulator" {
    const a = testing.allocator;
    const pipeline = @import("../pipeline.zig");
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "chunk16_dot", &.{ .ptr, .ptr, .u64 }, .f32);
    defer b.deinit();
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    const entry = try b.createBlock();
    const outer_head = try b.createBlock();
    const inner_head = try b.createBlock();
    const inner_body = try b.createBlock();
    const outer_latch = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    const pa = try b.param(0);
    const pb = try b.param(1);
    const n = try b.param(2);
    const acc = try b.stackAlloc(64, 16);
    const zero_u64 = try b.constU64(0);
    const zero_v = try b.v128(.vsplat64, zero_u64, ssa.NONE);
    for (0..4) |k| try b.store128(acc, zero_v, @intCast(k * 16));
    try b.writeVar(0, entry, zero_u64);
    try b.jump(outer_head);

    b.switchToBlock(outer_head);
    const i = try b.readVar(0, outer_head);
    try b.writeVar(1, outer_head, zero_u64);
    try b.branch(try b.cmp(.cmp_ult, i, n), inner_head, exit);

    b.switchToBlock(inner_head);
    const k = try b.readVar(1, inner_head);
    try b.branch(try b.cmp(.cmp_ult, k, try b.constU64(16)), inner_body, outer_latch);

    b.switchToBlock(inner_body);
    const chunk_a = try b.gep(pa, i, 64);
    const chunk_b = try b.gep(pb, i, 64);
    const xa = try b.reinterpret(try b.load32(try b.gep(chunk_a, k, 4), 0), .f32);
    const xb = try b.reinterpret(try b.load32(try b.gep(chunk_b, k, 4), 0), .f32);
    const slot_p = try b.gep(acc, k, 4);
    const cur = try b.reinterpret(try b.load32(slot_p, 0), .f32);
    try b.store32(slot_p, try b.fadd(cur, try b.fmul(xa, xb)), 0);
    try b.writeVar(1, inner_body, try b.add(k, try b.constU64(1)));
    try b.jump(inner_head);
    try b.sealBlock(inner_head);
    try b.sealBlock(inner_body);

    b.switchToBlock(outer_latch);
    try b.sealBlock(outer_latch);
    try b.writeVar(0, outer_latch, try b.add(i, try b.constU64(1)));
    try b.jump(outer_head);
    try b.sealBlock(outer_head);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    var sum = try b.reinterpret(try b.load32(acc, 0), .f32);
    for (1..16) |lane| sum = try b.fadd(sum, try b.reinterpret(try b.load32(acc, @intCast(lane * 4)), .f32));
    try b.ret(sum);

    const before = try m.addFunction(a, try b.finish());
    var opt_f = try m.functions.items[before].clone(a);
    _ = try pipeline.optimizeFunc(a, &opt_f);
    try ssa.validateFunc(a, &opt_f, null);
    const ops = opt_f.insts.items(.op);
    // Inner 0..16 loop collapses straight-line and all four 16-byte accumulator slices promote to outer-loop vector
    // phis.
    try testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
    try testing.expect(std.mem.findScalar(Op, ops, .store128) == null);
    try testing.expect(std.mem.countScalar(Op, ops, .load128) >= 8);
    var vec_phis: usize = 0;
    for (ops, opt_f.insts.items(.ty)) |op, ty| {
        if (op == .phi and ty.isVector()) vec_phis += 1;
    }
    try testing.expect(vec_phis >= 4);

    const after = try m.addFunction(a, opt_f);
    var run: ssa.Interp = .init(a, &m, .{});
    const mem_a = try run.allocate(3 * 64, 16);
    const mem_b = try run.allocate(3 * 64, 16);
    for (0..3 * 16) |idx| {
        const va: u32 = @bitCast(@as(f32, @floatFromInt(idx + 1)) * 0.25);
        const vb: u32 = @bitCast(@as(f32, @floatFromInt(48 - idx)) * 0.5);
        try run.store(.{ .slot = mem_a }, @intCast(idx * 4), 4, .{ .word = va });
        try run.store(.{ .slot = mem_b }, @intCast(idx * 4), 4, .{ .word = vb });
    }
    for ([_]u64{ 0, 1, 3 }) |chunks| {
        const args = [_]ssa.Interp.Value{ .{ .slot = mem_a }, .{ .slot = mem_b }, .{ .word = chunks } };
        run.fuel = 200_000;
        const want = (try run.call(before, &args)).word;
        run.fuel = 200_000;
        try testing.expectEqual(want, (try run.call(after, &args)).word);
    }
}

test "non-escaping stack accumulator with memory-loaded pointers and tree-reduction promotes cleanly" {
    const a = testing.allocator;
    const pipeline = @import("../pipeline.zig");
    var m: ssa.Module = .{};
    defer m.deinit(a);
    // `ptrs` holds two pointers (`pa`, `pb`) loaded from memory so their origins are `.unknown`.
    var b = try ssa.SsaBuilder.init(a, "batched_tree_dot", &.{ .ptr, .u64, .u64 }, .f32);
    defer b.deinit();
    try b.declareVar(0, .u64); // outer row index
    try b.declareVar(1, .f32); // outer running total
    try b.declareVar(2, .u64); // chunk index
    try b.declareVar(3, .u64); // inner 0..16 index
    try b.declareVar(4, .u64); // reduction loop index
    const entry = try b.createBlock();
    const row_head = try b.createBlock();
    const row_body = try b.createBlock();
    const chunk_head = try b.createBlock();
    const inner_head = try b.createBlock();
    const inner_body = try b.createBlock();
    const chunk_latch = try b.createBlock();
    const red8_head = try b.createBlock();
    const red8_body = try b.createBlock();
    const red4_head = try b.createBlock();
    const red4_body = try b.createBlock();
    const red2_head = try b.createBlock();
    const red2_body = try b.createBlock();
    const row_latch = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    const ptrs = try b.param(0);
    const rows = try b.param(1);
    const chunks = try b.param(2);
    const zero_u64 = try b.constU64(0);
    const one_u64 = try b.constU64(1);
    const zero_f32 = try b.constTyped(.f32, 0);
    try b.writeVar(0, entry, zero_u64);
    try b.writeVar(1, entry, zero_f32);
    try b.jump(row_head);

    b.switchToBlock(row_head);
    const r = try b.readVar(0, row_head);
    const total = try b.readVar(1, row_head);
    try b.branch(try b.cmp(.cmp_ult, r, rows), row_body, exit);

    b.switchToBlock(row_body);
    try b.sealBlock(row_body);
    const pa = try b.load64(ptrs, 0);
    const pb = try b.load64(ptrs, 8);
    // Stack accumulator allocated inside the outer loop (non-entry block).
    const acc = try b.stackAlloc(64, 4);
    for (0..16) |lane| try b.store32(acc, zero_u64, @intCast(lane * 4));
    try b.writeVar(2, row_body, zero_u64);
    try b.jump(chunk_head);

    b.switchToBlock(chunk_head);
    const c = try b.readVar(2, chunk_head);
    try b.writeVar(3, chunk_head, zero_u64);
    try b.branch(try b.cmp(.cmp_ult, c, chunks), inner_head, red8_head);

    b.switchToBlock(inner_head);
    const k = try b.readVar(3, inner_head);
    try b.branch(try b.cmp(.cmp_ult, k, try b.constU64(16)), inner_body, chunk_latch);

    b.switchToBlock(inner_body);
    try b.sealBlock(inner_body);
    const chunk_off = try b.shl(c, try b.constU64(6));
    const lane_off = try b.shl(k, try b.constU64(2));
    const ca = try b.add(try b.add(pa, chunk_off), lane_off);
    const cb = try b.add(try b.add(pb, chunk_off), lane_off);
    const xa = try b.reinterpret(try b.load32(ca, 0), .f32);
    const xb = try b.reinterpret(try b.load32(cb, 0), .f32);
    const slot_p = try b.add(acc, lane_off);
    const cur = try b.reinterpret(try b.load32(slot_p, 0), .f32);
    try b.store32(slot_p, try b.fadd(cur, try b.fmul(xa, xb)), 0);
    try b.writeVar(3, inner_body, try b.add(k, one_u64));
    try b.jump(inner_head);
    try b.sealBlock(inner_head);

    b.switchToBlock(chunk_latch);
    try b.sealBlock(chunk_latch);
    try b.writeVar(2, chunk_latch, try b.add(c, one_u64));
    try b.jump(chunk_head);
    try b.sealBlock(chunk_head);

    // Tree-reduction loops: 0..8, 0..4, 0..2.
    inline for (.{
        .{ red8_head, red8_body, red4_head, 8 },
        .{ red4_head, red4_body, red2_head, 4 },
        .{ red2_head, red2_body, row_latch, 2 },
    }) |stage| {
        const hd = stage[0];
        const bd = stage[1];
        const nxt = stage[2];
        const half: u64 = stage[3];
        b.switchToBlock(hd);
        if (hd == red8_head) {
            try b.writeVar(4, chunk_head, zero_u64);
        }
        const idx = try b.readVar(4, hd);
        try b.branch(try b.cmp(.cmp_ult, idx, try b.constU64(half)), bd, nxt);
        b.switchToBlock(bd);
        try b.sealBlock(bd);
        const lo_p = try b.gep(acc, idx, 4);
        const hi_p = try b.gep(acc, try b.add(idx, try b.constU64(half)), 4);
        const lv = try b.reinterpret(try b.load32(lo_p, 0), .f32);
        const hv = try b.reinterpret(try b.load32(hi_p, 0), .f32);
        try b.store32(lo_p, try b.fadd(lv, hv), 0);
        try b.writeVar(4, bd, try b.add(idx, one_u64));
        try b.jump(hd);
        try b.sealBlock(hd);
        if (nxt != row_latch) try b.writeVar(4, hd, zero_u64);
    }

    b.switchToBlock(row_latch);
    try b.sealBlock(row_latch);
    const s0 = try b.reinterpret(try b.load32(acc, 0), .f32);
    const s1 = try b.reinterpret(try b.load32(acc, 4), .f32);
    try b.writeVar(1, row_latch, try b.fadd(total, try b.fadd(s0, s1)));
    try b.writeVar(0, row_latch, try b.add(r, one_u64));
    try b.jump(row_head);
    try b.sealBlock(row_head);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(total);

    const before = try m.addFunction(a, try b.finish());
    var opt_f = try m.functions.items[before].clone(a);
    _ = try pipeline.optimizeFunc(a, &opt_f);
    try ssa.validateFunc(a, &opt_f, null);
    const ops = opt_f.insts.items(.op);
    try testing.expect(std.mem.findScalar(Op, ops, .stack_alloc) == null);
    try testing.expect(std.mem.findScalar(Op, ops, .store128) == null);
    try testing.expect(std.mem.findScalar(Op, ops, .store32) == null);
    try testing.expect(std.mem.countScalar(Op, ops, .load128) >= 8);
    var vec_phis: usize = 0;
    for (ops, opt_f.insts.items(.ty)) |op, ty| {
        if (op == .phi and ty.isVector()) vec_phis += 1;
    }
    try testing.expect(vec_phis >= 4);

    const after = try m.addFunction(a, opt_f);
    var run: ssa.Interp = .init(a, &m, .{});
    const mem_a = try run.allocate(3 * 64, 16);
    const mem_b = try run.allocate(3 * 64, 16);
    const tbl = try run.allocate(16, 8);
    try run.store(.{ .slot = tbl }, 0, 8, .{ .slot = mem_a });
    try run.store(.{ .slot = tbl }, 8, 8, .{ .slot = mem_b });
    for (0..3 * 16) |idx| {
        const va: u32 = @bitCast(@as(f32, @floatFromInt(idx + 1)) * 0.125);
        const vb: u32 = @bitCast(@as(f32, @floatFromInt(48 - idx)) * 0.25);
        try run.store(.{ .slot = mem_a }, @intCast(idx * 4), 4, .{ .word = va });
        try run.store(.{ .slot = mem_b }, @intCast(idx * 4), 4, .{ .word = vb });
    }
    for ([_][2]u64{ .{ 0, 3 }, .{ 2, 0 }, .{ 2, 1 }, .{ 3, 3 } }) |cfg| {
        const args = [_]ssa.Interp.Value{ .{ .slot = tbl }, .{ .word = cfg[0] }, .{ .word = cfg[1] } };
        run.fuel = 400_000;
        const want = (try run.call(before, &args)).word;
        run.fuel = 400_000;
        try testing.expectEqual(want, (try run.call(after, &args)).word);
    }
}

test "escaping stack accumulator keeps alias check against memory-loaded pointer" {
    const a = testing.allocator;
    const loop_form = @import("../loop_form.zig");
    var m: ssa.Module = .{};
    defer m.deinit(a);
    // `table` receives the escaped address of `acc`, and `chosen_slot` loads either `acc + 4` (overlapping!)
    // or `acc + 64` (disjoint) through memory so its origin is `.unknown`.
    var b = try ssa.SsaBuilder.init(a, "escaped_acc_alias", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    try b.declareVar(0, .u64);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    const table = try b.param(0);
    const alias_self = try b.param(1);
    const acc = try b.stackAlloc(128, 8);
    // Escape `acc` by storing its address into caller-visible `table`.
    try b.store64(table, acc, 0);
    for (0..32) |k| try b.store32(acc, try b.constU64(k + 1), @intCast(k * 4));
    const alias_ptr = try b.gep(acc, try b.constU64(4), 1);
    const disjoint_ptr = try b.gep(acc, try b.constU64(64), 1);
    const chosen_slot = try b.stackAlloc(8, 8);
    try b.store64(
        chosen_slot,
        try b.select(.ptr, try b.cmp(.cmp_ne, alias_self, try b.constU64(0)), alias_ptr, disjoint_ptr),
        0,
    );
    const src = try b.load64(chosen_slot, 0);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(head);

    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    try b.branch(try b.cmp(.cmp_ult, i, try b.constU64(16)), body, exit);

    b.switchToBlock(body);
    try b.sealBlock(body);
    const off = try b.shl(i, try b.constU64(2));
    const dst_p = try b.add(acc, off);
    const src_p = try b.add(src, off);
    const v = try b.add(try b.load32(dst_p, 0), try b.load32(src_p, 0));
    try b.store32(dst_p, v, 0);
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    var total = try b.constU64(0);
    for (0..16) |k| total = try b.add(total, try b.load32(acc, @intCast(k * 4)));
    try b.ret(total);

    const before = try m.addFunction(a, try b.finish());
    // Negative control: `loop_form` must NOT classify `dst_p` vs `src_p` as `.apart` when `acc` escaped.
    {
        var arena: heap.ArenaAllocator = .init(a);
        defer arena.deinit();
        const r = (try loop_form.Reader.init(arena.allocator(), &m.functions.items[before], &.{})).?;
        const form = try r.form(head);
        var saw_non_apart = false;
        for (form.pairs) |p| {
            if (p.write != p.other and p.how != .apart) saw_non_apart = true;
        }
        try testing.expect(saw_non_apart);
    }

    var opt_f = try m.functions.items[before].clone(a);
    _ = try loop_lanes.run(a, &opt_f, a);
    try ssa.validateFunc(a, &opt_f, null);
    const after = try m.addFunction(a, opt_f);

    var run: ssa.Interp = .init(a, &m, .{});
    const table_mem = try run.allocate(8, 8);
    for ([_]u64{ 0, 1 }) |do_alias| {
        const args = [_]ssa.Interp.Value{ .{ .slot = table_mem }, .{ .word = do_alias } };
        run.fuel = 200_000;
        const want = (try run.call(before, &args)).word;
        run.fuel = 200_000;
        try testing.expectEqual(want, (try run.call(after, &args)).word);
    }
}

test "loop lanes vectorize f32-to-f64 widening loops bit-exactly" {
    const a = testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "widen_mul_loop", &.{ .ptr, .ptr, .ptr, .u64 }, .void);
    defer b.deinit();
    try b.declareVar(0, .u64);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    const pa = try b.param(0);
    const pb = try b.param(1);
    const po = try b.param(2);
    const n = try b.param(3);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(head);

    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, exit);

    b.switchToBlock(body);
    const fa = try b.convertFloat(try b.reinterpret(try b.load32(try b.gep(pa, i, 4), 0), .f32), .f64, false);
    const fb = try b.convertFloat(try b.reinterpret(try b.load32(try b.gep(pb, i, 4), 0), .f32), .f64, false);
    try b.store64(try b.gep(po, i, 8), try b.reinterpret(try b.fmul(fa, fb), .u64), 0);
    try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    try b.sealBlock(body);

    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(ssa.NONE);

    var raw = try b.finish();
    raw.param_noalias_mask = 0b111;
    const before = try m.addFunction(a, raw);
    var opt_f = try m.functions.items[before].clone(a);
    try testing.expect(try loop_lanes.run(a, &opt_f, a));
    try ssa.validateFunc(a, &opt_f, null);

    var saw_lo: usize = 0;
    var saw_hi: usize = 0;
    for (opt_f.insts.items(.op), opt_f.insts.items(.aux)) |op, aux| {
        if (op == .v128) {
            if (ssa.VectorOp.decode(aux)) |vop| {
                if (vop == .vf32_to_f64_lo) saw_lo += 1;
                if (vop == .vf32_to_f64_hi) saw_hi += 1;
            }
        }
    }
    try testing.expect(saw_lo >= 2);
    try testing.expect(saw_hi >= 2);

    const after = try m.addFunction(a, opt_f);
    var run: ssa.Interp = .init(a, &m, .{});
    const max_n: usize = 13;
    const sa = try run.allocate(max_n * 4, 16);
    const sb = try run.allocate(max_n * 4, 16);
    const so0 = try run.allocate(max_n * 8, 16);
    const so1 = try run.allocate(max_n * 8, 16);
    const edge_f32 = [_]f32{
        -0.0,
        @bitCast(@as(u32, 0x0000_0001)),
        math.inf(f32),
        -math.inf(f32),
        math.nan(f32),
        1.5,
        -3.25,
        0.125,
        1024.75,
        -0.5,
        @bitCast(@as(u32, 0x007f_ffff)),
        42.0,
        -7.75,
    };
    for (0..max_n) |idx| {
        try run.store(.{ .slot = sa }, @intCast(idx * 4), 4, .{ .word = @as(u32, @bitCast(edge_f32[idx])) });
        try run.store(.{ .slot = sb }, @intCast(idx * 4), 4, .{
            .word = @as(u32, @bitCast(edge_f32[(idx + 5) % max_n])),
        });
    }
    for ([_]u64{ 0, 1, 3, 4, 5, 8, 9, 13 }) |len| {
        run.fuel = 200_000;
        _ = try run.call(before, &.{ .{ .slot = sa }, .{ .slot = sb }, .{ .slot = so0 }, .{ .word = len } });
        run.fuel = 200_000;
        _ = try run.call(after, &.{ .{ .slot = sa }, .{ .slot = sb }, .{ .slot = so1 }, .{ .word = len } });
        for (0..@intCast(len)) |idx| {
            const w0 = try (try run.load(.{ .slot = so0 }, @intCast(idx * 8), 8)).bits();
            const w1 = try (try run.load(.{ .slot = so1 }, @intCast(idx * 8), 8)).bits();
            try testing.expectEqual(w0, w1);
        }
    }
}
