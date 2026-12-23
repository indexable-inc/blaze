//! Random programs, and whether a change keeps what they do. For tests alone.
//!
//! A program has branches in branches, loops that end, exits from the middle, checked accesses to an array of its
//! caller and to one of its own, and calls. Its constants and conditions repeat, so that many branches are decided
//! by earlier ones and many checks can be proved.
const std = @import("std");
const ssa = @import("mod.zig");
const Op = ssa.Op;
const Id = ssa.ValueId;
const Allocator = std.mem.Allocator;

/// What a program does to the word and to the array it is given.
const Outcome = struct {
    end: union(enum) { returned: u64, trapped },
    array: [array_bytes]u8,
};
const array_bytes = 64;
const words = 3;
const functions = 3;
const steps = 1 << 18;
const params = [_]ssa.IrType{.ptr} ++ @as([words]ssa.IrType, @splat(.u64));

pub fn program(a: Allocator, seed: u64) !ssa.Module {
    var m: ssa.Module = .{};
    errdefer m.deinit(a);
    var random = std.Random.DefaultPrng.init(seed);
    for (0..functions) |id| {
        var b = try ssa.SsaBuilder.init(a, "random", &params, .u64);
        defer b.deinit();
        var g: Generator = .{ .b = &b, .r = random.random(), .callees = @intCast(id) };
        try g.function();
        var f = try b.finish();
        errdefer f.deinit(a);
        _ = try m.addFunction(a, f);
    }
    return m;
}

/// Null when the program does what the interpreter cannot follow, such as a loop for longer than its fuel.
pub fn outcome(a: Allocator, m: *const ssa.Module, id: ssa.FnId, input: [words]u64) Allocator.Error!?Outcome {
    var i = ssa.Interp.init(a, m, .{ .fuel = steps });
    const array = i.allocate(array_bytes, 8) catch unreachable;
    for (0..array_bytes) |k| i.store(.{ .slot = array }, @intCast(k), 1, .{ .word = k *% 37 +% input[0] }) catch unreachable;
    var args: [1 + words]ssa.Interp.Value = undefined;
    args[0] = .{ .slot = array };
    for (args[1..], input) |*arg, word| arg.* = .{ .word = word };
    var out: Outcome = undefined;
    if (i.call(id, &args)) |v| {
        if (v != .word) return null;
        out.end = .{ .returned = v.word };
    } else |err| switch (err) {
        error.Trap => out.end = .trapped,
        error.Unknown => {
            std.log.debug("stopped at {?}", .{i.stopped});
            return null;
        },
        error.OutOfMemory => return error.OutOfMemory,
    }
    @memcpy(&out.array, i.mem[array.base..][0..array_bytes]);
    return out;
}

fn inputs(seed: u64) [8][words]u64 {
    const special = [_]u64{ 0, 1, 2, 3, 7, 8, 255, 1 << 31, std.math.maxInt(u32), 1 << 63, std.math.maxInt(u64) };
    var random = std.Random.DefaultPrng.init(~seed);
    const r = random.random();
    var all: [8][words]u64 = undefined;
    for (&all) |*input| for (input) |*word| {
        word.* = switch (r.uintLessThan(u8, 4)) {
            0 => r.int(u64),
            1 => special[r.uintLessThan(usize, special.len)],
            else => r.uintLessThan(u64, 10),
        };
    };
    return all;
}

/// error.Different when a program returns, stores or stops differently after `change`.
/// `change` keeps the number of the last function, and leaves a valid module.
pub fn check(a: Allocator, seeds: usize, change: anytype) !void {
    var compared: usize = 0;
    for (0..seeds) |seed| {
        errdefer std.debug.print("random program {d}\n", .{seed});
        var m = try program(a, seed);
        defer m.deinit(a);
        try ssa.validateModule(a, &m);
        const id: ssa.FnId = functions - 1;
        const all = inputs(seed);
        var before: [all.len]?Outcome = undefined;
        for (all, &before) |input, *o| o.* = try outcome(a, &m, id, input);
        try change(a, &m);
        try ssa.validateModule(a, &m);
        for (all, before) |input, o| {
            const want = o orelse continue;
            const got = try outcome(a, &m, id, input) orelse return error.Different;
            if (!std.meta.eql(want, got)) return error.Different;
            compared += 1;
        }
    }
    // Most of the programs must say something.
    try std.testing.expect(compared >= seeds * 4);
}

const Generator = struct {
    b: *ssa.SsaBuilder,
    r: std.Random,
    callees: u32,
    array: Id = undefined,
    own: Id = undefined,
    block: ssa.BlockId = 0,
    open: [5]Open = undefined,
    depth: u8 = 0,
    loops: u8 = 0,
    /// The latest conditions, so that some are asked twice.
    asked: [3]Question = @splat(.{ .op = .cmp_ult, .l = .{ .variable = 0 }, .r = .{ .constant = 5 } }),

    const variables = 5;
    const counters = variables;
    const compares = [_]Op{ .cmp_eq, .cmp_ne, .cmp_ult, .cmp_ule, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ult };
    const binaries = [_]Op{ .add, .sub, .mul, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .add, .sub, .add, .bit_and, .umulh, .udiv, .urem };
    const Operand = union(enum) { variable: u32, constant: u64 };
    const Question = struct { op: Op, l: Operand, r: Operand };
    const Open = struct { kind: enum { then, otherwise, loop }, next: ssa.BlockId, exit: ssa.BlockId, counter: u32 = 0, step: u64 = 1 };

    fn below(g: *Generator, n: u64) u64 {
        return g.r.uintLessThan(u64, n);
    }

    fn enter(g: *Generator, block: ssa.BlockId) void {
        g.block = block;
        g.b.switchToBlock(block);
    }

    fn function(g: *Generator) !void {
        const b = g.b;
        g.enter(try b.createBlock());
        for (0..variables + g.open.len) |v| try b.declareVar(@intCast(v), .u64);
        g.array = try b.param(0);
        for (0..words) |k| try b.writeVar(@intCast(k), g.block, try b.param(@intCast(k + 1)));
        for (words..variables + g.open.len) |v| try b.writeVar(@intCast(v), g.block, try b.constU64(v));
        g.own = try b.stackAlloc(array_bytes, 8);
        for (0..array_bytes / 8) |k| try b.store64(g.own, try b.constU64(k * 11), @intCast(8 * k));
        for (0..8 + g.below(32)) |_| try g.statement();
        while (g.depth != 0) try g.close();
        // A wrong value of any variable changes the result.
        var all = try b.readVar(0, g.block);
        for (1..variables) |v| all = try b.add(try b.mul(all, try b.constU64(31)), try b.readVar(@intCast(v), g.block));
        try b.ret(all);
    }

    fn operand(g: *Generator) Operand {
        const constants = [_]u64{ 0, 1, 2, 3, 5, 8, 8, 9, 16, 63, 64, 0xff, 0xffff, std.math.maxInt(u32), 1 << 63, std.math.maxInt(u64) };
        return switch (g.below(8)) {
            0, 1 => .{ .constant = constants[g.below(constants.len)] },
            // The counters are among them, so some loops have an index that is used.
            2 => .{ .variable = @intCast(counters + g.below(g.open.len)) },
            else => .{ .variable = @intCast(g.below(variables)) },
        };
    }

    fn read(g: *Generator, x: Operand) !Id {
        return switch (x) {
            .variable => |v| g.b.readVar(v, g.block),
            .constant => |c| g.b.constU64(c),
        };
    }

    fn condition(g: *Generator) !Id {
        const q = &g.asked[g.below(g.asked.len)];
        if (g.below(2) == 0) q.* = .{ .op = compares[g.below(compares.len)], .l = g.operand(), .r = g.operand() };
        const c = if (g.below(4) == 0) try g.b.cmp(q.op, try g.read(q.r), try g.read(q.l)) else try g.b.cmp(q.op, try g.read(q.l), try g.read(q.r));
        return if (g.below(6) == 0) g.b.cmp(.cmp_eq, c, try g.b.constU64(0)) else c;
    }

    fn write(g: *Generator, v: Id) !void {
        try g.b.writeVar(@intCast(g.below(variables)), g.block, v);
    }

    fn statement(g: *Generator) !void {
        switch (g.below(26)) {
            0...6 => try g.compute(),
            7, 8 => if (g.depth < g.open.len) try g.branch(),
            9 => if (g.depth < g.open.len and g.loops < 2) try g.loop(),
            10, 11, 12 => if (g.depth != 0) try g.close(),
            13 => try g.leave(),
            14, 15 => try g.checked(),
            16 => try g.write(try g.condition()),
            17 => try g.write(try g.b.select(.u64, try g.condition(), try g.read(g.operand()), try g.read(g.operand()))),
            18 => if (g.callees != 0) {
                const args = [_]Id{ if (g.below(2) == 0) g.array else g.own, try g.read(g.operand()), try g.read(g.operand()), try g.read(g.operand()) };
                try g.write(try g.b.call(@intCast(g.below(g.callees)), .u64, &args));
            },
            19 => try g.access(try g.b.bitAnd(try g.read(g.operand()), try g.b.constU64(7))),
            20, 21 => try g.signed(),
            22 => try g.rounded(),
            23, 24 => try g.packed_(),
            25 => try g.scaled(),
            else => unreachable,
        }
    }

    /// A word near zero, on both sides of it, or any word.
    fn near(g: *Generator) !Id {
        const b = g.b;
        const x = try g.read(g.operand());
        if (g.below(4) == 0) return x;
        const low = try b.bitAnd(x, try b.constU64(([_]u64{ 7, 0xff, 1023, 0xffff_ffff })[g.below(4)]));
        return b.sub(low, try b.constU64(([_]u64{ 0, 3, 100, 512, 1 << 31 })[g.below(5)]));
    }

    /// Arithmetic with a sign, with the test for an overflow that the front end writes.
    fn signed(g: *Generator) !void {
        const b = g.b;
        const l = try g.near();
        const r = if (g.below(3) == 0) try b.constU64(([_]u64{ 1, 3, 60, 0 -% @as(u64, 1), 0 -% @as(u64, 60), 1 << 62 })[g.below(6)]) else try g.near();
        const sign = try b.constU64(1 << 63);
        const kind = g.below(3);
        const v = switch (kind) {
            0 => try b.add(l, r),
            1 => try b.sub(l, r),
            else => try b.mul(l, r),
        };
        const bad = if (kind == 2)
            try b.cmp(.cmp_ne, try b.binop(.smulh, .u64, l, r), try b.binop(.asr, .u64, v, try b.constU64(63)))
        else
            try b.cmp(.cmp_ule, sign, try b.bitAnd(try b.bitXor(l, v), try b.bitXor(if (kind == 0) r else l, if (kind == 0) v else r)));
        if (g.below(2) == 0) {
            const over = try b.createBlock();
            const fits = try b.createBlock();
            try b.branch(bad, over, fits);
            g.enter(over);
            try b.trap();
            g.enter(fits);
        } else try g.write(bad);
        try g.write(if (g.below(4) == 0) try b.binop(.asr, .u64, try b.shl(v, try b.constU64(32)), try b.constU64(32)) else v);
    }

    /// A division with a sign, as it is or rounded down.
    fn rounded(g: *Generator) !void {
        const b = g.b;
        const x = try g.near();
        const by = ([_]u64{ 1, 2, 3, 7, 10, 60, 1461 })[g.below(7)];
        const d = try b.constU64(by);
        const q = try b.sdiv(x, d);
        const rest = try b.sub(x, try b.mul(q, d));
        const down = try b.cmp(.cmp_lt, rest, try b.constU64(0));
        try g.write(switch (g.below(4)) {
            0 => q,
            1 => rest,
            2 => try b.select(.u64, down, try b.sub(q, try b.constU64(1)), q),
            else => try b.select(.u64, down, try b.add(rest, d), rest),
        });
    }

    /// Two values in one word, and one of them out again.
    fn packed_(g: *Generator) !void {
        const b = g.b;
        const by = ([_]u64{ 1, 8, 32 })[g.below(3)];
        const width = try b.constU64(by);
        const mask = try b.constU64((@as(u64, 1) << @intCast(by)) - 1);
        const tag = try b.bitAnd(try g.read(g.operand()), mask);
        const load = try b.shl(try g.read(g.operand()), width);
        const both = switch (g.below(3)) {
            0 => try b.add(load, tag),
            1 => try b.bitOr(tag, load),
            else => try b.bitXor(load, tag),
        };
        if (g.below(3) == 0) try g.write(both);
        try g.write(switch (g.below(3)) {
            0 => try b.bitAnd(both, mask),
            1 => try b.lsr(both, width),
            else => try b.bitAnd(try b.lsr(both, width), try b.constU64(0xff)),
        });
    }

    /// A product of something small, divided again.
    fn scaled(g: *Generator) !void {
        const b = g.b;
        const small = try b.bitAnd(try g.read(g.operand()), try b.constU64(([_]u64{ 63, 1023, 0xffff, std.math.maxInt(u64) })[g.below(4)]));
        const by = [_]u64{ 1, 2, 3, 10, 60, 120, 1000 };
        const product = try b.mul(small, try b.constU64(by[g.below(by.len)]));
        try g.write(try b.udiv(product, try b.constU64(by[g.below(by.len)])));
    }

    fn compute(g: *Generator) !void {
        const op = binaries[g.below(binaries.len)];
        const l = try g.read(g.operand());
        var r = try g.read(g.operand());
        if (op == .udiv or op == .urem) r = try g.b.add(try g.b.bitAnd(r, try g.b.constU64(15)), try g.b.constU64(1));
        const v = try g.b.binop(op, .u64, l, r);
        const masks = [_]u64{ 0xff, 0xffff, std.math.maxInt(u32), 7 };
        try g.write(if (g.below(3) == 0) try g.b.bitAnd(v, try g.b.constU64(masks[g.below(masks.len)])) else v);
    }

    /// One of eight words of an array, or a part of one.
    fn access(g: *Generator, index: Id) !void {
        const b = g.b;
        const at = try b.gep(if (g.below(2) == 0) g.array else g.own, index, 8);
        const v = if (g.below(2) == 0) try g.read(g.operand()) else null;
        switch (g.below(5)) {
            0 => if (v) |x| try b.store8(at, x, @intCast(g.below(8))) else try g.write(try b.load8(at, @intCast(g.below(8)))),
            1 => if (v) |x| try b.store32(at, x, 4) else try g.write(try b.load32(at, 0)),
            else => if (v) |x| try b.store64(at, x, 0) else try g.write(try b.load64(at, 0)),
        }
    }

    /// An access that stops the program outside of the array.
    fn checked(g: *Generator) !void {
        const b = g.b;
        var index = try g.read(g.operand());
        if (g.below(8) != 0) index = try b.bitAnd(index, try b.constU64(@as(u64, 7) >> @intCast(g.below(3))));
        const inside = try b.createBlock();
        const outside = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ult, index, try b.constU64(8 - g.below(5) / 4 * g.below(8))), inside, outside);
        g.enter(outside);
        try b.trap();
        g.enter(inside);
        try g.access(index);
    }

    fn branch(g: *Generator) !void {
        const then = try g.b.createBlock();
        const otherwise = try g.b.createBlock();
        const exit = try g.b.createBlock();
        try g.b.branch(try g.condition(), then, otherwise);
        g.open[g.depth] = .{ .kind = .then, .next = otherwise, .exit = exit };
        g.depth += 1;
        g.enter(then);
    }

    fn loop(g: *Generator) !void {
        const b = g.b;
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        const counter: u32 = counters + g.depth;
        const step = 1 + g.below(2);
        const signed_ = g.below(4) == 0;
        try b.writeVar(counter, g.block, try b.constU64(if (signed_) 0 -% g.below(6) else g.below(3)));
        const limit = if (g.below(2) == 0) try b.constU64(g.below(12)) else try b.bitAnd(try g.read(g.operand()), try b.constU64(7));
        try b.jump(header);
        g.enter(header);
        try b.branch(try b.cmp(if (g.below(3) == 0) if (signed_) .cmp_le else .cmp_ule else if (signed_) .cmp_lt else .cmp_ult, try b.readVar(counter, header), limit), body, exit);
        g.open[g.depth] = .{ .kind = .loop, .next = header, .exit = exit, .counter = counter, .step = step };
        g.depth += 1;
        g.loops += 1;
        g.enter(body);
    }

    fn close(g: *Generator) !void {
        const o = &g.open[g.depth - 1];
        if (o.kind == .loop) {
            const next = try g.b.add(try g.b.readVar(o.counter, g.block), try g.b.constU64(o.step));
            try g.b.writeVar(o.counter, g.block, next);
            g.loops -= 1;
        }
        try g.b.jump(if (o.kind == .loop) o.next else o.exit);
        if (o.kind == .then) {
            o.kind = .otherwise;
            return g.enter(o.next);
        }
        g.enter(o.exit);
        g.depth -= 1;
    }

    /// Out of a loop or out of the function, on a condition.
    fn leave(g: *Generator) !void {
        const b = g.b;
        const stay = try b.createBlock();
        const at = g.below(@as(u64, g.depth) + 1);
        if (at < g.depth and g.open[at].kind == .loop) {
            try b.branch(try g.condition(), g.open[at].exit, stay);
        } else {
            const out = try b.createBlock();
            try b.branch(try g.condition(), out, stay);
            g.enter(out);
            if (g.below(8) == 0) try b.trap() else try b.ret(try g.read(g.operand()));
        }
        g.enter(stay);
    }
};

test "a random program does the same each time, and a wrong change of one is found" {
    const a = std.testing.allocator;
    try check(a, 200, struct {
        fn nothing(_: Allocator, _: *ssa.Module) !void {}
    }.nothing);
    var found: usize = 0;
    for (0..100) |seed| {
        var m = try program(a, seed);
        defer m.deinit(a);
        const all = inputs(seed);
        var before: [all.len]?Outcome = undefined;
        for (all, &before) |input, *o| {
            o.* = try outcome(a, &m, functions - 1, input);
        }
        // Every comparison with a bound lets one more through.
        for (m.functions.items) |*f| for (f.insts.items(.op)) |*op| {
            if (op.* == .cmp_ult) op.* = .cmp_ule;
        };
        for (all, before) |input, o| {
            const want = o orelse continue;
            const got = try outcome(a, &m, functions - 1, input) orelse continue;
            if (std.meta.eql(want, got)) continue;
            found += 1;
            break;
        }
    }
    try std.testing.expect(found >= 10);
}
