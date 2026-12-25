//! Random programs over fields of stack slots: words, halves and whole vectors, copied by words, kept
//! across branches and loops, and read only where a tag says that they were written. The interpreter
//! below has no slots in registers and knows no pass, so it says what the program means.
const std = @import("std");
const testing = std.testing;
const ssa = @import("../../ir/ssa/mod.zig");
const opt = @import("../../ir/opt.zig");
const fixture = @import("fixture.zig");
const fold = ssa.meaning.binary;
const lanes = ssa.meaning.packet;
const Id = ssa.ValueId;
const math = std.math;
const mem = std.mem;

const word_vars = 5;
const vector_vars = 4;
const first_vector = 8;
const first_counter = 16;
const buffer_size = 64;
const slot_sizes = [_]u32{ 16, 32, 48, 24 };

const vector_ops = [_]ssa.VectorOp{
    .vand128,     .vor128,      .vxor128,     .vadd_u8x16,  .vadd_u16x8,  .vadd_u32x4,  .vadd_u64x2,
    .vsub_u8x16,  .vsub_u16x8,  .vsub_u32x4,  .vsub_u64x2,  .vmul_u8x16,  .vmul_u16x8,  .vmul_u32x4,
    .vmul_u64x2,  .veq_u8x16,   .veq_u16x8,   .veq_u32x4,   .vgt_i8x16,   .vgt_i16x8,   .vgt_i32x4,
    .vqadd_u8x16, .vqadd_u16x8, .vqadd_i8x16, .vqadd_i16x8, .vqsub_u8x16, .vqsub_u16x8, .vqsub_i8x16,
    .vqsub_i16x8, .vlow_u8x16,  .vlow_u16x8,  .vlow_u32x4,  .vlow_u64x2,  .vhigh_u8x16, .vhigh_u16x8,
    .vhigh_u32x4, .vhigh_u64x2,
} ++
    if (@import("builtin").cpu.arch == .aarch64)
        [_]ssa.VectorOp{
            .veven_u8x16,  .veven_u16x8,  .veven_u32x4, .vodd_u8x16, .vodd_u16x8, .vodd_u32x4, .vpairs_u8x16,
            .vpairs_u16x8, .vpairs_u32x4,
        }
    else
        [_]ssa.VectorOp{};
/// What makes a mask of a vector, and asks one whether it is.
const mask_ops = [_]ssa.VectorOp{
    .veq_u8x16,
    .veq_u16x8,
    .veq_u32x4,
    .vgt_i8x16,
    .vgt_i16x8,
    .vgt_i32x4,
    .vxor128,
    .vand128,
    .vor128,
};
const word_ops = [_]ssa.VectorOp{
    .vword0,
    .vword1,
    .vmask_u8x16,
    .vsum_u64x2,
    .vsum_f64x2,
    .vsum_u8x16,
    .vsum_u32x4,
} ++
    if (@import("builtin").cpu.arch == .aarch64) [_]ssa.VectorOp{ .max, .min } else [_]ssa.VectorOp{};
const lane_shifts = [_]ssa.VectorOp{
    .vshl_u8x16, .vshl_u16x8, .vshl_u32x4, .vshl_u64x2, .vshr_u8x16, .vshr_u16x8, .vshr_u32x4, .vshr_u64x2,
    .vshr_i8x16, .vshr_i16x8, .vshr_i32x4, .vshr_i64x2,
};

/// By lanes that differ, by one number for all, and round in a circle.
fn shift(g: *Generator) !Id {
    const b = g.b;
    const x = try g.vector();
    const op = lane_shifts[g.r.uintLessThan(usize, lane_shifts.len)];
    if (g.r.uintLessThan(u32, 3) == 0) return b.v128(op, x, try g.vector());
    const bits = 8 * op.shifts().?;
    const by = g.r.uintLessThan(u64, bits);
    const lane = math.maxInt(u64) / (@as(u64, math.maxInt(u64)) >> @intCast(64 - @as(u7, @intCast(bits))));
    const first = try b.v128(op, x, try b.v128(.vsplat64, try b.constU64(by * lane), ssa.NONE));
    if (g.r.boolean()) return first;
    const back = try b.v128(
        lane_shifts[g.r.uintLessThan(usize, 8) / 4 * 4 + math.log2_int(u64, bits / 8)],
        x,
        try b.v128(.vsplat64, try b.constU64((bits - by) % bits * lane), ssa.NONE),
    );
    return b.v128(if (g.r.boolean()) .vor128 else .vxor128, first, back);
}

const types = [_]ssa.IrType{ .u8x16, .u32x4, .u64x2, .f64x2 };

const Generator = struct {
    b: *ssa.SsaBuilder,
    r: std.Random,
    p: Id,
    slots: [slot_sizes.len]Id = undefined,
    /// A tag, then a value that is there only when the tag is 1.
    maybe: [2]Id = undefined,
    counters: u32 = 0,

    const Maybe = struct { size: u32, at: u32 };
    const maybes = [2]Maybe{ .{ .size = 32, .at = 16 }, .{ .size = 24, .at = 1 } };

    /// A slot aligned to 16 bytes, or to more by rounding its address.
    fn allocate(g: *Generator, size: u32) !Id {
        const alignment = @as(u32, 16) << g.r.uintLessThan(u5, 3);
        if (alignment == 16) return g.b.stackAlloc(size, 16);
        const longer = try g.b.stackAlloc(size + alignment - 16, 16);
        return g.b.bitAnd(
            try g.b.add(longer, try g.b.constU64(alignment - 1)),
            try g.b.constU64(~@as(u64, alignment - 1)),
        );
    }

    fn word(g: *Generator) !Id {
        return g.b.readVar(g.r.uintLessThan(u32, word_vars), g.b.current_block);
    }

    fn vector(g: *Generator) !Id {
        return g.b.readVar(first_vector + g.r.uintLessThan(u32, vector_vars), g.b.current_block);
    }

    fn setWord(g: *Generator, v: Id) !void {
        try g.b.writeVar(g.r.uintLessThan(u32, word_vars), g.b.current_block, v);
    }

    fn setVector(g: *Generator, v: Id) !void {
        try g.b.writeVar(first_vector + g.r.uintLessThan(u32, vector_vars), g.b.current_block, v);
    }

    const Place = struct { base: Id, offset: u32 };

    fn place(g: *Generator, width: u32) Place {
        const k = g.r.uintLessThan(usize, slot_sizes.len + 1);
        const size = if (k == slot_sizes.len) buffer_size else slot_sizes[k];
        // Mostly a field of its own, sometimes across two of them.
        const step: u32 = if (g.r.uintLessThan(u32, 12) == 0) 1 else if (width == 16 and g.r.boolean()) 8 else width;
        return .{
            .base = if (k == slot_sizes.len) g.p else g.slots[k],
            .offset = g.r.uintLessThan(u32, (size - width) / step + 1) * step,
        };
    }

    fn copy(g: *Generator, from: Place, to: Place, size: u32) !void {
        var held: [2]Id = undefined;
        for (held[0 .. size / 8], 0..) |*v, i| v.* = try g.b.load64(from.base, from.offset + @as(u32, @intCast(8 * i)));
        for (held[0 .. size / 8], 0..) |v, i| try g.b.store64(to.base, v, to.offset + @as(u32, @intCast(8 * i)));
    }

    fn statement(g: *Generator, depth: u32) anyerror!void {
        const b = g.b;
        switch (g.r.uintLessThan(u32, if (depth == 0) 15 else 18)) {
            0 => {
                const ops = [_]ssa.Op{ .add, .sub, .bit_xor, .bit_and, .bit_or, .mul };
                try g.setWord(try b.binop(ops[g.r.uintLessThan(usize, ops.len)], .u64, try g.word(), try g.word()));
            },
            1 => if (g.r.boolean()) try g.setWord(try b.add(try g.word(), try b.constU64(g.r.int(u64)))) else {
                const bit = try b.cmp(.cmp_ult, try g.word(), try g.word());
                const to = g.place(8);
                try b.store64(to.base, bit, to.offset);
            },
            2, 3 => {
                const width = @as(u32, 1) << g.r.uintLessThan(u5, 4);
                const to = g.place(width);
                const v = try g.word();
                switch (width) {
                    1 => try b.store8(to.base, v, to.offset),
                    2 => try b.store16(to.base, v, to.offset),
                    4 => try b.store32(to.base, v, to.offset),
                    else => try b.store64(to.base, v, to.offset),
                }
            },
            4, 5 => {
                const width = @as(u32, 1) << g.r.uintLessThan(u5, 4);
                const from = g.place(width);
                try g.setWord(switch (width) {
                    1 => try b.load8(from.base, from.offset),
                    2 => try b.load16(from.base, from.offset),
                    4 => try b.load32(from.base, from.offset),
                    else => try b.load64(from.base, from.offset),
                });
            },
            6, 7 => {
                const to = g.place(16);
                try b.store128(to.base, try g.vector(), to.offset);
            },
            8, 9 => {
                const from = g.place(16);
                try g.setVector(try b.load128(types[g.r.uintLessThan(usize, types.len)], from.base, from.offset));
            },
            10 => if (g.r.uintLessThan(u32, 6) == 0) {
                try g.setVector(try b.window(try g.vector(), try g.vector(), g.r.intRangeAtMost(u4, 1, 15)));
            } else if (@import("builtin").cpu.arch == .aarch64 and g.r.uintLessThan(u32, 4) == 0)
                try g.setVector(try shift(g))
            else if (g.r.boolean())
                try g.setVector(try b.v128(
                    vector_ops[g.r.uintLessThan(usize, vector_ops.len)],
                    try g.vector(),
                    try g.vector(),
                ))
            else {
                const known = try b.v128(
                    .vsplat64,
                    try b.constU64(if (g.r.boolean()) 0 else math.maxInt(u64)),
                    ssa.NONE,
                );
                const x = try g.vector();
                const op = mask_ops[g.r.uintLessThan(usize, mask_ops.len)];
                try g.setVector(if (g.r.boolean()) try b.v128(op, x, known) else try b.v128(op, known, x));
            },
            11 => if (g.r.uintLessThan(u32, 4) == 0) {
                // A choice by a mask, which one instruction makes.
                const x = try g.vector();
                const y = try g.vector();
                try g.setVector(try b.v128(
                    .vxor128,
                    y,
                    try b.v128(.vand128, try g.vector(), try b.v128(.vxor128, x, y)),
                ));
            } else try g.setVector(if (g.r.boolean())
                try b.v128(.vsplat64, try g.word(), ssa.NONE)
            else
                try b.v128(.vwords, try g.word(), try g.word())),
            12 => {
                const pick = word_ops[g.r.uintLessThan(usize, word_ops.len)];
                const result = try b.v128(pick, try g.vector(), ssa.NONE);
                try g.setWord(if (pick.valueType().isFloat()) try b.reinterpret(result, .u64) else result);
            },
            13 => {
                const size: u32 = if (g.r.boolean()) 16 else 8;
                try g.copy(g.place(size), g.place(size), size);
            },
            14 => {
                // The same, with the operation on addresses.
                const to = g.place(16);
                const from = g.place(16);
                _ = try b.vector(.vadd_u8x16, try g.address(from), try g.address(from), try g.address(to));
            },
            15 => {
                const then = try b.createBlock();
                const other = try b.createBlock();
                const exit = try b.createBlock();
                try b.branch(try b.bitAnd(try g.word(), try b.constU64(1)), then, other);
                for ([_]u32{ then, other }) |way| {
                    try b.sealBlock(way);
                    b.switchToBlock(way);
                    for (0..g.r.uintLessThan(usize, 4)) |_| try g.statement(depth - 1);
                    try b.jump(exit);
                }
                try b.sealBlock(exit);
                b.switchToBlock(exit);
            },
            16 => {
                const head = try b.createBlock();
                const exit = try b.createBlock();
                const counter = first_counter + g.counters;
                g.counters += 1;
                try b.writeVar(counter, b.current_block, try b.constU64(0));
                try b.jump(head);
                b.switchToBlock(head);
                for (0..1 + g.r.uintLessThan(usize, 5)) |_| try g.statement(depth - 1);
                const next = try b.add(try b.readVar(counter, b.current_block), try b.constU64(1));
                try b.writeVar(counter, b.current_block, next);
                try b.branch(try b.cmp(.cmp_ult, next, try b.constU64(1 + g.r.uintLessThan(u64, 4))), head, exit);
                try b.sealBlock(head);
                try b.sealBlock(exit);
                b.switchToBlock(exit);
            },
            else => {
                const k = g.r.uintLessThan(usize, 2);
                const slot = g.maybe[k];
                const at = maybes[k].at;
                const some = try b.createBlock();
                const exit = try b.createBlock();
                const put = g.r.boolean();
                const tag = if (put) try b.bitAnd(try g.word(), try b.constU64(1)) else try b.load8(slot, 0);
                if (put) try b.store8(slot, tag, 0);
                try b.branch(tag, some, exit);
                try b.sealBlock(some);
                b.switchToBlock(some);
                if (put) {
                    if (g.r.boolean()) try b.store128(slot, try g.vector(), at) else {
                        try b.store64(slot, try g.word(), at);
                        try b.store64(slot, try g.word(), at + 8);
                    }
                } else if (g.r.boolean()) {
                    try g.setVector(try b.load128(.u8x16, slot, at));
                } else {
                    try g.copy(.{ .base = slot, .offset = at }, g.place(16), 16);
                }
                try b.jump(exit);
                try b.sealBlock(exit);
                b.switchToBlock(exit);
            },
        }
    }

    fn address(g: *Generator, x: Place) !Id {
        return if (x.offset == 0) x.base else g.b.add(x.base, try g.b.constU64(x.offset));
    }
};

fn generate(r: std.Random) !ssa.Function {
    var b = try fixture.builder("fields", &.{ .ptr, .u64 });
    defer b.deinit();
    var g: Generator = .{ .b = &b, .r = r, .p = try b.param(0) };
    const x = try b.param(1);
    for (0..word_vars) |k| try b.declareVar(@intCast(k), .u64);
    for (0..vector_vars) |k| try b.declareVar(@intCast(first_vector + k), .u8x16);
    for (0..word_vars) |k| try b.writeVar(@intCast(k), b.current_block, try b.add(x, try b.constU64(r.int(u64))));
    for (0..vector_vars) |k| {
        try b.writeVar(@intCast(first_vector + k), b.current_block, try b.load128(.u8x16, g.p, @intCast(16 * k)));
    }
    for (&g.slots, slot_sizes) |*slot, size| {
        slot.* = try g.allocate(size);
        var at: u32 = 0;
        while (at < size) : (at += 8) try b.store64(slot.*, try b.constU64(if (at == 0) 1 else at), at);
    }
    for (&g.maybe, Generator.maybes) |*slot, m| {
        slot.* = try g.allocate(m.size);
        try b.store8(slot.*, try b.constU64(0), 0);
    }
    for (0..3 + r.uintLessThan(usize, 12)) |_| try g.statement(3);
    var sum = try b.readVar(0, b.current_block);
    for (1..word_vars) |k| {
        sum = try b.add(try b.mul(sum, try b.constU64(31)), try b.readVar(@intCast(k), b.current_block));
    }
    for (g.slots, slot_sizes) |slot, size| {
        var at: u32 = 0;
        while (at < size) : (at += 8) sum = try b.add(try b.mul(sum, try b.constU64(31)), try b.load64(slot, at));
    }
    for (0..vector_vars) |k| {
        try b.store128(g.p, try b.readVar(@intCast(first_vector + k), b.current_block), @intCast(16 * k));
    }
    try b.ret(sum);
    return b.finish();
}

const Value = [2]u64;
const Memory = struct {
    bytes: []u8,

    fn at(m: Memory, address: u64, width: u32) ![]u8 {
        if (address + width > m.bytes.len) return error.OutOfBounds;
        return m.bytes[@intCast(address)..][0..width];
    }
};

fn interpret(a: mem.Allocator, f: *const ssa.Function, memory: Memory, args: [2]u64) !u64 {
    const values = try a.alloc(Value, f.insts.len);
    var top: u64 = buffer_size;
    for (f.insts.items(.op), f.insts.items(.lhs), values) |op, size, *v| {
        if (op == .stack_alloc) {
            top = mem.alignForward(u64, top, 16);
            v.* = .{ top, 0 };
            top += size;
        }
    }
    var block: u32 = 0;
    var from: u32 = ssa.NONE;
    var fuel: usize = 1 << 16;
    while (true) {
        const range = f.blocks.items[block];
        var joined: [32]Value = undefined;
        var count: usize = 0;
        var i = range.inst_start + 1;
        while (f.insts.items(.op)[i] == .phi) : (i += 1) {
            for (f.phiArgsOf(i)) |input| {
                if (input.block == from) {
                    joined[count] = values[input.value];
                }
            }
            count += 1;
        }
        @memcpy(values[range.inst_start + 1 ..][0..count], joined[0..count]);
        while (i < range.inst_end) : (i += 1) {
            fuel = math.sub(usize, fuel, 1) catch return error.Endless;
            const x = f.insts.get(i);
            switch (x.op) {
                .stack_alloc, .nop => {},
                .const_u64 => values[i] = .{ x.constVal(), 0 },
                .param => values[i] = .{ args[x.aux], 0 },
                .reinterpret => values[i] = .{
                    ssa.meaning.unary(x.op, f.insts.items(.ty)[x.lhs], x.ty, values[x.lhs][0]) orelse
                        return error.UnexpectedOp,
                    0,
                },
                .select => values[i] = values[if (values[x.lhs][0] != 0) x.rhs else x.aux],
                .load8, .load16, .load32, .load64, .load128 => {
                    var v: Value = @splat(0);
                    const width = x.op.accessWidth();
                    @memcpy(mem.asBytes(&v)[0..width], try memory.at(values[x.lhs][0] + x.rhs, width));
                    values[i] = v;
                },
                .store8, .store16, .store32, .store64, .store128 => {
                    const width = x.op.accessWidth();
                    @memcpy(try memory.at(values[x.lhs][0] + x.aux, width), mem.asBytes(&values[x.rhs])[0..width]);
                },
                .v128 => values[i] = lanes(x.aux, values[x.lhs], values[x.rhs]) orelse return error.UnexpectedOp,
                .vector => {
                    const operands = f.callArgsOf(i);
                    var in: [2]Value = undefined;
                    for (&in, operands[0..2]) |*v, address| {
                        @memcpy(mem.asBytes(v), try memory.at(values[address][0], 16));
                    }
                    const out = lanes(x.aux, in[0], in[1]) orelse return error.UnexpectedOp;
                    @memcpy(try memory.at(values[operands[2]][0], 16), mem.asBytes(&out));
                },
                .jump => {
                    from = block;
                    block = x.aux;
                },
                .branch => {
                    from = block;
                    block = if (values[x.lhs][0] != 0) x.rhs else x.aux;
                },
                .ret => return values[x.lhs][0],
                else => {
                    if (x.op.operands() != .pair) return error.UnexpectedOp;
                    values[i] = .{ fold(x.op, values[x.lhs][0], values[x.rhs][0]) orelse return error.UnexpectedOp, 0 };
                },
            }
        }
    }
}

fn check(seed: u64) !void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var prng = std.Random.DefaultPrng.init(seed);
    const r = prng.random();
    var module: ssa.Module = .{};
    defer module.deinit(testing.allocator);
    for (0..2) |k| {
        prng = .init(seed);
        var f = try generate(r);
        errdefer f.deinit(testing.allocator);
        // The second stays as it was written: the interpreter reads it, and nothing optimizes it below.
        if (k == 0) _ = try opt.optimizeFunc(testing.allocator, &f);
        _ = try module.addFunction(testing.allocator, f);
    }
    try ssa.validateModule(testing.allocator, &module);
    var code = try fixture.loadAsWritten(&module);
    defer code.deinit();
    for (0..4) |_| {
        const x = r.int(u64);
        var start: [buffer_size]u8 = undefined;
        r.bytes(&start);
        const memory: Memory = .{ .bytes = try a.alloc(u8, 4096) };
        r.bytes(memory.bytes);
        @memcpy(memory.bytes[0..buffer_size], &start);
        const want = try interpret(a, &module.functions.items[1], memory, .{ 0, x });
        for (0..2) |k| {
            var got: [buffer_size]u8 align(16) = start;
            try testing.expectEqual(want, try code.call2(@intCast(k), @intFromPtr(&got), x));
            try testing.expectEqualSlices(u8, memory.bytes[0..buffer_size], &got);
        }
    }
}

test "random programs keep the fields of a slot, whole and in halves, with every pass and with none" {
    for (0..2000) |seed| check(seed) catch |err| {
        if (err != error.SkipZigTest) std.debug.print("fields: seed {d}: {t}\n", .{ seed, err });
        return err;
    };
}
