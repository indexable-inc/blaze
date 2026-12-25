//! Bind distinct, non-overlapping buffers at launch. Each map writes its
//! last buffer. The producer's output is private to this pair and bound
//! to the consumer's first input. The fused ABI concatenates the remaining
//! buffers in order, followed by one shared tid.
const std = @import("std");
const gpu = @import("mod.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const validate = ssa.validateFunc;
const Builder = ssa.SsaBuilder;
const Id = ssa.ValueId;
const Allocator = std.mem.Allocator;
const mem = std.mem;
const testing = std.testing;

pub fn pair(
    a: Allocator,
    producer: *const ssa.Function,
    consumer: *const ssa.Function,
    name: []const u8,
) !ssa.Function {
    for ([_]*const ssa.Function{ producer, consumer }) |f| {
        try gpu.verifyGpuSafe(f);
        try validate(a, f, null);
        if (f.blocks.items.len != 1 or f.param_count < 2) return error.NotElementwise;
    }
    if (consumer.param_count < 3) return error.NoConsumerInput;
    const count = producer.param_count + consumer.param_count - 3;
    if (count > ssa.MAX_PARAMS) return error.TooManyBuffers;
    var types: [ssa.MAX_PARAMS]ssa.IrType = @splat(.ptr);
    types[count - 1] = .u32;
    var b = try Builder.init(a, name, types[0..count], .void);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const tid = try b.param(count - 1);
    const temp = try inlineMap(a, &b, producer, tid, 0, null);
    const result = try inlineMap(a, &b, consumer, tid, producer.param_count - 2, temp);
    try b.store32(try b.gep(try b.param(count - 2), tid, 4), result, 0);
    try b.ret(null);
    var f = try b.finish();
    errdefer f.deinit(a);
    try gpu.verifyGpuSafe(&f);
    try validate(a, &f, null);
    return f;
}

pub fn element(f: *const ssa.Function, id: Id) !u8 {
    const gep = f.insts.get(id);
    if (gep.op != .gep or gep.aux != 4 or gep.ty != .ptr) return error.NotElementwise;
    const base = f.insts.get(gep.lhs);
    const index = f.insts.get(gep.rhs);
    if (base.op != .param or base.aux >= f.param_count - 1 or index.op != .param or index.aux != f.param_count - 1) {
        return error.NotElementwise;
    }
    return @intCast(base.aux);
}

fn scalar(ids: []const Id, id: Id) !Id {
    if (id >= ids.len or ids[id] == ssa.NONE) return error.NotScalar;
    return ids[id];
}

// Keep pointers out of ids. All accepted arithmetic commutes with taking
// the low 32 bits, so removing store32 -> zero-extended load32 is exact.
fn inlineMap(a: Allocator, b: *Builder, f: *const ssa.Function, tid: Id, start: u8, temp: ?Id) !Id {
    const ids = try a.alloc(Id, f.insts.len);
    defer a.free(ids);
    @memset(ids, ssa.NONE);
    var result: ?Id = null;
    var used = false;
    const output = f.param_count - 2;
    for (0..f.insts.len) |i| {
        const inst = f.insts.get(i);
        switch (inst.op) {
            .block, .ret, .nop => {},
            .param => {
                if (inst.ty != f.param_types[inst.aux]) return error.InvalidGpuSignature;
                if (inst.ty == .u32) ids[i] = tid;
            },
            .gep => _ = try element(f, @intCast(i)),
            .const_u64 => {
                if (inst.ty != .u32 and inst.ty != .u64) return error.NotScalar;
                ids[i] = try b.constTyped(inst.ty, inst.constVal());
            },
            .add, .sub, .mul, .bit_xor, .bit_and, .bit_or => {
                if (inst.ty != .u32 and inst.ty != .u64) return error.NotScalar;
                ids[i] = try b.binop(inst.op, inst.ty, try scalar(ids, inst.lhs), try scalar(ids, inst.rhs));
            },
            .load32 => {
                const slot = try element(f, inst.lhs);
                if (slot == output or inst.rhs != 0 or inst.ty != .u64) return error.NotElementwise;
                if (slot == 0 and temp != null) {
                    ids[i] = temp.?;
                    used = true;
                } else {
                    const p = try b.param(start + slot - @as(u8, @intFromBool(temp != null)));
                    ids[i] = try b.load32(try b.gep(p, tid, 4), 0);
                }
            },
            .store32 => {
                if (result != null or inst.aux != 0 or try element(f, inst.lhs) != output) return error.NotElementwise;
                result = try scalar(ids, inst.rhs);
            },
            else => return error.NotElementwise,
        }
    }
    if (temp != null and !used) return error.NoConsumerInput;
    return result orelse error.MissingOutput;
}

fn example(producer: bool) !ssa.Function {
    var b = try Builder.init(
        testing.allocator,
        if (producer) "produce" else "consume",
        &.{ .ptr, .ptr, .ptr, .u32 },
        .void,
    );
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const tid = try b.param(3);
    const x = try b.load32(try b.gep(try b.param(0), tid, 4), 0);
    const y = try b.load32(try b.gep(try b.param(1), tid, 4), 0);
    const k = try b.constTyped(.u32, if (producer) 3 else 0x5a);
    const v = try b.binop(if (producer) .mul else .bit_xor, .u32, x, k);
    try b.store32(try b.gep(try b.param(2), tid, 4), try b.binop(.add, .u32, v, y), 0);
    try b.ret(null);
    return b.finish();
}

pub fn checkTargets() !void {
    const a = testing.allocator;
    var p = try example(true);
    defer p.deinit(a);
    var c = try example(false);
    defer c.deinit(a);
    var f = try pair(a, &p, &c, "merged");
    defer f.deinit(a);
    try testing.expectEqual(5, f.param_count);
    try testing.expectEqual(3, mem.countScalar(ssa.Op, f.insts.items(.op), .load32));
    try testing.expectEqual(1, mem.countScalar(ssa.Op, f.insts.items(.op), .store32));
    inline for (comptime std.meta.tags(gpu.GpuTarget)) |target| {
        const bytes = try gpu.emitKernel(a, &f, target);
        defer a.free(bytes);
        if (target == .spirv) try gpu.validateSpirv(bytes);
    }
    const load = mem.findScalar(ssa.Op, c.insts.items(.op), .load32) orelse return error.MissingLoad;
    c.insts.items(.rhs)[load] = 4;
    try testing.expectError(error.NotElementwise, pair(a, &p, &c, "shifted"));
}

pub fn benchmark() !void {
    if (!gpu.msl.supported) return error.SkipZigTest;
    const a = testing.allocator;
    var p = try example(true);
    defer p.deinit(a);
    var c = try example(false);
    defer c.deinit(a);
    var f = try pair(a, &p, &c, "merged");
    defer f.deinit(a);
    const n = 1 << 20;
    const Pool = @import("ring_pool.zig").Pool;
    const sizes: [6]usize = @splat(n * 4);
    var pool = try Pool.init(a, testing.io, &sizes);
    defer pool.deinit();
    const ps = try gpu.emitKernel(a, &p, .metal_msl);
    defer a.free(ps);
    const cs = try gpu.emitKernel(a, &c, .metal_msl);
    defer a.free(cs);
    const fs = try gpu.emitKernel(a, &f, .metal_msl);
    defer a.free(fs);
    const produce = try pool.pipeline(ps, p.name);
    const consume = try pool.pipeline(cs, c.name);
    const merged = try pool.pipeline(fs, f.name);
    for (pool.words(0), pool.words(1), pool.words(2), 0..) |*x, *y, *z, i| {
        const k: u32 = @intCast(i);
        x.* = k *% 0x9e3779b9;
        y.* = k ^ 0xcafebabe;
        z.* = k *% 0xdeadbeef;
    }
    const repeats = 17;
    var split_times: [repeats]f64 = undefined;
    var fused_times: [repeats]f64 = undefined;
    // Alternate equal command buffers, discarding one warm-up pair.
    for (0..repeats + 1) |i| {
        try pool.begin();
        try pool.dispatch(produce, &.{ 0, 1, 3 }, n, 256);
        try pool.dispatch(consume, &.{ 3, 2, 4 }, n, 256);
        const two = try pool.finish();
        try pool.begin();
        try pool.dispatch(merged, &.{ 0, 1, 2, 5 }, n, 256);
        const one = try pool.finish();
        if (i != 0) {
            split_times[i - 1] = two;
            fused_times[i - 1] = one;
        }
    }
    mem.sort(f64, &split_times, {}, std.sort.asc(f64));
    mem.sort(f64, &fused_times, {}, std.sort.asc(f64));
    const split = split_times[repeats / 2];
    const fused = fused_times[repeats / 2];
    for (pool.words(0), pool.words(1), pool.words(2), pool.words(4), pool.words(5)) |x, y, z, u, v| {
        try testing.expectEqual(((x *% 3 +% y) ^ 0x5a) +% z, u);
        try testing.expectEqual(u, v);
    }
    std.debug.print(
        "Metal fusion {d} elements, median split {d:.2} us {d:.2} GB/s, fused {d:.2} us {d:.2} GB/s, {d:.2}x speedup\n",
        .{ n, split, n * 24 / (split * 1000), fused, n * 16 / (fused * 1000), split / fused },
    );
}
