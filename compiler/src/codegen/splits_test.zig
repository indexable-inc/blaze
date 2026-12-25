//! Tests of `splits.zig` and `splits_check.zig`: what a split wins, what it needs, and that the proof finds what is
//! wrong.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Function = ssa.Function;
const Id = ssa.ValueId;
const arm = @import("aarch64/regalloc.zig");
const Whole = arm.Splits.Plan;
const regalloc = @import("regalloc.zig");
const splits = @import("splits.zig");
const splits_check = @import("splits_check.zig");
const heap = std.heap;
const mem = std.mem;

/// Two loops one after the other. `inner` is read in the first only, and lives across a rare call behind it.
/// `across` lives through the first loop without a read in it.
fn sample(a: Allocator) !Function {
    var b = try ssa.SsaBuilder.init(a, "lives", &.{ .ptr, .u64, .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const middle = try b.createBlock();
    const slow = try b.createBlock();
    const last = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const p = try b.param(0);
    const inner = try b.param(1);
    const across = try b.param(2);
    const turns = try b.param(3);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.writeVar(0, entry, turns);
    try b.writeVar(1, entry, turns);
    try b.jump(loop);
    b.switchToBlock(loop);
    const left = try b.sub(try b.readVar(0, loop), try b.load64(p, 8));
    const sum = try b.add(try b.bitXor(try b.readVar(1, loop), inner), try b.load64(p, 16));
    try b.store64(p, sum, 0);
    try b.writeVar(0, loop, left);
    try b.writeVar(1, loop, sum);
    try b.branch(left, loop, middle);
    try b.sealBlock(loop);
    b.switchToBlock(middle);
    try b.sealBlock(middle);
    try b.branch(sum, last, slow);
    b.switchToBlock(slow);
    try b.sealBlock(slow);
    const answer = try b.call(0, .u64, &.{sum});
    try b.store64(p, answer, 24);
    try b.jump(last);
    b.switchToBlock(last);
    const again = try b.sub(try b.readVar(0, last), try b.load64(p, 32));
    try b.store64(p, try b.bitXor(again, across), 40);
    try b.writeVar(0, last, again);
    try b.branch(again, last, exit);
    try b.sealBlock(last);
    b.switchToBlock(exit);
    try b.sealBlock(exit);
    try b.ret(try b.add(inner, across));
    return b.finish();
}

/// Leaves the allocator the registers of `pool` alone.
fn only(pool: []const u5) void {
    regalloc.withheld = ~@as(u32, 0);
    for (pool) |r| regalloc.withheld &= ~(@as(u32, 1) << r);
}

/// Loops one after the other. Each reads and writes one of `variables`, which live through all of them, and is passed
/// over if that is 0.
pub fn rounds(a: Allocator, size: struct { count: usize, variables: u31, stores: usize }) !Function {
    var b = try ssa.SsaBuilder.init(a, "rounds", &.{.ptr}, .u64);
    var last = try b.createBlock();
    b.switchToBlock(last);
    try b.sealBlock(last);
    const p = try b.param(0);
    for (0..size.variables) |v| {
        try b.declareVar(@intCast(v), .u64);
        try b.writeVar(@intCast(v), last, try b.load64(p, @intCast(8 * v)));
    }
    for (0..size.count) |i| {
        const v: u32 = @intCast(i % size.variables);
        const loop = try b.createBlock();
        const exit = try b.createBlock();
        try b.branch(try b.readVar(v, last), loop, exit);
        b.switchToBlock(loop);
        const next = try b.sub(try b.readVar(v, loop), try b.load64(p, 8 * size.variables));
        for (0..size.stores) |_| try b.store64(p, next, 8 * size.variables + 8);
        try b.writeVar(v, loop, next);
        try b.branch(next, loop, exit);
        try b.sealBlock(loop);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        last = exit;
    }
    var sum = try b.readVar(0, last);
    for (1..size.variables) |v| sum = try b.bitXor(sum, try b.readVar(@intCast(v), last));
    try b.ret(sum);
    return b.finish();
}

test "a value that waits through a loop gives its register to one that the loop reads" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const f = try sample(a);
    defer regalloc.withheld = 0;
    var split: usize = 0;
    for (2..9) |n| {
        only(([_]u5{ 9, 10, 11, 12, 13, 14, 15, 1 })[0..n]);
        const whole = try Whole.init(a, &f, .native, null, &.{});
        const x = try arm.Splits.run(a, &f, .native, null);
        try t.expect(x.plan.cost() <= whole.cost());
        if (x.map.len == 0) continue;
        try t.expect(x.plan.cost() < whole.cost());
        // With two registers a web only moves, as a whole.
        if (x.plan.func.insts.len == f.insts.len) continue;
        split += 1;
        // What is new is in a register or takes a value out of one.
        const ops = x.plan.func.insts.items(.op);
        for (f.blocks.items, x.plan.func.blocks.items) |old, new| {
            try t.expect(new.inst_end - new.inst_start >= old.inst_end - old.inst_start);
        }
        try t.expect(mem.findScalar(ssa.Op, ops, .copy) != null or
            mem.count(ssa.Op, ops, &.{.phi}) > mem.count(ssa.Op, f.insts.items(.op), &.{.phi}));
    }
    try t.expect(split != 0);
}

test "splitting webs of many values needs little memory" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    // Eight values for five registers. A cut makes new names here, as each loop has a way around it.
    const f = try rounds(arena.allocator(), .{ .count = 1000, .variables = 8, .stores = 0 });
    defer regalloc.withheld = 0;
    only(&.{ 9, 10, 11, 12, 13 });
    splits.always_in_test = true;
    defer splits.always_in_test = false;
    const room = try t.allocator.alloc(u8, 12 << 20);
    defer t.allocator.free(room);
    var small = heap.FixedBufferAllocator.init(room);
    const x = try arm.Splits.run(small.allocator(), &f, .native, null);
    try t.expect(x.plan.func.insts.len > f.insts.len);
}

test "the proof of a split finds each wrong name" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const f = try sample(a);
    defer regalloc.withheld = 0;
    var planted: usize = 0;
    for (2..9) |n| {
        only(([_]u5{ 9, 10, 11, 12, 13, 14, 15, 1 })[0..n]);
        const x = try arm.Splits.run(a, &f, .native, null);
        if (x.map.len == 0) continue;
        const good = x.plan.func;
        try splits_check.prove(a, &f, good, x.map);
        // Each read of a word reads each other word in turn. Another name of the same value may be right, if it is made
        // on every way before.
        for (0..good.insts.len) |i| {
            var uses = good.operands(i);
            var k: usize = 0;
            while (uses.next()) |use| : (k += 1) {
                for (good.insts.items(.ty), 0..) |ty, v| {
                    if (v == use.value or ty != good.insts.items(.ty)[use.value]) continue;
                    if (originOf(good, x.map, @intCast(v)) == originOf(good, x.map, use.value)) continue;
                    var bad = try good.clone(a);
                    replace(&bad, i, k, @intCast(v));
                    var fault: splits_check.Fault = .{};
                    try t.expectError(error.WrongAllocation, splits_check.run(a, &f, &bad, x.map, &fault));
                    try t.expect(fault.what.len != 0);
                    planted += 1;
                }
            }
        }
    }
    try t.expect(planted > 100);
}

/// The old value behind a name, found by walking and not as the proof does it.
fn originOf(f: *const Function, map: []const Id, v: Id) Id {
    var x = v;
    for (0..f.insts.len) |_| {
        if (mem.findScalar(Id, map, x)) |old| return @intCast(old);
        x = if (f.insts.items(.op)[x] == .copy) f.insts.items(.lhs)[x] else for (f.phiArgsOf(x)) |inc| {
            if (inc.value != x) break inc.value;
        } else unreachable;
    }
    unreachable;
}

/// Makes input `k` of instruction `i` read `v`.
fn replace(f: *Function, i: usize, k: usize, v: Id) void {
    var inst = f.insts.get(i);
    var direct = inst.directOperands();
    var at: usize = 0;
    while (direct.next()) |use| : (at += 1) {
        if (at == k) {
            use.setDirect(&inst, v);
            return f.insts.set(i, inst);
        }
    }
    const start = inst.lhs + k - at;
    if (inst.op == .phi) f.phi_incomings.items[start].value = v else f.call_args.items[start] = v;
}
