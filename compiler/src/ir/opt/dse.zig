//! Block-local dead store elimination. The window contains only writes
//! with no intervening potential observer. Only intact writes forward. Eviction
//! forgets an opportunity, never evidence of an alias.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bits = @import("../../fast/bitset.zig").Bitset;
const Id = ssa.ValueId;
const Function = ssa.Function;

const Access = @import("memory_ssa.zig").Access;
const mem = std.mem;
const testing = std.testing;

const Write = struct {
    addr: Access,
    id: Id,
    value: Id,
    overwritten: u8 = 0,

    fn forward(w: Write, f: *Function, load: Id) bool {
        const ty = f.insts.items(.ty)[load];
        const v = f.insts.get(w.value);
        // Narrow stores truncate and loads zero-extend even on a u64 path.
        if (v.op == .const_u64 and ty == .u64) {
            const mask = @as(u64, std.math.maxInt(u64)) >> @as(u6, @intCast(64 - w.addr.width * 8));
            f.insts.set(load, ssa.Inst.makeConst(ty, v.constVal() & mask));
            return true;
        }
        if (v.ty != ty) return false;
        if (w.addr.width < 8 and (v.op.accessWidth() == 0 or v.op.accessWidth() > w.addr.width)) return false;
        f.insts.set(load, .{ .op = .copy, .ty = ty, .lhs = w.value });
        return true;
    }
};

const Window = struct {
    pending: [8]Write = undefined,
    len: usize = 0,
    changed: bool = false,

    fn discard(self: *Window, f: *Function, id: Id) void {
        f.insts.set(id, .{ .op = .nop, .ty = .void });
        self.changed = true;
    }

    fn access(self: *Window, f: *Function, id: Id, comptime store: bool, width: u8) void {
        const inst = f.insts.get(id);
        const addr = Access.init(f, inst.lhs, if (store) inst.aux else inst.rhs, width);
        var k: usize = 0;
        while (k < self.len) {
            const old = self.pending[k];
            if (!old.addr.overlaps(addr, f)) {
                k += 1;
                continue;
            }
            if (store) {
                // A wide fill can die one narrow store at a time. Only the
                // same pointer proves coverage. Never count a gap twice or
                // forward the original value after any partial overwrite.
                const next = @as(u64, old.addr.offset) + old.overwritten;
                if (addr.ptr == old.addr.ptr and addr.offset == next) {
                    const covered = old.overwritten + width;
                    if (covered < old.addr.width) {
                        self.pending[k].overwritten = covered;
                        k += 1;
                        continue;
                    }
                    self.discard(f, old.id);
                } else if (addr.covers(old.addr)) self.discard(f, old.id);
            } else if (old.overwritten == 0 and
                addr.ptr == old.addr.ptr and
                addr.offset == old.addr.offset and
                addr.width == old.addr.width and
                old.forward(f, id))
            {
                // The forwarded load no longer observes memory.
                self.changed = true;
                return;
            }
            self.len -= 1;
            self.pending[k] = self.pending[self.len];
        }
        if (store) {
            if (self.len == self.pending.len) self.len = 0;
            self.pending[self.len] = .{ .addr = addr, .id = id, .value = inst.rhs };
            self.len += 1;
        }
    }
};

/// Reuse the pass's EscapeScan proof. Only direct, unescaped slots qualify
/// at return. Only a total, pure call can neither observe the pending
/// store nor prevent the later overwrite from executing.
pub fn run(f: *Function, forwarding_local: Bits, facts: []const ssa.Attributes) bool {
    var window: Window = .{};
    const ops = f.insts.items(.op);
    for (f.blocks.items) |block| {
        window.len = 0;
        var i = block.inst_start;
        while (i < block.inst_end) : (i += 1) {
            switch (ops[i]) {
                .store8, .store16, .store32, .store64, .store128 => window.access(f, i, true, ops[i].accessWidth()),
                .load8, .load16, .load32, .load64, .load128 => window.access(f, i, false, ops[i].accessWidth()),
                .ret => for (window.pending[0..window.len]) |w| {
                    if (w.addr.base == .slot and forwarding_local.get(w.addr.ptr))
                        window.discard(f, w.id);
                },
                .memchr, .peek128, .sfi_load8, .sfi_load64, .udiv, .sdiv, .urem => window.len = 0,
                .call => if (!ssa.Attributes.movable(facts, f, i)) {
                    window.len = 0;
                },
                else => if (ops[i].isSideEffecting()) {
                    window.len = 0;
                },
            }
        }
    }
    return window.changed;
}

const empty: Bits = .{ .words = &.{}, .bit_len = 0 };

test "DSE forwards across disjoint writes and kills fully covered stores" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "writes", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    const x = try b.param(1);
    try b.store64(p, x, 0);
    try b.store32(p, x, 8);
    const v = try b.load64(p, 0);
    try b.store64(p, x, 0);
    try b.store64(p, x, 7);
    try b.ret(v);
    var f = try b.finish();
    defer f.deinit(a);
    try testing.expect(run(&f, empty, &.{}));
    const ops = f.insts.items(.op);
    try testing.expectEqual(2, mem.countScalar(ssa.Op, ops, .nop));
    try testing.expectEqual(1, mem.countScalar(ssa.Op, ops, .copy));
}

test "DSE respects pointer aliasing, partial overlap, observers, fences and calls" {
    const a = testing.allocator;
    for (0..5) |case| {
        var b = try ssa.SsaBuilder.init(a, "barrier", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const q = try b.param(1);
        const x = try b.param(2);
        try b.store64(p, x, 0);
        switch (case) {
            0 => try b.store64(q, x, 8),
            1 => try b.store8(p, x, 7),
            2 => _ = try b.load8(q, 2),
            3 => try b.atomicFence(),
            else => _ = try b.call(0, .u64, &.{p}),
        }
        const result = try b.load64(p, 0);
        try b.store64(p, x, 0);
        try b.ret(result);
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!run(&f, empty, &.{}));
        f.param_noalias_mask = 1;
        try testing.expectEqual(case == 0 or case == 2, run(&f, empty, &.{}));
        if (case == 4) {
            try testing.expect(!run(&f, empty, &.{.{ .pure = true, .nounwind = true }}));
            try testing.expect(run(&f, empty, &.{.{ .pure = true, .nounwind = true, .removable = true }}));
        }
    }
}

test "DSE removes only private return stores and truncates narrow constants" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "private", &.{.ptr}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    const x = try b.stackAlloc(16, 8);
    const y = try b.stackAlloc(16, 8);
    const v = try b.constU64(0x12345678_abcd0123);
    try b.store32(x, v, 0);
    try b.store64(y, v, 0);
    try b.store64(p, y, 0);
    try b.ret(try b.load32(x, 0));
    var f = try b.finish();
    defer f.deinit(a);
    var slots = try Bits.init(a, f.insts.len);
    defer slots.deinit(a);
    const ops = f.insts.items(.op);
    slots.set(mem.findScalar(ssa.Op, ops, .stack_alloc).?);
    try testing.expect(run(&f, slots, &.{}));
    try testing.expectEqual(2, mem.countScalar(ssa.Op, ops, .store64));
    try testing.expectEqual(0, mem.countScalar(ssa.Op, ops, .store32));
    try testing.expectEqual(0xabcd0123, f.constValueAt(f.insts.items(.lhs)[ops.len - 1]));
}

// An independent byte-array model checks both the return value and every
// observable byte, including aliases at unaligned offsets.
test "DSE differential for disjoint, partially overlapping and equal addresses" {
    const Oracle = struct {
        bytes: [32]u8 = @splat(0xa5),
        result: u64 = undefined,

        fn evaluate(f: *const Function, q: usize, x: u64) !@This() {
            var state: @This() = .{};
            var values: [32]u64 = undefined;
            for (0..f.insts.len) |i| {
                const inst = f.insts.get(i);
                switch (inst.op) {
                    .block, .nop => {},
                    .param => values[i] = if (inst.aux == 0) 0 else if (inst.aux == 1) q else x,
                    .const_u64 => values[i] = inst.constVal(),
                    .copy => values[i] = values[inst.lhs],
                    .store64 => mem.writeInt(
                        u64,
                        state.bytes[values[inst.lhs] + inst.aux ..][0..8],
                        values[inst.rhs],
                        .little,
                    ),
                    .store32 => mem.writeInt(
                        u32,
                        state.bytes[values[inst.lhs] + inst.aux ..][0..4],
                        @truncate(values[inst.rhs]),
                        .little,
                    ),
                    .load64 => values[i] = mem.readInt(u64, state.bytes[values[inst.lhs] + inst.rhs ..][0..8], .little),
                    .load32 => values[i] = mem.readInt(u32, state.bytes[values[inst.lhs] + inst.rhs ..][0..4], .little),
                    .ret => {
                        state.result = values[inst.lhs];
                        return state;
                    },
                    else => return error.UnexpectedInstruction,
                }
            }
            return error.MissingReturn;
        }
    };
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "alias", &.{ .ptr, .ptr, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    const q = try b.param(1);
    const x = try b.param(2);
    const y = try b.constU64(0xdeadbeef_98765432);
    try b.store64(p, try b.constU64(0), 9);
    try b.store32(p, x, 9);
    try b.store32(p, y, 13);
    try b.store64(p, y, 1);
    try b.store64(p, x, 1);
    try b.store32(q, y, 0);
    const v = try b.load32(q, 0);
    try b.store32(q, x, 0);
    const result = try b.load64(p, 1);
    try b.store64(p, v, 16);
    try b.ret(result);
    var f = try b.finish();
    defer f.deinit(a);
    var prng = std.Random.DefaultPrng.init(0x4578);
    var inputs: [25]u64 = undefined;
    for (&inputs) |*input| input.* = prng.random().int(u64);
    inputs[0] = 0;
    inputs[24] = ~@as(u64, 0);
    var expected: [25]Oracle = undefined;
    for (&expected, 0..) |*out, k| out.* = try Oracle.evaluate(&f, k, inputs[k]);
    try testing.expect(run(&f, empty, &.{}));
    try testing.expectEqual(2, mem.countScalar(ssa.Op, f.insts.items(.op), .store64));
    for (expected, 0..) |out, k| try testing.expectEqualDeep(out, try Oracle.evaluate(&f, k, inputs[k]));
}

test "DSE keeps a partially overwritten fill visible to a wide read" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "partial", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    const x = try b.param(1);
    try b.store64(p, try b.constU64(0), 0);
    try b.store32(p, x, 0);
    const observed = try b.load64(p, 0);
    try b.store32(p, x, 4);
    try b.ret(observed);
    var f = try b.finish();
    defer f.deinit(a);
    try testing.expect(!run(&f, empty, &.{}));
}
