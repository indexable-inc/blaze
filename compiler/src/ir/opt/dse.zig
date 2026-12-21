//! Block-local dead store elimination. The window contains only writes
//! with no intervening potential observer or overlapping write. Eviction
//! forgets an opportunity, never evidence of an alias.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bits = @import("../../l1_frontier.zig").DenseBitset;
const Id = ssa.ValueId;
const Function = ssa.Function;

const Base = enum { slot, parameter, unknown };

const Access = struct {
    ptr: Id,
    offset: u32,
    width: u8,
    base: Base,

    fn init(f: *const Function, ptr: Id, offset: u32, width: u8) Access {
        const base: Base = switch (f.insts.items(.op)[ptr]) {
            .stack_alloc => if (@as(u64, offset) + width <= f.insts.items(.lhs)[ptr]) .slot else .unknown,
            .param => .parameter,
            else => .unknown,
        };
        return .{ .ptr = ptr, .offset = offset, .width = width, .base = base };
    }

    fn end(self: Access) u64 {
        return @as(u64, self.offset) + self.width;
    }

    fn overlaps(a: Access, b: Access, f: *const Function) bool {
        if (a.ptr == b.ptr) return a.offset < b.end() and b.offset < a.end();
        // An incoming pointer cannot denote storage in this activation.

        if (a.base == .unknown or b.base == .unknown) return true;
        if (a.base != .parameter or b.base != .parameter) return false;
        if (f.param_noalias_mask == 0) return true;
        const i = f.insts.items(.aux)[a.ptr];
        const j = f.insts.items(.aux)[b.ptr];
        if (i == j or i >= 32 or j >= 32) return true;
        const pair = (@as(u32, 1) << @intCast(i)) | (@as(u32, 1) << @intCast(j));
        return f.param_noalias_mask & pair == 0;
    }

    fn covers(a: Access, b: Access) bool {
        return a.ptr == b.ptr and a.offset <= b.offset and a.end() >= b.end();
    }
};

const Write = struct {
    addr: Access,
    id: Id,
    value: Id,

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
        if (w.addr.width < 8 and v.op != .load8 and !(w.addr.width == 4 and v.op == .load32)) return false;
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
                if (addr.covers(old.addr)) self.discard(f, old.id);
            } else if (addr.ptr == old.addr.ptr and addr.offset == old.addr.offset and addr.width == old.addr.width and old.forward(f, id)) {
                // The pending writes are pairwise disjoint and the load no
                // longer reads memory. Keep the store eligible for deletion.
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
/// at return. A call, fence or non-scalar read closes the window.
pub fn run(f: *Function, forwarding_local: Bits) bool {
    var window: Window = .{};
    const ops = f.insts.items(.op);
    for (f.blocks.items) |block| {
        window.len = 0;
        var i = block.inst_start;
        while (i < block.inst_end) : (i += 1) {
            switch (ops[i]) {
                .store8 => window.access(f, i, true, 1),
                .store32 => window.access(f, i, true, 4),
                .store64 => window.access(f, i, true, 8),
                .load8 => window.access(f, i, false, 1),
                .load32 => window.access(f, i, false, 4),
                .load64 => window.access(f, i, false, 8),
                .ret => for (window.pending[0..window.len]) |w| {
                    if (w.addr.base == .slot and forwarding_local.get(w.addr.ptr))
                        window.discard(f, w.id);
                },
                .memchr, .sfi_load8, .sfi_load64, .udiv, .sdiv, .urem => window.len = 0,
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
    const a = std.testing.allocator;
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
    try std.testing.expect(run(&f, empty));
    const ops = f.insts.items(.op);
    try std.testing.expectEqual(2, std.mem.countScalar(ssa.Op, ops, .nop));
    try std.testing.expectEqual(1, std.mem.countScalar(ssa.Op, ops, .copy));
}

test "DSE respects pointer aliasing, partial overlap, observers, fences and calls" {
    const a = std.testing.allocator;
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
        try std.testing.expect(!run(&f, empty));
        f.param_noalias_mask = 1;
        try std.testing.expectEqual(case == 0 or case == 2, run(&f, empty));
    }
}

test "DSE removes only private return stores and truncates narrow constants" {
    const a = std.testing.allocator;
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
    slots.set(std.mem.findScalar(ssa.Op, ops, .stack_alloc).?);
    try std.testing.expect(run(&f, slots));
    try std.testing.expectEqual(2, std.mem.countScalar(ssa.Op, ops, .store64));
    try std.testing.expectEqual(0, std.mem.countScalar(ssa.Op, ops, .store32));
    try std.testing.expectEqual(0xabcd0123, f.constValueAt(f.insts.items(.lhs)[ops.len - 1]));
}

// An independent byte-array model checks both the return value and every
// observable byte, including aliases at unaligned offsets.
test "DSE differential for disjoint, partially overlapping and equal addresses" {
    const Oracle = struct {
        bytes: [32]u8 = @splat(0xa5),
        result: u64 = undefined,

        fn evaluate(f: *const Function, q: usize) !@This() {
            var state: @This() = .{};
            var values: [32]u64 = undefined;
            for (0..f.insts.len) |i| {
                const inst = f.insts.get(i);
                switch (inst.op) {
                    .block, .nop => {},
                    .param => values[i] = if (inst.aux == 0) 0 else q,
                    .const_u64 => values[i] = inst.constVal(),
                    .copy => values[i] = values[inst.lhs],
                    .store64 => std.mem.writeInt(u64, state.bytes[values[inst.lhs] + inst.aux ..][0..8], values[inst.rhs], .little),
                    .store32 => std.mem.writeInt(u32, state.bytes[values[inst.lhs] + inst.aux ..][0..4], @truncate(values[inst.rhs]), .little),
                    .load64 => values[i] = std.mem.readInt(u64, state.bytes[values[inst.lhs] + inst.rhs ..][0..8], .little),
                    .load32 => values[i] = std.mem.readInt(u32, state.bytes[values[inst.lhs] + inst.rhs ..][0..4], .little),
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
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "alias", &.{ .ptr, .ptr }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    const q = try b.param(1);
    const x = try b.constU64(0x12345678_abcdef01);
    const y = try b.constU64(0xdeadbeef_98765432);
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
    var expected: [25]Oracle = undefined;
    for (&expected, 0..) |*out, k| out.* = try Oracle.evaluate(&f, k);
    try std.testing.expect(run(&f, empty));
    for (expected, 0..) |out, k| try std.testing.expectEqualDeep(out, try Oracle.evaluate(&f, k));
}
