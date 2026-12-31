//! A copy whose length only the running program knows, to where 32 bytes have room, is two vectors: the bytes that it
//! was asked for and zeros behind them. Most texts that a program puts together are short, and the call of the C
//! library costs more than their bytes: it finds out how long they are, and its caller gives up what it has in
//! registers.
//!
//! The front end says how much room there is, as a fourth argument of `memcpy` that the library does not look at
//! (`rust/code/transfer.zig`). Only an append knows it, and what lies in the room behind the copied bytes has no value
//! afterwards. The program checks each of the three things that this needs, and calls the library where one is missing:
//! - There are at most 32 bytes. With none, the address of the source may be that of nothing, and the copy reads the
//!   masks in its place. No branch asks for that: whether a text is empty is hard to guess.
//! - There is room for 32.
//! - The 32 bytes from the source on lie in the page of the first, so the hardware has them, see `peek128`.
//! What lies behind the source is masked off before it goes anywhere. So the bytes that this writes are those of the
//! source and zeros, whatever else is in memory, and no byte beside a text ends up in the copy of it.
//!
//! A fresh local that starts with eight zeros has room for one word. For a short copy into it, pack exactly
//! the requested bytes into a zero-extended word. Every byte behind them keeps its value.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const inliner = @import("inliner.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const heap = std.heap;

const memcpy = "memcpy";
const Copies = @This();

/// Where the masks are in the read-only data, once a function needs them.
masks: ?u32 = null,

/// The bytes that such a copy writes.
const wide = 32;

/// 32 bytes from `wide - n` on are n times 0xff and then zeros.
pub const ones_and_zeros: [2 * wide]u8 = @as([wide]u8, @splat(0xff)) ++ @as([wide]u8, @splat(0));

/// Only an uninterrupted initialization of this very local. No call, escape or other path can change its bytes.
fn zeroPrefix(f: *const F, dest: ssa.ValueId, i: usize) bool {
    const p = @import("address.zig").known(f, dest);
    if (p.at != 0 or p.from >= i or i - p.from > 32) return false;
    const slot = f.insts.get(p.from);
    if (slot.op != .stack_alloc or slot.aux != ssa.NONE or slot.lhs < 8) return false;
    var zeros: u32 = 0;
    for (p.from + 1..i) |j| {
        const x = f.insts.get(j);
        switch (x.op) {
            .nop, .const_u64, .copy, .reinterpret, .extern_addr => continue,
            else => if (!x.op.isStore() or x.lhs != p.from) return false,
        }
        if (x.aux >= 8) continue;
        if (x.aux != zeros or f.insts.items(.op)[x.rhs] != .const_u64 or f.constValueAt(x.rhs) != 0) return false;
        zeros += x.op.accessWidth();
    }
    return zeros >= 8;
}

/// Read-only check for whether `run` has any matching `memcpy` site in function `id`.
pub fn hasCandidate(m: *const ssa.Module, id: usize) bool {
    const f = &m.functions.items[id];
    if (f.insts.len > std.math.maxInt(u16)) return false;
    for (f.insts.items(.op), 0..) |op, i| {
        if (op != .call_indirect or f.unwinds(i) or f.tailCall(i)) continue;
        const args = f.callArgsOf(i);
        const append_ok = args.len == 4 and
            !(f.insts.items(.op)[args[3]] == .const_u64 and f.constValueAt(args[3]) < wide);
        const packed_ok = args.len == 3 and
            f.insts.items(.op)[args[2]] != .const_u64 and zeroPrefix(f, args[0], i);
        if ((append_ok or packed_ok) and @import("derived.zig").library(m, f, i) == .memcpy) return true;
    }
    return false;
}

/// Whether a copy in function `id` became loads and stores.
pub fn run(c: *Copies, a: A, m: *ssa.Module, id: usize, scratch: A) !bool {
    const f = &m.functions.items[id];
    var sites: std.ArrayList(u16) = .empty;
    var changed = false;
    // Splicing renumbers the remaining calls. Each shape needs its own list of current sites.
    inline for (.{ false, true }) |append_call| {
        if (f.insts.len > std.math.maxInt(u16)) return changed;
        sites.clearRetainingCapacity();
        for (f.insts.items(.op), 0..) |op, i| {
            if (op != .call_indirect or f.unwinds(i) or f.tailCall(i)) continue;
            const args = f.callArgsOf(i);
            if (append_call) {
                if (args.len != 4) continue;
                if (f.insts.items(.op)[args[3]] == .const_u64 and f.constValueAt(args[3]) < wide) continue;
            } else if (args.len != 3 or f.insts.items(.op)[args[2]] == .const_u64 or !zeroPrefix(f, args[0], i)) {
                continue;
            }

            if (@import("derived.zig").library(m, f, i) == .memcpy) try sites.append(scratch, @intCast(i));
        }
        if (sites.items.len != 0) {
            const body = if (append_call) blk: {
                const at = c.masks orelse try m.addAlignedRodata(a, &ones_and_zeros, 16);
                c.masks = at;
                break :blk try copy(scratch, m, at);
            } else try packedCopy(scratch, m);
            try inliner.splice(a, scratch, f, body, sites.items);
            changed = true;
        }
    }
    return changed;
}

/// Two in-bounds words cover the whole source. Their shared bytes agree, so OR joins them.
/// Make one store where the following load would otherwise have to merge partial stores.
fn packedCopy(a: A, m: *ssa.Module) !F {
    const B = ssa.SsaBuilder;
    var b = try B.init(a, "packed_copy", &.{ .u64, .u64, .u64 }, .u64);
    b.switchToBlock(try b.createBlock());
    const dest = try b.param(0);
    const source = try b.param(1);
    const n = try b.param(2);
    const small = try b.createBlock();
    const far = try b.createBlock();
    const end = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ule, n, try b.constU64(8)), small, far);
    b.switchToBlock(far);
    _ = try b.callIndirect(try b.externAddr(try m.internExternSym(a, memcpy)), .u64, &.{ dest, source, n });
    try b.jump(end);
    b.switchToBlock(small);
    inline for (.{ 4, 2, 1 }, .{ B.load32, B.load16, B.load8 }) |width, load| {
        const fits = try b.createBlock();
        const less = try b.createBlock();
        const w = try b.constU64(width);
        try b.branch(try b.cmp(.cmp_ule, w, n), fits, less);
        b.switchToBlock(fits);
        const first = try load(&b, source, 0);
        if (width == 1) {
            try b.store64(dest, first, 0);
        } else {
            const last = try b.sub(n, w);
            const final = try load(&b, try b.add(source, last), 0);
            const shift = try b.mul(last, try b.constU64(8));
            try b.store64(dest, try b.bitOr(first, try b.shl(final, shift)), 0);
        }
        try b.jump(end);
        b.switchToBlock(less);
    }
    try b.jump(end);
    b.switchToBlock(end);
    try b.ret(dest);
    return b.finish();
}

fn copy(a: A, m: *ssa.Module, at: u32) !F {
    var b = try ssa.SsaBuilder.init(a, "copy", &.{ .u64, .u64, .u64, .u64 }, .u64);
    const start = try b.createBlock();
    const few = try b.createBlock();
    const fits = try b.createBlock();
    const near = try b.createBlock();
    const far = try b.createBlock();
    const some = try b.createBlock();
    const end = try b.createBlock();
    b.switchToBlock(start);
    const dest = try b.param(0);
    const source = try b.param(1);
    const n = try b.param(2);
    const room = try b.param(3);
    try b.branch(try b.cmp(.cmp_ule, n, try b.constU64(wide)), few, far);
    b.switchToBlock(few);
    // A second question of one branch has five bits for its number.
    try b.branch(try b.cmp(.cmp_ult, try b.constU64(wide - 1), room), fits, far);
    b.switchToBlock(fits);
    const low = try b.bitAnd(source, try b.constU64(ssa.smallest_page - 1));
    try b.branch(try b.cmp(.cmp_ule, low, try b.constU64(ssa.smallest_page - wide)), near, far);
    b.switchToBlock(near);
    const none = try b.constU64(0);
    const mask = try b.add(try b.strPtr(at + wide, 0), try b.sub(none, n));
    const from = try b.select(.u64, try b.cmp(.cmp_eq, n, none), mask, source);
    var parts: [2]ssa.ValueId = undefined;
    for (&parts, 0..) |*part, i| {
        const offset: u32 = @intCast(16 * i);
        part.* = try b.v128(.vand128, try b.peek128(from, offset), try b.load128(.u8x16, mask, offset));
    }
    for (parts, 0..) |part, i| try b.store128(dest, part, @intCast(16 * i));
    try b.jump(end);
    b.switchToBlock(far);
    try b.branch(try b.cmp(.cmp_eq, n, try b.constU64(0)), end, some);
    b.switchToBlock(some);
    _ = try b.callIndirect(try b.externAddr(try m.internExternSym(a, memcpy)), .u64, &.{ dest, source, n });
    try b.jump(end);
    b.switchToBlock(end);
    try b.ret(dest);
    return b.finish();
}

const t = std.testing;

fn localCopy(a: A, m: *ssa.Module, filled: u64) !ssa.FnId {
    var b = try ssa.SsaBuilder.init(a, "local", &.{ .ptr, .u64, .u64 }, .u64);
    b.switchToBlock(try b.createBlock());
    const source = try b.param(0);
    const n = try b.param(1);
    const k = try b.param(2);
    const dest = try b.stackAlloc(24, 8);
    try b.store64(dest, try b.constU64(filled), 0);
    try b.store64(dest, try b.constU64(0xcccc_cccc_cccc_cccc), 8);
    try b.store64(dest, try b.constU64(0xcccc_cccc_cccc_cccc), 16);
    const copy_to = try b.externAddr(try m.internExternSym(a, memcpy));
    const address = try b.reinterpret(dest, .u64);
    const result = try b.callIndirect(copy_to, .u64, &.{ address, source, n });
    try b.ret(try b.load8(try b.add(result, k), 0));
    return m.addFunction(a, try b.finish());
}

test "a variable copy can use the zeroed prefix of a fresh local" {
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    const id = try localCopy(a, &m, 0);
    const partial = try localCopy(a, &m, 1);
    var copies: Copies = .{};
    try t.expect(!try copies.run(a, &m, partial, a));
    try t.expect(try copies.run(a, &m, id, a));
    try ssa.validateModule(a, &m);
    for (0..10) |n| {
        for (0..24) |k| {
            var call = heap.ArenaAllocator.init(t.allocator);
            defer call.deinit();
            var i = ssa.Interp.init(call.allocator(), &m, .{});
            i.place = 0;
            const src: ssa.Interp.Value = if (n == 0) .{ .word = 0 } else .{ .slot = try i.allocate(@intCast(n), 1) };
            for (0..n) |j| try i.store(src, @intCast(j), 1, .{ .word = 0x80 + j });
            const got = i.call(id, &.{ src, .{ .word = n }, .{ .word = k } });
            if (n > 8) {
                try t.expectError(error.Unknown, got);
                continue;
            }
            const expected: u64 = if (k < n) 0x80 + k else if (k < 8) 0 else 0xcc;
            try t.expectEqual(expected, try (try got).bits());
        }
    }
}

/// `fn(dest, source, n, room)`, or without what is given here.
fn append(m: *ssa.Module, given: struct { n: ?u64 = null, room: ?u64 = null }) !ssa.FnId {
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "append", &.{ .ptr, .ptr, .u64, .u64 }, .void);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const n = if (given.n) |x| try b.constU64(x) else try b.param(2);
    const room = if (given.room) |x| try b.constU64(x) else try b.param(3);
    _ = try b.callIndirect(
        try b.externAddr(try m.internExternSym(a, memcpy)),
        .void,
        &.{ try b.param(0), try b.param(1), n, room },
    );
    try b.ret(ssa.NONE);
    return m.addFunction(a, try b.finish());
}

test "a short copy to where there is room depends on nothing but its bytes, wherever they lie in a page" {
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const id = try append(&m, .{});
    _ = try @import("../opt.zig").optimizeModule(a, &m);
    try ssa.validateModule(a, &m);
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    for (0..33) |n| {
        for (0..64) |place| {
            var i = ssa.Interp.init(arena.allocator(), &m, .{});
            i.place = 64 * place;
            const dest = try i.allocate(40, 8);
            const source = try i.allocate(@intCast(@max(1, n)), 1);
            for (0..5) |w| try i.store(.{ .slot = dest }, @intCast(8 * w), 8, .{ .word = 0xcccc_cccc_cccc_cccc });
            for (0..n) |k| try i.store(.{ .slot = source }, @intCast(k), 1, .{ .word = 0x80 + k });
            const args = [_]ssa.Interp.Value{ .{ .slot = dest }, .{ .slot = source }, .{ .word = n }, .{ .word = 32 } };
            const low = (64 * place + source.base) % ssa.smallest_page;
            const near = low + wide <= ssa.smallest_page;
            if (!near and n != 0) {
                // The call of the library, which only a machine has.
                try t.expectError(error.Unknown, i.call(id, &args));
                continue;
            }
            _ = try i.call(id, &args);
            for (0..40) |k| {
                const byte: u64 = if (k < n) 0x80 + k else if (near and k < wide) 0 else 0xcc;
                try t.expectEqual(byte, try (try i.load(.{ .slot = dest }, @intCast(k), 1)).bits());
            }
        }
    }
}

test "a copy that has less room than it says is refused, and one that says so stays a call" {
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const any = try append(&m, .{});
    const small = try append(&m, .{ .room = 31 });
    const known = try append(&m, .{ .n = 5 });
    _ = try @import("../opt.zig").optimizeModule(a, &m);
    try ssa.validateModule(a, &m);
    for ([_]struct { ssa.FnId, usize, bool }{ .{ any, 2, true }, .{ small, 0, true }, .{ known, 0, false } }) |want| {
        const ops = m.functions.items[want[0]].insts.items(.op);
        try t.expectEqual(want[1], std.mem.countScalar(ssa.Op, ops, .store128));
        try t.expectEqual(want[1], std.mem.countScalar(ssa.Op, ops, .peek128));
        try t.expectEqual(want[2], std.mem.findScalar(ssa.Op, ops, .call_indirect) != null);
    }
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    for ([_]u32{ 8, 31, 32 }) |has| {
        var i = ssa.Interp.init(arena.allocator(), &m, .{});
        i.place = 0;
        const dest = try i.allocate(has, 8);
        const source = try i.allocate(8, 8);
        try i.store(.{ .slot = source }, 0, 8, .{ .word = 7 });
        const got = i.call(any, &.{ .{ .slot = dest }, .{ .slot = source }, .{ .word = 8 }, .{ .word = 32 } });
        if (has < wide) try t.expect(std.meta.isError(got)) else _ = try got;
    }
}
