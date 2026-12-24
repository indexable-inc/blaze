//! A fresh copy that only lends out its bytes until it is freed can lend the original bytes instead.
//! Both heap operations must come from the default allocator. Take no extra stack space, change no
//! cleanup order and never pass the old address to a call. A recoverable allocation failure stays.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const F = ssa.Function;
const Id = ssa.ValueId;

fn heap(f: *const F, i: Id, role: ssa.SystemHeap) bool {
    const x = f.insts.get(i);
    if (x.op != .call_indirect or x.rhs != 1 or x.aux >= f.insts.len) return false;
    const to = f.insts.get(x.aux);
    return to.op == .extern_addr and to.rhs == @backingInt(role);
}

/// A read consumes one use of p, directly or through an address used only by that read.
/// An address used twice, stored, compared, returned, or carried around a loop fails the count.
fn reads(f: *const F, uses: []const u32, p: Id, first: Id, end: Id) ?Id {
    var accounted: u32 = 3; // null test, copy destination, release
    for (first..end) |i| {
        const x = f.insts.get(i);
        if (x.op == .call_indirect) {
            if (!heap(f, @intCast(i), .release) or f.callArgsOf(i)[0] != p) return null;
            if (uses[i] != 0 or f.unwinds(i) or f.tailCall(i)) return null;
            return if (accounted > 3 and accounted == uses[p]) @intCast(i) else null;
        }
        if (x.op.isLoad()) {
            if (x.lhs == p) {
                accounted += 1;
            } else if (x.lhs >= first and x.lhs < i and uses[x.lhs] == 1) {
                const addr = f.insts.get(x.lhs);
                if (addr.op == .add and (addr.lhs == p or addr.rhs == p)) accounted += 1;
            }
        } else if (!x.op.isPureValue()) return null;
    }
    return null;
}

fn local(f: *const F, v: Id) bool {
    const x = f.insts.get(v);
    return x.op == .stack_alloc or (x.op == .reinterpret and x.ty == .u64 and f.insts.items(.op)[x.lhs] == .stack_alloc);
}

/// A nonreturning failure handler can have a cleanup pad when the caller owns other data.
/// Its ordinary continuation must still end immediately, and a catch is observable.
fn fatal(f: *const F, block: ssa.BlockInfo) bool {
    const term = f.insts.get(block.inst_end - 1);
    if (term.op == .trap) return true;
    if (term.op != .unwind) return false;
    const normal = f.blocks.items[term.aux];
    if (normal.inst_end != normal.inst_start + 2 or f.insts.items(.op)[normal.inst_start + 1] != .trap) return false;
    const pad = f.insts.get(f.blocks.items[term.rhs].inst_start + 1);
    return pad.op == .caught and pad.aux == @backingInt(ssa.Op.Landing.cleanup);
}

fn borrow(m: *const ssa.Module, f: *F, uses: []const u32, p: Id, branch: ssa.Inst) bool {
    if (branch.op != .branch or branch.lhs != p + 1 or uses[p + 1] != 1) return false;
    const cmp = f.insts.get(p + 1);
    if (cmp.op != .cmp_ne and cmp.op != .cmp_eq) return false;
    const zero = f.insts.get(if (cmp.lhs == p) cmp.rhs else if (cmp.rhs == p) cmp.lhs else return false);
    if (zero.op != .const_u64 or zero.constVal() != 0) return false;
    const ok = f.blocks.items[if (cmp.op == .cmp_ne) branch.rhs else branch.aux];
    const failure = f.blocks.items[if (cmp.op == .cmp_ne) branch.aux else branch.rhs];
    if (ok.preds_len != 1 or ok.inst_start == 0 or !fatal(f, failure)) return false;
    var copy = ok.inst_start + 1;
    while (f.insts.items(.op)[copy] == .extern_addr) copy += 1;
    if (uses[copy] != 0 or @import("derived.zig").library(m, f, copy) != .memcpy) return false;
    const args = f.callArgsOf(copy);
    if (args.len != 3 or args[0] != p or args[2] != f.callArgsOf(p)[0]) return false;
    // The original must remain available as an ordinary local for every read.
    const source = f.insts.get(args[1]);
    if (!local(f, args[1]) and !(source.op == .add and (local(f, source.lhs) or local(f, source.rhs)))) return false;
    const release = reads(f, uses, p, copy + 1, ok.inst_end - 1) orelse return false;
    std.debug.assert(uses[p] >= 4);
    f.insts.set(p, .{ .op = .copy, .ty = f.insts.items(.ty)[p], .lhs = args[1] });
    f.insts.set(p + 1, ssa.Inst.makeConst(.i1, @intFromBool(cmp.op == .cmp_ne)));
    for ([_]Id{ copy, release }) |dead| f.insts.set(dead, .{ .op = .nop, .ty = .void });
    return true;
}

pub fn run(a: std.mem.Allocator, m: *const ssa.Module, f: *F) !bool {
    var changed = false;
    var uses: ?[]u32 = null;
    for (f.blocks.items) |block| {
        if (block.inst_end - block.inst_start < 4) continue;
        const p = block.inst_end - 3;
        if (!heap(f, p, .allocate)) continue;
        if (uses == null) {
            const counts = try a.alloc(u32, f.insts.len);
            @memset(counts, 0);
            for (0..f.insts.len) |user| {
                var inputs = f.operands(user);
                while (inputs.next()) |input| counts[input.value] +|= 1;
            }
            uses = counts;
        }
        if (borrow(m, f, uses.?, p, f.insts.get(p + 2))) changed = true;
    }
    return changed;
}

test "ir.opt.borrow a read-only temporary from its source without escaping" {
    const Case = enum { plain, reverse, cleanup, caught, custom, other_free, changed, size, identity, outlive, used_copy, modified, address, swapped, recover, tail };
    for (std.enums.values(Case)) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        var b = try ssa.SsaBuilder.init(a, "read", &.{ .u64, .u64 }, if (case == .tail) .void else .u64);
        const entry = try b.createBlock();
        const ok = try b.createBlock();
        const bad = try b.createBlock();
        b.switchToBlock(entry);
        const n = try b.param(0);
        const index = try b.param(1);
        const zero = try b.constU64(0);
        const buffer = try b.stackAlloc(64, 1);
        try b.store8(buffer, try b.constU64(17), 3);
        try b.store8(buffer, try b.constU64(25), 6);
        const source = try b.add(if (case == .plain) try b.reinterpret(buffer, .u64) else buffer, index);
        const get = try b.externAddr(try m.internExternSym(a, "malloc"));
        const drop = try b.externAddr(try m.internExternSym(a, "free"));
        const copy = try b.externAddr(try m.internExternSym(a, "memcpy"));
        const p = try b.callIndirect(get, .u64, &.{n});
        if (case == .reverse) {
            try b.branch(try b.cmp(.cmp_eq, zero, p), bad, ok);
        } else {
            try b.branch(try b.cmp(.cmp_ne, p, zero), ok, bad);
        }
        b.switchToBlock(bad);
        const unwinds = case == .cleanup or case == .caught;
        if (unwinds) {
            const normal = try b.createBlock();
            const pad = try b.createBlock();
            _ = try b.callIndirect(try b.externAddr(try m.internExternSym(a, "fail")), .void, &.{});
            try b.unwind(normal, pad);
            b.switchToBlock(pad);
            _ = try b.caught(if (case == .cleanup) .cleanup else .catch_all);
            try b.trap();
            b.switchToBlock(normal);
        }
        if (case == .recover) try b.ret(zero) else try b.trap();
        b.switchToBlock(ok);
        const result = try b.callIndirect(copy, .u64, &.{ p, source, if (case == .size) index else n });
        if (case == .changed) try b.store8(source, n, 0);
        if (case == .modified) try b.store8(p, n, 0);
        const address = try b.add(p, index);
        const first = try b.load8(p, 0);
        const last = try b.load8(address, 0);
        _ = try b.callIndirect(drop, .void, &.{if (case == .swapped) source else p});
        if (case == .tail) try b.tailRet(null) else try b.ret(switch (case) {
            .identity => p,
            .outlive => try b.load8(p, 0),
            .used_copy => result,
            .address => address,
            else => try b.add(first, last),
        });
        var f = try b.finish();
        for (0..f.insts.len) |i| {
            var x = f.insts.get(i);
            if (case != .custom) @import("cfg.zig").heapOrigin(&m, .allocate, (&x)[0..1]);
            if (case != .other_free) @import("cfg.zig").heapOrigin(&m, .release, (&x)[0..1]);
            f.insts.set(i, x);
        }
        const should = case == .plain or case == .reverse or case == .cleanup;
        const before = @import("honest.zig").Before.of(&f);
        const changed = try run(a, &m, &f);
        try before.check(&f, "temporary", changed);
        try std.testing.expectEqual(should, changed);
        if (should) {
            var interp = ssa.Interp.init(a, &m, .{});
            const value = try interp.run(&f, &.{ .{ .word = 4 }, .{ .word = 3 } });
            try std.testing.expectEqual(42, try value.bits());
        }
        const live: usize = if (should) 0 else 3;
        try std.testing.expectEqual(live + @intFromBool(unwinds), std.mem.countScalar(ssa.Op, f.insts.items(.op), .call_indirect));
    }
}
