//! Block-local dead store elimination. The window contains only writes
//! with no intervening potential observer. Only intact writes forward. Eviction
//! forgets an opportunity, never evidence of an alias.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bits = @import("../../fast/bitset.zig").Bitset;
const Id = ssa.ValueId;
const Function = ssa.Function;

const memory_ssa = @import("memory_ssa.zig");
const Access = memory_ssa.Access;
const Private = memory_ssa.Private;
const assert = std.debug.assert;
const mem = std.mem;
const testing = std.testing;

const Write = struct {
    addr: Access,
    id: Id,
    value: Id,
    overwritten: u8 = 0,
    /// Cleared if an unproven potentially faulting access or observable store ran after this write.
    killable: bool = true,
    /// Cleared on an unproven partial overwrite so partial progress never crosses a block boundary.
    cross_block_ok: bool = true,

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

    fn forwardSubConst(w: Write, f: *Function, load: Id, addr: Access) bool {
        const ty = f.insts.items(.ty)[load];
        const v = f.insts.get(w.value);
        if (v.op != .const_u64 or ty != .u64 or w.addr.width > 8 or addr.width > 8) return false;
        const delta = addr.offsetFrom(w.addr, f) orelse return false;
        if (delta + addr.width > w.addr.width) return false;
        const shift: u6 = @intCast(delta * 8);
        const mask = @as(u64, std.math.maxInt(u64)) >> @as(u6, @intCast(64 - addr.width * 8));
        f.insts.set(load, ssa.Inst.makeConst(ty, (v.constVal() >> shift) & mask));
        return true;
    }
};

fn isPrivateSlot(forwarding_local: Bits, addr: Access) bool {
    return addr.base == .slot and addr.root < forwarding_local.bit_len and forwarding_local.get(addr.root);
}

fn mayAlias(a: Access, b: Access, f: *const Function, private: *const Private) bool {
    if (!Private.sameRoot(f, a.origin.from, b.origin.from) and
        (private.alone(f, a) or private.alone(f, b)))
    {
        return false;
    }
    return a.overlapsExact(b, f);
}

const Window = struct {
    pending: [16]Write = undefined,
    len: usize = 0,
    changed: bool = false,

    fn discard(self: *Window, f: *Function, id: Id) void {
        f.insts.set(id, .{ .op = .nop, .ty = .void });
        self.changed = true;
    }

    /// Keep only unescaped direct stack-slot writes across non-unwinding barriers that cannot observe them.
    fn keepPrivateSlots(self: *Window, forwarding_local: Bits) void {
        var kept: usize = 0;
        for (self.pending[0..self.len]) |w| {
            if (isPrivateSlot(forwarding_local, w.addr)) {
                self.pending[kept] = w;
                kept += 1;
            }
        }
        self.len = kept;
    }

    fn access(
        self: *Window,
        f: *Function,
        id: Id,
        comptime store: bool,
        width: u8,
        private: *const Private,
    ) void {
        const inst = f.insts.get(id);
        const addr = Access.init(f, inst.lhs, if (store) inst.aux else inst.rhs, width);
        var k: usize = 0;
        const access_safe = addr.safe(f);
        while (k < self.len) {
            const old = self.pending[k];
            const private_slot = isPrivateSlot(private.locals, old.addr);
            if (!mayAlias(old.addr, addr, f, private)) {
                if (!private_slot and (!access_safe or (store and !old.addr.safe(f)))) {
                    self.pending[k].killable = false;
                }
                k += 1;
                continue;
            }
            if (store) {
                // A wide fill can die one narrow store at a time. Only a known
                // relative offset proves coverage. Never count a gap twice or
                // forward the original value after any partial overwrite.
                const exact_same = addr.offsetFrom(old.addr, f) == 0 and addr.width == old.addr.width;
                const can_kill = private_slot or (old.killable and (exact_same or access_safe));
                if (addr.offsetFrom(old.addr, f)) |delta| {
                    if (delta == old.overwritten) {
                        const covered = old.overwritten + width;
                        // Same-pointer contiguous split overwrite matches baseline `dse.zig` (required by `codegen/aarch64/tests.zig`),
                        // tightened by `old.killable`, exact end width, and intra-block only.
                        if (covered < old.addr.width) {
                            if (private_slot or (old.killable and (addr.ptr == old.addr.ptr or old.addr.safe(f)))) {
                                self.pending[k].overwritten = covered;
                                if (!private_slot and !old.addr.safe(f)) self.pending[k].cross_block_ok = false;
                                k += 1;
                                continue;
                            }
                        } else if (can_kill or
                            (old.killable and covered == old.addr.width and addr.ptr == old.addr.ptr))
                        {
                            self.discard(f, old.id);
                        }
                    } else if (can_kill and addr.covers(old.addr, f)) self.discard(f, old.id);
                } else if (can_kill and addr.covers(old.addr, f)) self.discard(f, old.id);
            } else if (old.overwritten == 0) {
                const same = addr.offsetFrom(old.addr, f) == 0 and addr.width == old.addr.width;
                if ((same and old.forward(f, id)) or
                    (!same and old.addr.covers(addr, f) and old.forwardSubConst(f, id, addr)))
                {
                    // The forwarded load no longer observes memory.
                    self.changed = true;
                    return;
                }
            }
            self.len -= 1;
            self.pending[k] = self.pending[self.len];
        }
        if (store) {
            if (self.len == self.pending.len) {
                var oldest: usize = 0;
                for (1..self.len) |idx| {
                    if (self.pending[idx].id < self.pending[oldest].id) oldest = idx;
                }
                self.pending[oldest] = .{ .addr = addr, .id = id, .value = inst.rhs };
            } else {
                self.pending[self.len] = .{ .addr = addr, .id = id, .value = inst.rhs };
                self.len += 1;
            }
        }
    }
};

const ScanOutcome = enum { continue_scan, killed, blocked };

/// Classify one successor block for cross-block DSE. For externally observable stores (`!is_slot`), any intervening
/// potentially faulting access must remain ordered before the later overwrite (see `design/effect-order.md`).
fn scanBlock(
    f: *const Function,
    block_id: u32,
    w: Write,
    is_slot: bool,
    private: *const Private,
    facts: []const ssa.Attributes,
    budget: *usize,
) ScanOutcome {
    const blk = f.blocks.items[block_id];
    const ops = f.insts.items(.op);
    assert(blk.inst_end > blk.inst_start);
    var idx = blk.inst_start + 1;
    while (idx < blk.inst_end) : (idx += 1) {
        if (budget.* == 0) return .blocked;
        budget.* -= 1;
        const op = ops[idx];
        if (op.isStore() and op.accessWidth() != 0) {
            const inst = f.insts.get(idx);
            const s_addr = Access.init(f, inst.lhs, inst.aux, op.accessWidth());
            const same_span = s_addr.offsetFrom(w.addr, f) == 0 and s_addr.width == w.addr.width;
            if (s_addr.covers(w.addr, f) and (is_slot or same_span or s_addr.safe(f))) return .killed;
            // Never delay a potentially faulting store `w` past an observable store, nor cross an unproven store.
            if (!is_slot and (!w.addr.safe(f) or (!same_span and !s_addr.safe(f)))) return .blocked;
            continue;
        }
        if (op.isLoad() and op.accessWidth() != 0) {
            const inst = f.insts.get(idx);
            const l_addr = Access.init(f, inst.lhs, inst.rhs, op.accessWidth());
            if (mayAlias(l_addr, w.addr, f, private)) return .blocked;
            if (!is_slot and !l_addr.safe(f)) return .blocked;
            continue;
        }
        switch (op) {
            .ret, .trap => return if (is_slot) .killed else .blocked,
            .jump, .branch => {},
            .call => {
                if (ssa.Attributes.movable(facts, f, idx)) continue;
                if (is_slot and !f.unwinds(idx)) continue;
                return .blocked;
            },
            .call_indirect, .udiv, .sdiv, .urem, .memchr, .peek128 => {
                if (is_slot and !f.unwinds(idx)) continue;
                return .blocked;
            },
            .sfi_load8, .sfi_load64 => return .blocked,
            else => if (op.isSideEffecting()) return .blocked,
        }
    }
    return .continue_scan;
}

const max_dfs_seen = 32;
const max_dfs_depth = 16;

/// Bounded 3-color DFS proving that a surviving store at the end of `start_block` is completely overwritten
/// (or dead at return/trap for a private local stack slot) along every outgoing path before any aliasing read or
/// barrier. Entry-invariant addresses may cross DAG joins; other addresses traverse only single-predecessor trees so
/// loop-carried pointer redefinitions are never conflated.
fn deadAcrossBlocks(
    f: *const Function,
    start_block: u32,
    w: Write,
    private: *const Private,
    facts: []const ssa.Attributes,
    budget: *usize,
) bool {
    const blocks = f.blocks.items;
    if (blocks.len < 2 or budget.* == 0) return false;
    const is_slot = isPrivateSlot(private.locals, w.addr);
    const fn_invariant = blocks[0].preds_len == 0 and
        w.addr.origin.known and
        w.addr.origin.from < blocks[0].inst_end;

    const Color = enum(u2) { visiting, dead };
    const Seen = struct { block: u32, color: Color };
    const Frame = struct { block: u32, next_edge: u2 };
    var seen: [max_dfs_seen]Seen = undefined;
    var seen_len: usize = 1;
    seen[0] = .{ .block = start_block, .color = .visiting };
    var stack: [max_dfs_depth]Frame = undefined;
    var sp: usize = 1;
    stack[0] = .{ .block = start_block, .next_edge = 0 };

    while (sp != 0) {
        assert(sp <= stack.len);
        assert(seen_len <= seen.len);
        const top = &stack[sp - 1];
        const edges = f.terminator(top.block).edges();
        if (top.next_edge >= edges.len) {
            for (seen[0..seen_len]) |*s| {
                if (s.block == top.block) {
                    s.color = .dead;
                    break;
                }
            }
            sp -= 1;
            continue;
        }
        const to = edges[top.next_edge];
        top.next_edge += 1;
        if (to == ssa.NONE) continue;
        if (!fn_invariant and blocks[to].preds_len != 1) return false;

        var existing: ?Color = null;
        for (seen[0..seen_len]) |s| {
            if (s.block == to) {
                existing = s.color;
                break;
            }
        }
        if (existing) |color| {
            if (color == .dead) continue;
            return false;
        }
        if (seen_len == seen.len or sp == stack.len or budget.* == 0) return false;

        switch (scanBlock(f, to, w, is_slot, private, facts, budget)) {
            .blocked => return false,
            .killed => {
                seen[seen_len] = .{ .block = to, .color = .dead };
                seen_len += 1;
            },
            .continue_scan => {
                seen[seen_len] = .{ .block = to, .color = .visiting };
                seen_len += 1;
                stack[sp] = .{ .block = to, .next_edge = 0 };
                sp += 1;
            },
        }
    }
    return true;
}

/// Reuse the pass's EscapeScan proof. Only direct, unescaped slots qualify
/// at return. Only a total, pure call can neither observe the pending
/// store nor prevent the later overwrite from executing.
pub fn run(f: *Function, forwarding_local: Bits, facts: []const ssa.Attributes) bool {
    var window: Window = .{};
    const ops = f.insts.items(.op);
    const private: Private = .{
        .params = Private.unsharedParams(f, facts),
        .locals = forwarding_local,
    };
    var cross_budget: usize = 2048;
    for (f.blocks.items, 0..) |block, b| {
        window.len = 0;
        var i = block.inst_start;
        while (i < block.inst_end) : (i += 1) {
            switch (ops[i]) {
                .store8, .store16, .store32, .store64, .store128 => window.access(
                    f,
                    i,
                    true,
                    ops[i].accessWidth(),
                    &private,
                ),
                .load8, .load16, .load32, .load64, .load128 => window.access(
                    f,
                    i,
                    false,
                    ops[i].accessWidth(),
                    &private,
                ),
                .ret => for (window.pending[0..window.len]) |w| {
                    if (isPrivateSlot(forwarding_local, w.addr)) window.discard(f, w.id);
                },
                .jump, .branch => {
                    if (window.len != 0 and cross_budget != 0) {
                        for (window.pending[0..window.len]) |w| {
                            if (w.killable and
                                w.cross_block_ok and
                                deadAcrossBlocks(f, @intCast(b), w, &private, facts, &cross_budget))
                            {
                                window.discard(f, w.id);
                            }
                        }
                    }
                },
                .memchr, .peek128, .udiv, .sdiv, .urem => window.keepPrivateSlots(forwarding_local),
                .sfi_load8, .sfi_load64 => window.len = 0,
                .call => if (!ssa.Attributes.movable(facts, f, i)) {
                    if (!f.unwinds(i)) window.keepPrivateSlots(forwarding_local) else window.len = 0;
                },
                .call_indirect => {
                    if (!f.unwinds(i)) window.keepPrivateSlots(forwarding_local) else window.len = 0;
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
    for ([_]bool{ true, false }) |safe_borrow| {
        var b = try ssa.SsaBuilder.init(a, "writes", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        if (safe_borrow) {
            b.insts.items(.rhs)[p] = @bitCast(ssa.Borrow{
                .input = 0,
                .exclusive = true,
                .alignment = 8,
                .bytes = 16,
            });
        }
        const x = try b.param(1);
        try b.store64(p, x, 0);
        try b.store32(p, x, 8);
        const v = try b.load64(p, 0);
        try b.store64(p, x, 0);
        try b.store64(p, x, 7);
        try b.ret(v);
        var f = try b.finish();
        defer f.deinit(a);
        if (safe_borrow) f.param_noalias_mask = 1;
        try testing.expect(run(&f, empty, &.{}));
        const ops = f.insts.items(.op);
        try testing.expectEqual(@as(usize, if (safe_borrow) 2 else 0), mem.countScalar(ssa.Op, ops, .nop));
        try testing.expectEqual(1, mem.countScalar(ssa.Op, ops, .copy));
    }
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

test "DSE handles cross-name forwarding, constant sub-fields, private calls, and cross-block overwrites" {
    const a = testing.allocator;
    // 1. Cross-name forwarding (`add(slot, 8)`), constant sub-field extraction (`load32(add(slot, 4), 0)`),
    // private local slot surviving a non-unwinding call, and cross-name store killing on `p`.
    {
        var b = try ssa.SsaBuilder.init(a, "cross_name", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const x = try b.param(1);
        const slot = try b.stackAlloc(16, 8);
        const c = try b.constU64(0x11223344_55667788);
        try b.store64(slot, c, 0);
        _ = try b.call(0, .void, &.{p});
        const hi = try b.load32(try b.add(slot, try b.constU64(4)), 0);
        try b.store64(slot, x, 8);
        const s8 = try b.add(slot, try b.constU64(8));
        const got = try b.load64(s8, 0);
        try b.store64(s8, hi, 0);

        try b.store64(p, x, 8);
        try b.store64(try b.gep(p, try b.constU64(1), 8), hi, 0);
        try b.ret(try b.add(got, hi));
        var f = try b.finish();
        defer f.deinit(a);
        var slots = try Bits.init(a, f.insts.len);
        defer slots.deinit(a);
        slots.set(mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc).?);

        try testing.expect(run(&f, slots, &.{}));
        try ssa.validateFunc(a, &f, null);
        // All slot stores are dead (overwritten or dead at ret), and first p+8 store is dead via cross-name kill.
        try testing.expectEqual(0, mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
        try testing.expectEqual(0, mem.countScalar(ssa.Op, f.insts.items(.op), .load32));
        try testing.expectEqual(1, mem.countScalar(ssa.Op, f.insts.items(.op), .store64));
    }

    // 2. Cross-block DSE: diamond overwrite, post-dominating overwrite, and negative soundness controls
    // (arm read, arm return, arm call, faulting disjoint load/store, loop-carried indexed pointer redefinition).
    const Case = enum {
        diamond_kill,
        postdom_kill,
        arm_reads,
        arm_returns,
        arm_calls,
        faulting_disjoint_load,
        faulting_disjoint_store,
        loop_carried_gep,
    };
    for (std.enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var b = try ssa.SsaBuilder.init(a, "xblock", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const cond = try b.param(1);
        const val = try b.param(2);
        if (case == .postdom_kill) {
            b.insts.items(.rhs)[p] = @bitCast(ssa.Borrow{
                .input = 0,
                .exclusive = true,
                .alignment = 8,
                .bytes = 16,
            });
        }
        const one = try b.constU64(1);
        if (case == .loop_carried_gep) {
            try b.writeVar(0, entry, try b.constU64(0));
            try b.jump(left);
            b.switchToBlock(left);
            const i = try b.readVar(0, left);
            const elem = try b.gep(p, i, 8);
            try b.store64(elem, val, 0);
            try b.branch(try b.cmp(.cmp_ult, i, cond), right, join);
            b.switchToBlock(right);
            // Writes to `elem` of iteration `i`, then loops to `left` where `elem` is recomputed for `i+1`.
            try b.store64(elem, one, 0);
            try b.writeVar(0, right, try b.add(i, one));
            try b.jump(left);
            b.switchToBlock(join);
            try b.ret(one);
            for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        } else {
            try b.store64(p, val, 0);
            try b.branch(cond, left, right);
            b.switchToBlock(left);
            switch (case) {
                .diamond_kill => {
                    try b.store64(p, one, 0);
                    try b.jump(join);
                },
                .postdom_kill, .faulting_disjoint_store => {
                    try b.store64(p, one, 8);
                    try b.jump(join);
                },
                .faulting_disjoint_load => {
                    _ = try b.load64(p, 8);
                    try b.store64(p, one, 0);
                    try b.jump(join);
                },
                .arm_reads => {
                    _ = try b.load64(p, 0);
                    try b.store64(p, one, 0);
                    try b.jump(join);
                },
                .arm_returns => try b.ret(one),
                .arm_calls => {
                    _ = try b.call(0, .void, &.{p});
                    try b.store64(p, one, 0);
                    try b.jump(join);
                },
                .loop_carried_gep => unreachable,
            }
            b.switchToBlock(right);
            if (case == .postdom_kill or case == .faulting_disjoint_store) {
                try b.store64(p, cond, 8);
            } else {
                try b.store64(p, cond, 0);
            }
            try b.jump(join);
            b.switchToBlock(join);
            if (case == .postdom_kill or case == .faulting_disjoint_store) try b.store64(p, cond, 0);
            try b.ret(one);
            for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        }
        var f = try b.finish();
        defer f.deinit(a);
        if (case == .postdom_kill) f.param_noalias_mask = 1;
        var orig = try f.clone(a);
        defer orig.deinit(a);
        const should_kill = case == .diamond_kill or case == .postdom_kill;
        try testing.expectEqual(should_kill, run(&f, empty, &.{}));
        try ssa.validateFunc(a, &f, null);

        // Differential interpreter check on non-call cases.
        if (case != .arm_calls) {
            const m: ssa.Module = .{};
            for ([_]u64{ 0, 1, 3 }) |c_arg| {
                var interp0 = ssa.Interp.init(a, &m, .{});
                var interp1 = ssa.Interp.init(a, &m, .{});
                const buf0 = try interp0.allocate(64, 8);
                const buf1 = try interp1.allocate(64, 8);
                for (0..8) |k| {
                    try interp0.store(.{ .slot = buf0 }, @intCast(k * 8), 8, .{ .word = 0xaa });
                    try interp1.store(.{ .slot = buf1 }, @intCast(k * 8), 8, .{ .word = 0xaa });
                }
                const r0 = try (try interp0.run(
                    &orig,
                    &.{ .{ .slot = buf0 }, .{ .word = c_arg }, .{ .word = 77 } },
                )).bits();
                const r1 = try (try interp1.run(
                    &f,
                    &.{ .{ .slot = buf1 }, .{ .word = c_arg }, .{ .word = 77 } },
                )).bits();
                try testing.expectEqual(r0, r1);
                for (0..8) |k| {
                    try testing.expectEqual(
                        try (try interp0.load(.{ .slot = buf0 }, @intCast(k * 8), 8)).bits(),
                        try (try interp1.load(.{ .slot = buf1 }, @intCast(k * 8), 8)).bits(),
                    );
                }
            }
        }
    }
}

test "DSE rejects narrow non-load forwarding, f32 reinterpretations, and enforces cross-block DFS limits" {
    const a = testing.allocator;
    // 1. Narrow non-constant, non-load values (`lsr`) are not forwarded by DSE (handled by `loads.zig`).
    for ([_]u32{ 1, 2, 4 }) |width| {
        for ([_]u64{ 63, 64, 65, 127, 128 }) |shift| {
            var b = try ssa.SsaBuilder.init(a, "dse_lsr", &.{ .ptr, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const p = try b.param(0);
            const x = try b.param(1);
            const shifted = try b.lsr(x, try b.constU64(shift));
            switch (width) {
                1 => {
                    try b.store8(p, shifted, 0);
                    try b.ret(try b.load8(p, 0));
                },
                2 => {
                    try b.store16(p, shifted, 0);
                    try b.ret(try b.load16(p, 0));
                },
                else => {
                    try b.store32(p, shifted, 0);
                    try b.ret(try b.load32(p, 0));
                },
            }
            var f = try b.finish();
            defer f.deinit(a);
            try testing.expect(!run(&f, empty, &.{}));
            try ssa.validateFunc(a, &f, null);
        }
    }

    // 2. Reinterpreting through f32 must NOT allow store killing or forwarding.
    {
        var b = try ssa.SsaBuilder.init(a, "dse_f32", &.{.ptr}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const q = try b.reinterpret(try b.reinterpret(p, .f32), .u64);
        try b.store64(p, try b.constU64(11), 0);
        try b.store64(q, try b.constU64(22), 0);
        try b.ret(try b.constU64(0));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!run(&f, empty, &.{}));
        try ssa.validateFunc(a, &f, null);
    }

    // 3. Cross-block DFS depth exhaustion (chain longer than max_dfs_depth refuses cleanly).
    {
        var b = try ssa.SsaBuilder.init(a, "dfs_depth", &.{.ptr}, .u64);
        defer b.deinit();
        var blks: [max_dfs_depth + 2]ssa.BlockId = undefined;
        for (&blks) |*id| id.* = try b.createBlock();
        b.switchToBlock(blks[0]);
        const p = try b.param(0);
        try b.store64(p, try b.constU64(1), 0);
        try b.jump(blks[1]);
        for (1..blks.len - 1) |k| {
            b.switchToBlock(blks[k]);
            try b.jump(blks[k + 1]);
        }
        b.switchToBlock(blks[blks.len - 1]);
        try b.store64(p, try b.constU64(2), 0);
        try b.ret(try b.constU64(0));
        for (0..blks.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!run(&f, empty, &.{}));
        try ssa.validateFunc(a, &f, null);
    }

    // 4. Cross-block DFS seen-node exhaustion (wide binary tree > max_dfs_seen refuses cleanly).
    {
        var b = try ssa.SsaBuilder.init(a, "dfs_seen", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const total_nodes = max_dfs_seen + 3;
        var blks: [total_nodes]ssa.BlockId = undefined;
        for (&blks) |*id| id.* = try b.createBlock();
        b.switchToBlock(blks[0]);
        const p = try b.param(0);
        const cond = try b.param(1);
        const one = try b.constU64(1);
        try b.store64(p, one, 0);
        try b.branch(cond, blks[1], blks[2]);
        for (1..total_nodes) |k| {
            b.switchToBlock(blks[k]);
            const left_child = 2 * k + 1;
            const right_child = 2 * k + 2;
            if (right_child < total_nodes) {
                try b.branch(cond, blks[left_child], blks[right_child]);
            } else {
                try b.store64(p, cond, 0);
                try b.ret(one);
            }
        }
        for (0..total_nodes) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(!run(&f, empty, &.{}));
        try ssa.validateFunc(a, &f, null);
    }

    // 5. Fault ordering: originating-block faulting load, originating-block observable store, partial overwrite
    // before jump, same-block cross-name kill across observable store, mixed-name partial overwrite across observable
    // store, successor SFI load, and successor store.
    for ([_]enum {
        origin_fault_load,
        origin_store_before_jump,
        partial_before_jump,
        same_block_cross_name_fault,
        mixed_name_partial_fault,
        newly_disjoint_select_fault,
        sub_ptr_fault,
        succ_sfi_load,
        delay_fault_past_store,
    }{
        .origin_fault_load,
        .origin_store_before_jump,
        .partial_before_jump,
        .same_block_cross_name_fault,
        .mixed_name_partial_fault,
        .newly_disjoint_select_fault,
        .sub_ptr_fault,
        .succ_sfi_load,
        .delay_fault_past_store,
    }) |case| {
        var b = try ssa.SsaBuilder.init(a, "fault_guard", &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const next = try b.createBlock();
        b.switchToBlock(entry);
        const p_in = try b.param(0);
        const q = try b.param(1);
        const idx = try b.param(2);
        const p = switch (case) {
            .newly_disjoint_select_fault => try b.select(.ptr, try b.cmp(.cmp_ne, idx, try b.constU64(0)), p_in, p_in),
            .sub_ptr_fault => try b.sub(p_in, try b.constU64(8)),
            else => p_in,
        };
        const q_safe = case == .delay_fault_past_store or
            case == .origin_store_before_jump or
            case == .same_block_cross_name_fault or
            case == .mixed_name_partial_fault or
            case == .newly_disjoint_select_fault or
            case == .sub_ptr_fault;
        if (q_safe) {
            b.insts.items(.rhs)[q] = @bitCast(ssa.Borrow{
                .input = 1,
                .exclusive = true,
                .alignment = 8,
                .bytes = 8,
            });
        }
        try b.store64(p, try b.constU64(11), 0);
        if (case == .origin_store_before_jump or
            case == .same_block_cross_name_fault or
            case == .mixed_name_partial_fault or
            case == .newly_disjoint_select_fault or
            case == .sub_ptr_fault)
        {
            try b.store64(q, try b.constU64(33), 0);
        }
        if (case == .partial_before_jump) try b.store8(p, try b.constU64(7), 0);
        if (case == .same_block_cross_name_fault) try b.store64(try b.add(p, try b.constU64(0)), try b.constU64(22), 0);
        if (case == .newly_disjoint_select_fault or case == .sub_ptr_fault) try b.store64(p, try b.constU64(22), 0);
        if (case == .mixed_name_partial_fault) {
            try b.store32(try b.add(p, try b.constU64(0)), try b.constU64(22), 0);
            try b.store32(p, try b.constU64(44), 4);
        }
        const before_val = if (case == .origin_fault_load) try b.load64(p, 8) else idx;
        try b.jump(next);
        b.switchToBlock(next);
        const res = if (case == .succ_sfi_load) try b.sfiLoad64(idx) else before_val;
        if (case == .delay_fault_past_store) try b.store64(q, try b.constU64(33), 0);
        if (case != .same_block_cross_name_fault and
            case != .mixed_name_partial_fault and
            case != .newly_disjoint_select_fault and
            case != .sub_ptr_fault)
        {
            try b.store64(p, try b.constU64(22), 0);
        }
        try b.ret(res);
        try b.sealBlock(entry);
        try b.sealBlock(next);
        var f = try b.finish();
        defer f.deinit(a);
        if (q_safe) f.param_noalias_mask = 2;
        try testing.expect(!run(&f, empty, &.{}));
        try ssa.validateFunc(a, &f, null);
    }

    // 6. Repeated DSE passes and full release optimization must preserve fault ordering on unproven pointers:
    // forwarding narrow bit_and, sub-constant, cross-name, or fresh-heap loads must never delete an earlier
    // store to `p` across a potentially faulting `load64(p, 4096)`.
    for ([_]enum { narrow_and, sub_const, cross_name, heap_plus_param }{
        .narrow_and,
        .sub_const,
        .cross_name,
        .heap_plus_param,
    }) |case| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const malloc_sym = try m.internExternSym(a, "malloc");
        var b = try ssa.SsaBuilder.init(a, "two_pass_fault", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const x = try b.param(1);
        const v = switch (case) {
            .narrow_and => blk: {
                try b.store8(p, try b.bitAnd(x, try b.constU64(255)), 0);
                break :blk try b.load8(p, 0);
            },
            .sub_const => blk: {
                try b.store64(p, try b.constU64(0x11223344_55667788), 0);
                break :blk try b.load8(p, 0);
            },
            .cross_name => blk: {
                try b.store64(p, x, 0);
                break :blk try b.load64(try b.add(p, try b.constU64(0)), 0);
            },
            .heap_plus_param => blk: {
                const alloc = try b.externAddr(malloc_sym);
                b.insts.items(.rhs)[alloc] = @backingInt(ssa.SystemHeap.allocate);
                const h = try b.callIndirect(alloc, .ptr, &.{try b.constU64(16)});
                try b.store64(h, x, 0);
                try b.store64(p, x, 0);
                break :blk try b.load64(h, 0);
            },
        };
        const y = try b.load64(p, 4096);
        if (case == .narrow_and) {
            try b.store8(p, try b.constU64(0), 0);
        } else {
            try b.store64(p, try b.constU64(0), 0);
        }
        try b.ret(try b.add(v, y));
        var f = try b.finish();
        defer f.deinit(a);
        var f_pipe = try f.clone(a);
        defer f_pipe.deinit(a);

        // Two direct DSE passes preserve all stores across the potentially faulting `load64(p, 4096)`.
        _ = run(&f, empty, &.{});
        _ = run(&f, empty, &.{});
        try ssa.validateFunc(a, &f, null);
        // Full release pipeline (including `loads.zig` + repeated `dse.zig`) also preserves all stores to `p`.
        _ = try @import("pipeline.zig").optimizeFunc(a, &f_pipe);
        try ssa.validateFunc(a, &f_pipe, null);
        if (case == .narrow_and) {
            try testing.expectEqual(2, mem.countScalar(ssa.Op, f.insts.items(.op), .store8));
            try testing.expectEqual(2, mem.countScalar(ssa.Op, f_pipe.insts.items(.op), .store8));
        } else {
            const want: usize = if (case == .heap_plus_param) 3 else 2;
            if (case == .heap_plus_param) {
                // Fresh-heap `load64(h, 0)` forwarded across `store64(p, x, 0)`, leaving only `load64(p, 4096)`.
                try testing.expectEqual(1, mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
                try testing.expectEqual(1, mem.countScalar(ssa.Op, f_pipe.insts.items(.op), .load64));
            }
            try testing.expectEqual(want, mem.countScalar(ssa.Op, f.insts.items(.op), .store64));
            try testing.expectEqual(want, mem.countScalar(ssa.Op, f_pipe.insts.items(.op), .store64));
        }
    }
}

test "DSE 16-entry window retains recent stores and evicts only the oldest entry" {
    const a = testing.allocator;
    // 9 and 16 disjoint stores fit in the window (first store killed on overwrite); 17 evicts the oldest.
    for ([_]usize{ 9, 16, 17 }) |count| {
        var b = try ssa.SsaBuilder.init(a, "dse_window", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const slot = try b.stackAlloc(@intCast(count * 8), 8);
        for (0..count) |k| {
            try b.store64(slot, try b.add(x, try b.constU64(k)), @intCast(k * 8));
        }
        // Overwrite slot[1] (second-oldest) before slot[0] (oldest) so a miss on an evicted slot[0]
        // does not itself evict slot[1].
        try b.store64(slot, x, 8);
        try b.store64(slot, x, 0);
        try b.ret(try b.load64(slot, 0));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(run(&f, empty, &.{}));
        try ssa.validateFunc(a, &f, null);
        const killed = mem.countScalar(ssa.Op, f.insts.items(.op), .nop);
        // For count <= 16, both slot[0] and slot[1] are killed; for 17, slot[0] was evicted so only slot[1] dies.
        try testing.expectEqual(@as(usize, if (count <= 16) 2 else 1), killed);
    }

    // Swap-removal after a partial overlap followed by overflow still evicts the true oldest entry.
    {
        var b = try ssa.SsaBuilder.init(a, "dse_evict_after_swap", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const slot = try b.stackAlloc(18 * 8, 8);
        try b.store64(slot, x, 0); // oldest (slot[0])
        try b.store64(slot, x, 8); // slot[1]
        for (2..16) |k| try b.store64(slot, x, @intCast(k * 8));
        // Partial overlap on slot[1] removes slot[1] via swap-remove, leaving 15 entries + partial = 16.
        try b.store8(slot, x, 9);
        // 17th live entry evicts slot[0] (true oldest), keeping slot[2].
        try b.store64(slot, x, 16 * 8);
        try b.store64(slot, x, 2 * 8);
        try b.store64(slot, x, 0);
        try b.ret(try b.load64(slot, 16));
        var f = try b.finish();
        defer f.deinit(a);
        try testing.expect(run(&f, empty, &.{}));
        try ssa.validateFunc(a, &f, null);
        // slot[0] was evicted, slot[2] stayed in the window and was killed by its overwrite.
        try testing.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, f.insts.items(.op), .nop));
    }
}
