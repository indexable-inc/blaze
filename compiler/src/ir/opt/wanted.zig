//! Which bits of a value anyone reads. Each input is then taken from further back if that has the same bits where its
//! user reads: past an arm of an `or`, a mask, a pair of shifts, the payload that comes with a tag.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const bit_count = @import("bit_count.zig");
const facts = @import("facts.zig");
const Plan = @import("rewrite.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const passes = @import("../passes.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Op = ssa.Op;
const Id = ssa.ValueId;
const heap = std.heap;
const math = std.math;
const full = math.maxInt(u64);

/// A loop can want one more bit on each turn. After this many turns everything is wanted.
const turns = 4;

pub const Wanted = struct {
    bits: []const u64,

    pub fn of(f: *const F, order: []const ssa.BlockId, scratch: A) A.Error!Wanted {
        const bits = try scratch.alloc(u64, f.insts.len);
        @memset(bits, 0);
        propagate(f, order, bits);
        return .{ .bits = bits };
    }

    fn propagate(f: *const F, order: []const ssa.BlockId, bits: []u64) void {
        for (0..turns) |_| {
            var changed = false;
            var at = order.len;
            while (at != 0) {
                at -= 1;
                const b = f.blocks.items[order[at]];
                var i = b.inst_end;
                while (i > b.inst_start + 1) {
                    i -= 1;
                    changed = mark(f, bits, i) or changed;
                }
            }
            if (!changed) return;
        }
        @memset(bits, full);
    }

    /// Adds what the instruction reads of each input.
    fn mark(f: *const F, bits: []u64, i: usize) bool {
        const x = f.insts.get(i);
        var changed = false;
        var inputs = f.operands(i);
        while (inputs.next()) |input| {
            if (input.value >= bits.len) continue;
            const slot = &bits[input.value];
            const more = slot.* | reads(f, x, input.value, bits[i]);
            changed = changed or more != slot.*;
            slot.* = more;
        }
        return changed;
    }

    /// The bits of `input` that can change a bit of the result that is wanted.
    fn reads(f: *const F, x: ssa.Inst, input: Id, wanted: u64) u64 {
        if (x.op != .phi and x.ty != .u64) return full;
        switch (x.op) {
            .phi => return wanted,
            // What it says of the word is about every bit of it: of `x & 255` it may say "less than 256", of `x` not.
            .copy => return if (x.rhs == ssa.NONE) wanted else full,
            // The condition can be the value itself.
            .select => return if (x.lhs == input) full else wanted,
            .bit_or, .bit_xor => return wanted,
            .bit_and => {
                const mask = constant(f, if (x.lhs == input) x.rhs else x.lhs) orelse return wanted;
                return wanted & mask;
            },
            // A carry only goes up.
            .add, .sub, .mul => return below(wanted),
            .shl, .lsr => {
                if (x.rhs == input) return full;
                const by: u6 = @truncate(constant(f, x.rhs) orelse return full);
                return if (x.op == .shl) wanted >> by else wanted << by;
            },
            .ror32 => return if (x.rhs == input) full else math.maxInt(u32),
            else => return full,
        }
    }

    fn below(wanted: u64) u64 {
        return if (wanted == 0) 0 else @as(u64, full) >> @intCast(@clz(wanted));
    }
};

fn constant(f: *const F, id: Id) ?u64 {
    return if (id < f.insts.len and f.insts.items(.op)[id] == .const_u64) f.constValueAt(id) else null;
}

/// `settled` holds what is true of each value wherever it is defined, or is empty.
///
/// Every value keeps the bits of it that are wanted, and nothing else. That is enough for a new input: whoever reads
/// some bits of `a | b` already wanted those bits of `a`. So a fact may show that an input is not needed, and never
/// that the one that stays has other bits clear.
pub fn run(a: A, f: *F, settled: []const facts.Range, order: []const ssa.BlockId, scratch: A) !bool {
    var later: Later = .{};
    defer later.deinit(scratch);
    const changed = try reread(f, settled, order, &later, scratch);
    if (later.zeroed.items.len == 0 and later.shifts.items.len == 0) return changed;
    var plan: Plan = .{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    const zero = try plan.emit(ssa.Inst.makeConst(.u64, 0));
    for (later.shifts.items) |*s| s.x.rhs = try plan.emit(ssa.Inst.makeConst(.u64, s.x.rhs));
    try plan.stage(f.blocks.items[0].inst_start + 1, .insert);
    const ready = try plan.prepare(a, f);
    defer ready.deinit();
    for (later.zeroed.items) |z| z.input.set(f, z.user, zero);
    for (later.shifts.items) |s| f.insts.set(s.at, s.x);
    _ = ready.apply();
    return true;
}

/// What needs a new constant, for the caller.
pub const Later = struct {
    /// Inputs that are zero where they are read. With nothing settled there is none.
    zeroed: std.ArrayList(struct { user: usize, input: ssa.Operand }) = .empty,
    /// Two shifts as one. `rhs` is still the distance and not a value.
    shifts: std.ArrayList(struct { at: usize, x: ssa.Inst }) = .empty,

    pub fn deinit(l: *Later, a: A) void {
        l.zeroed.deinit(a);
        l.shifts.deinit(a);
    }
};

fn multiByte(w: u64) bool {
    var seen: u8 = 0;
    var v = w;
    while (v != 0) : (v >>= 8) {
        if (v & 0xff != 0) {
            seen += 1;
            if (seen > 1) return true;
        }
    }
    return false;
}

fn protectSwap(
    protected: *?Bitset,
    wanted_bits: []u64,
    grew: *bool,
    scratch: A,
    n: usize,
    matched: bit_count.SwapMatch,
    word_mask: u64,
) A.Error!void {
    if (protected.* == null) protected.* = try Bitset.init(scratch, n);
    for (matched.nodes) |id| protected.*.?.set(id);
    if (matched.src < wanted_bits.len) {
        const more = wanted_bits[matched.src] | word_mask;
        if (more != wanted_bits[matched.src]) {
            wanted_bits[matched.src] = more;
            grew.* = true;
        }
    }
}

/// Marks internal nodes of live 32/64-bit byte- and bit-reversal networks so demanded-bits
/// rewrites do not split their shared source across even/odd lanes and defeat hardware selection
/// or wide-load gathering. Demands the full word of each protected source so partial masks on the
/// swap output cannot zero out lanes of the source and fold away upper swap stages.
fn protectedSwaps(f: *const F, wanted_bits: []u64, order: []const ssa.BlockId, scratch: A) A.Error!?Bitset {
    const ops = f.insts.items(.op);
    if (std.mem.findScalar(Op, ops, .bit_or) == null) return null;
    const p = bit_count.init(f);
    const byte_order = passes.runs(.byte_order);
    var protected: ?Bitset = null;
    var grew = false;
    var buf: [64]u32 = undefined;
    for (ops, 0..) |op, idx| {
        if (op != .bit_or and op != .bit_and) continue;
        const w = wanted_bits[idx];
        if (w == 0) continue;
        const i: u32 = @intCast(idx);
        if (@popCount(w) > 1) {
            if (p.collectSwap(i, u64, 32, 1, &buf)) |m| {
                try protectSwap(&protected, wanted_bits, &grew, scratch, ops.len, m, full);
            } else if (byte_order and multiByte(w)) {
                if (p.collectSwap(i, u64, 32, 8, &buf)) |m| {
                    try protectSwap(&protected, wanted_bits, &grew, scratch, ops.len, m, full);
                }
            }
        }
        const w32 = w & math.maxInt(u32);
        if (@popCount(w32) > 1) {
            if (p.collectSwap(i, u32, 16, 1, &buf)) |m| {
                try protectSwap(&protected, wanted_bits, &grew, scratch, ops.len, m, math.maxInt(u32));
            } else if (byte_order and multiByte(w32)) {
                if (p.collectSwap(i, u32, 16, 8, &buf)) |m| {
                    try protectSwap(&protected, wanted_bits, &grew, scratch, ops.len, m, math.maxInt(u32));
                }
            }
        }
    }
    if (grew) Wanted.propagate(f, order, wanted_bits);
    return protected;
}

/// Takes inputs from further back, in place.
pub fn reread(f: *F, settled: []const facts.Range, order: []const ssa.BlockId, later: *Later, scratch: A) A.Error!bool {
    const bits = try scratch.alloc(u64, f.insts.len);
    defer scratch.free(bits);
    @memset(bits, 0);
    Wanted.propagate(f, order, bits);
    var protected = try protectedSwaps(f, bits, order, scratch);
    defer if (protected) |*p| p.deinit(scratch);
    var changed = false;
    for (order) |b| {
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end) |i| {
            const x = f.insts.get(i);
            if (x.op != .phi and x.ty != .u64 or bits[i] == 0) continue;
            if (protected) |p| if (p.get(i)) continue;
            var inputs = f.operands(i);
            while (inputs.next()) |input| {
                if (!word(f, input.value) or f.insts.items(.op)[input.value] == .const_u64) continue;
                const need = Wanted.reads(f, x, input.value, bits[i]);
                if (x.op == .phi and clear(settled, input.value, need)) {
                    try later.zeroed.append(scratch, .{ .user = i, .input = input });
                    continue;
                }
                const v = back(f, settled, protected, input.value, need);
                if (v == input.value) continue;
                input.set(f, i, v);
                changed = true;
            }
            if (oneShift(f, f.insts.get(i), bits[i])) |one| {
                try later.shifts.append(scratch, .{ .at = i, .x = one });
            }
        }
    }
    return changed;
}

/// A shift out and one of another distance back are one, for a reader of `bits` that the way out did not lose. So a
/// field of a word that was just packed comes from the field itself.
fn oneShift(f: *const F, x: ssa.Inst, bits: u64) ?ssa.Inst {
    if (x.op != .shl and x.op != .lsr) return null;
    const by: u6 = @truncate(constant(f, x.rhs) orelse return null);
    var from = x.lhs;
    while (from < f.insts.len and f.insts.items(.op)[from] == .copy) from = f.insts.items(.lhs)[from];
    if (from >= f.insts.len) return null;
    const inner = f.insts.get(from);
    if (inner.op != @as(Op, if (x.op == .lsr) .shl else .lsr) or inner.ty != .u64 or !word(f, inner.lhs)) return null;
    const out: u6 = @truncate(constant(f, inner.rhs) orelse return null);
    const kept = if (x.op == .lsr) @as(u64, full) >> by else @as(u64, full) << by;
    // One distance for both is no shift at all: `before`.
    if (out == by or bits & ~kept != 0) return null;
    var one = x;
    one.op = if (by > out) x.op else inner.op;
    one.lhs = inner.lhs;
    one.rhs = if (by > out) by - out else out - by;
    return one;
}

/// Whether every bit in `bits` is zero wherever `id` is used.
fn clear(settled: []const facts.Range, id: Id, bits: u64) bool {
    return id < settled.len and settled[id].zeros | ~bits == full;
}

/// The value furthest back that has the same `bits` as `id`.
fn back(f: *const F, settled: []const facts.Range, protected: ?Bitset, id: Id, bits: u64) Id {
    var best = id;
    var v = id;
    // Each step goes to an earlier definition. A longer chain gets the next round.
    for (0..8) |_| {
        if (protected) |p| if (p.get(v)) return best;
        const x = f.insts.get(v);
        // The word that a copy speaks of is the same one. Without a step behind it, the reader would only lose what the
        // copy says.
        const same = x.op == .copy;
        const next = if (same) x.lhs else before(f, settled, x, bits) orelse return best;
        if (!word(f, next)) return best;
        v = next;
        if (!same) best = v;
    }
    return best;
}

fn before(f: *const F, settled: []const facts.Range, x: ssa.Inst, bits: u64) ?Id {
    if (x.ty != .u64) return null;
    switch (x.op) {
        .bit_or, .bit_xor, .add => {
            const low = if (x.op == .add) Wanted.below(bits) else bits;
            return if (clear(settled, x.rhs, low)) x.lhs else if (clear(settled, x.lhs, low)) x.rhs else null;
        },
        .bit_and => for ([_][2]Id{ .{ x.lhs, x.rhs }, .{ x.rhs, x.lhs } }) |pair| {
            if (bits & ~(constant(f, pair[1]) orelse continue) == 0) return pair[0];
        } else return null,
        // Out and back again.
        .lsr, .shl => {
            const by: u6 = @truncate(constant(f, x.rhs) orelse return null);
            if (x.lhs >= f.insts.len) return null;
            const inner = f.insts.get(x.lhs);
            if (inner.op != @as(Op, if (x.op == .lsr) .shl else .lsr) or inner.ty != .u64) return null;
            if (@as(u6, @truncate(constant(f, inner.rhs) orelse return null)) != by) return null;
            const kept = if (x.op == .lsr) @as(u64, full) >> by else @as(u64, full) << by;
            return if (bits & ~kept == 0) inner.lhs else null;
        },
        else => return null,
    }
}

fn word(f: *const F, id: Id) bool {
    return id < f.insts.len and f.insts.items(.ty)[id] == .u64;
}

test "a pass that keeps only wanted bits does not lean on the bits it lets go" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "bits", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const y = try b.param(0);
    const eight = try b.constU64(8);
    // Without its high byte, by shifts. The mask then says the same once more, and one of the two has to stay.
    const v = try b.lsr(try b.shl(y, eight), eight);
    try b.ret(try b.bitAnd(v, try b.constU64(full >> 8)));
    var f = try b.finish();
    var tree = try ssa.computeDominators(a, &f);
    var s = try facts.init(a, &f, &tree);
    for (f.blocks.items[0].inst_start + 1..f.insts.len - 1) |i| try s.define(@intCast(i));
    for (0..3) |_| _ = try run(a, &f, s.settled, tree.rpo_order, a);
    try ssa.validateFunc(a, &f, null);
    // Following copies from the result to the word, a mask or the shifts must be on the way.
    const last = f.insts.items(.op)[f.original(f.insts.items(.lhs)[f.insts.len - 1])];
    try t.expect(last == .bit_and or last == .lsr);
}

test "what a copy says of a masked word is not said of the word without its mask" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]u64{ 255, 1 }) |read| {
        var b = try ssa.SsaBuilder.init(a, "byte", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        const y = try b.param(0);
        const byte = try b.know(try b.bitAnd(y, try b.constU64(255)), .{ .below = 256 });
        try b.ret(try b.bitAnd(byte, try b.constU64(read)));
        var f = try b.finish();
        // One round could take the mask in front of the copy, and the next the one behind it.
        for (0..3) |_| {
            _ = try @import("flow.zig").run(a, &f, a, false);
            try ssa.validateFunc(a, &f, null);
            const module: ssa.Module = .{};
            var m = ssa.Interp.init(a, &module, .{});
            const got = try m.run(&f, &.{.{ .word = 0x1ff }});
            try t.expectEqual(read, try got.bits());
        }
        // Whoever reads one bit of the byte still does without the first mask.
        const last = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
        if (read == 1) try t.expect(last.op == .bit_and and f.insts.items(.op)[last.lhs] == .param);
    }
}

test "what a copy says of a sum is not said of one of its terms" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "sum", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    // The low four bits of `16 + x` are those of `x`, which can be zero.
    const sum = try b.know(try b.add(try b.param(0), try b.constU64(16)), .{ .nonzero = true });
    try b.ret(try b.bitAnd(sum, try b.constU64(15)));
    var f = try b.finish();
    for (0..3) |_| {
        _ = try @import("flow.zig").run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        const module: ssa.Module = .{};
        for ([_]u64{ 0, 5, 32 }) |x| {
            var m = ssa.Interp.init(a, &module, .{});
            const got = try m.run(&f, &.{.{ .word = x }});
            try t.expectEqual(x & 15, try got.bits());
        }
    }
}

test "the payload that comes with a tag goes when only the tag is read" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "tag", &.{ .u64, .u64 }, .u64);
    b.switchToBlock(try b.createBlock());
    const tag = try b.param(0);
    const both = try b.bitOr(tag, try b.shl(try b.param(1), try b.constU64(8)));
    try b.ret(try b.bitAnd(both, try b.constU64(0xff)));
    var f = try b.finish();
    var tree = try ssa.computeDominators(a, &f);
    var s = try facts.init(a, &f, &tree);
    for (f.blocks.items[0].inst_start + 1..f.insts.len - 1) |i| try s.define(@intCast(i));
    try t.expect(try run(a, &f, s.settled, tree.rpo_order, a));
    const mask = f.insts.get(f.insts.items(.lhs)[f.insts.len - 1]);
    try t.expect(mask.op == .bit_and and f.insts.items(.op)[mask.lhs] == .param);
}

test "a field of a word that was just packed is the field itself" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][3]u6{ .{ 8, 16, 0 }, .{ 24, 8, 0 }, .{ 40, 48, 8 }, .{ 8, 56, 48 }, .{ 8, 60, 0 } }) |shifts| {
        var b = try ssa.SsaBuilder.init(a, "field", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        const byte = try b.constU64(0xff);
        // Four bytes of the parameter in another order, moved as a whole, and one of them read.
        const x = try b.param(0);
        var word_ = try b.bitAnd(x, byte);
        for ([_]u64{ 32, 8, 16 }, 1..) |from, to| {
            const part = try b.bitAnd(try b.lsr(x, try b.constU64(from)), byte);
            word_ = try b.bitOr(word_, try b.shl(part, try b.constU64(8 * to)));
        }
        const moved = try b.shl(word_, try b.constU64(shifts[0]));
        try b.ret(try b.bitAnd(try b.lsr(moved, try b.constU64(shifts[1])), byte));
        var f = try b.finish();
        const module: ssa.Module = .{};
        const inputs = [_]u64{ 0, full, 0x0123456789abcdef, 0xf0e1d2c3b4a59687 };
        var want: [inputs.len]u64 = undefined;
        for (inputs, &want) |input, *w| {
            var m = ssa.Interp.init(a, &module, .{});
            w.* = try (try m.run(&f, &.{.{ .word = input }})).bits();
        }
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        for (inputs, want) |input, w| {
            var m = ssa.Interp.init(a, &module, .{});
            try t.expectEqual(w, try (try m.run(&f, &.{.{ .word = input }})).bits());
        }
        for (f.insts.items(.op)) |op| try t.expect(op != .bit_or);
    }
}

test "wanted preserves multi-byte swap_bytes over byte-gathered words while collapsing single-byte extracts" {
    const t = std.testing;
    const bytes = [_]u8{ 0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef };
    inline for (.{ u32, u64 }) |Word| {
        for ([_]u64{ math.maxInt(Word), 0x00ff_ffff, 0xff }) |final_mask| {
            errdefer std.debug.print("failed Word={s} final_mask=0x{x}\n", .{ @typeName(Word), final_mask });
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var b = try ssa.SsaBuilder.init(a, "be_swap", &.{.ptr}, .u64);
            b.switchToBlock(try b.createBlock());
            const p = try b.param(0);
            const n_bytes: usize = @sizeOf(Word);
            var w = try b.load8(p, 0);
            for (1..n_bytes) |k| {
                const byte = try b.load8(p, @intCast(k));
                w = try b.bitOr(w, try b.shl(byte, try b.constU64(k * 8)));
            }
            var v = w;
            var by: u64 = 8;
            while (by < @bitSizeOf(Word)) : (by *= 2) {
                const m = try b.constU64(math.maxInt(Word) & @as(u64, switch (by) {
                    8 => 0x00ff_00ff_00ff_00ff,
                    16 => 0x0000_ffff_0000_ffff,
                    else => 0xffff_ffff,
                }));
                const k = try b.constU64(by);
                v = try b.bitOr(try b.bitAnd(try b.lsr(v, k), m), try b.shl(try b.bitAnd(v, m), k));
            }
            const out = if (final_mask == math.maxInt(Word)) v else try b.bitAnd(v, try b.constU64(final_mask));
            try b.ret(out);
            var f = try b.finish();
            var orig = try f.clone(a);
            _ = try @import("pipeline.zig").optimizeFunc(a, &f);
            try ssa.validateFunc(a, &f, null);
            const module: ssa.Module = .{};
            var interp0 = ssa.Interp.init(a, &module, .{});
            var interp1 = ssa.Interp.init(a, &module, .{});
            const s0 = try interp0.allocate(16, 8);
            const s1 = try interp1.allocate(16, 8);
            for (bytes, 0..) |byte, k| {
                try interp0.store(.{ .slot = s0 }, @intCast(k), 1, .{ .word = byte });
                try interp1.store(.{ .slot = s1 }, @intCast(k), 1, .{ .word = byte });
            }
            const want = try (try interp0.run(&orig, &.{.{ .slot = s0 }})).bits();
            const got = try (try interp1.run(&f, &.{.{ .slot = s1 }})).bits();
            try t.expectEqual(want, got);
            const ret_val = f.insts.items(.lhs)[f.insts.len - 1];
            const swap_root = if (final_mask == math.maxInt(Word))
                ret_val
            else if (f.insts.items(.op)[ret_val] == .bit_and)
                f.insts.items(.lhs)[ret_val]
            else
                ret_val;
            if (final_mask == 0xff) {
                // Single-byte extract must collapse directly to the last byte load without any swap network.
                try t.expectEqual(@as(?u32, null), bit_count.init(&f).reverseBytes(swap_root, Word));
                try t.expectEqual(.load8, f.insts.items(.op)[ret_val]);
            } else {
                try t.expect(bit_count.init(&f).reverseBytes(swap_root, Word) != null);
            }
        }
    }
}

test "wanted preserves multi-bit reverseBits while collapsing single-bit extracts" {
    const t = std.testing;
    for ([_]u64{ math.maxInt(u32), 1 }) |final_mask| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "rbit32", &.{.ptr}, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        var w = try b.load8(p, 0);
        for (1..4) |k| {
            w = try b.bitOr(w, try b.shl(try b.load8(p, @intCast(k)), try b.constU64(k * 8)));
        }
        var v = w;
        for ([_]struct { s: u64, m: u64 }{
            .{ .s = 1, .m = 0x5555_5555 },
            .{ .s = 2, .m = 0x3333_3333 },
            .{ .s = 4, .m = 0x0f0f_0f0f },
            .{ .s = 8, .m = 0x00ff_00ff },
            .{ .s = 16, .m = 0x0000_ffff },
        }) |st| {
            const m = try b.constU64(st.m);
            const k = try b.constU64(st.s);
            v = try b.bitOr(try b.bitAnd(try b.lsr(v, k), m), try b.shl(try b.bitAnd(v, m), k));
        }
        const out = if (final_mask == math.maxInt(u32)) v else try b.bitAnd(v, try b.constU64(final_mask));
        try b.ret(out);
        var f = try b.finish();
        var orig = try f.clone(a);
        _ = try @import("pipeline.zig").optimizeFunc(a, &f);
        try ssa.validateFunc(a, &f, null);
        const module: ssa.Module = .{};
        var interp0 = ssa.Interp.init(a, &module, .{});
        var interp1 = ssa.Interp.init(a, &module, .{});
        const s0 = try interp0.allocate(16, 8);
        const s1 = try interp1.allocate(16, 8);
        for ([_]u8{ 0x12, 0x34, 0x56, 0x89 }, 0..) |byte, k| {
            try interp0.store(.{ .slot = s0 }, @intCast(k), 1, .{ .word = byte });
            try interp1.store(.{ .slot = s1 }, @intCast(k), 1, .{ .word = byte });
        }
        try t.expectEqual(
            try (try interp0.run(&orig, &.{.{ .slot = s0 }})).bits(),
            try (try interp1.run(&f, &.{.{ .slot = s1 }})).bits(),
        );
        const ret_val = f.insts.items(.lhs)[f.insts.len - 1];
        if (final_mask == 1) {
            try t.expectEqual(@as(?u32, null), bit_count.init(&f).reverseBits(ret_val, u32));
        } else {
            try t.expect(bit_count.init(&f).reverseBits(ret_val, u32) != null);
        }
    }
}
