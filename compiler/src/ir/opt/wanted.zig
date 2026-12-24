//! Which bits of a value anyone reads. Each input is then taken from further back if that has the same bits where its user
//! reads: past an arm of an `or`, a mask, a pair of shifts, the payload that comes with a tag.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const facts = @import("facts.zig");
const Plan = @import("rewrite.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Op = ssa.Op;
const Id = ssa.ValueId;
const full = std.math.maxInt(u64);

/// A loop can want one more bit on each turn. After this many turns everything is wanted.
const turns = 4;

pub const Wanted = struct {
    bits: []const u64,

    pub fn of(f: *const F, order: []const ssa.BlockId, scratch: A) A.Error!Wanted {
        const bits = try scratch.alloc(u64, f.insts.len);
        @memset(bits, 0);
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
            if (!changed) return .{ .bits = bits };
        }
        @memset(bits, full);
        return .{ .bits = bits };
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
            .ror32 => return if (x.rhs == input) full else std.math.maxInt(u32),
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
/// Every value keeps the bits of it that are wanted, and nothing else. That is enough for a new input: whoever reads some
/// bits of `a | b` already wanted those bits of `a`. So a fact may show that an input is not needed, and never that the
/// one that stays has other bits clear.
pub fn run(a: A, f: *F, settled: []const facts.Range, order: []const ssa.BlockId, scratch: A) !bool {
    var zeroed: Inputs = .empty;
    defer zeroed.deinit(scratch);
    const changed = try reread(f, settled, order, &zeroed, scratch);
    if (zeroed.items.len == 0) return changed;
    var plan: Plan = .{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    const zero = try plan.emit(ssa.Inst.makeConst(.u64, 0));
    try plan.stage(f.blocks.items[0].inst_start + 1, .insert);
    const ready = try plan.prepare(a, f);
    defer ready.deinit();
    for (zeroed.items) |z| z.input.set(f, z.user, zero);
    _ = ready.apply();
    return true;
}

pub const Inputs = std.ArrayList(struct { user: usize, input: ssa.Operand });

/// Takes inputs from further back, in place. Those that are zero where they are read are for the caller: with nothing
/// settled there is none.
pub fn reread(f: *F, settled: []const facts.Range, order: []const ssa.BlockId, zeroed: *Inputs, scratch: A) A.Error!bool {
    const wanted = try Wanted.of(f, order, scratch);
    defer scratch.free(wanted.bits);
    var changed = false;
    for (order) |b| {
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end) |i| {
            const x = f.insts.get(i);
            if (x.op != .phi and x.ty != .u64 or wanted.bits[i] == 0) continue;
            var inputs = f.operands(i);
            while (inputs.next()) |input| {
                if (!word(f, input.value) or f.insts.items(.op)[input.value] == .const_u64) continue;
                const bits = Wanted.reads(f, x, input.value, wanted.bits[i]);
                if (x.op == .phi and clear(settled, input.value, bits)) {
                    try zeroed.append(scratch, .{ .user = i, .input = input });
                    continue;
                }
                const v = back(f, settled, input.value, bits);
                if (v == input.value) continue;
                input.set(f, i, v);
                changed = true;
            }
        }
    }
    return changed;
}

/// Whether every bit in `bits` is zero wherever `id` is used.
fn clear(settled: []const facts.Range, id: Id, bits: u64) bool {
    return id < settled.len and settled[id].zeros | ~bits == full;
}

/// The value furthest back that has the same `bits` as `id`.
fn back(f: *const F, settled: []const facts.Range, id: Id, bits: u64) Id {
    var best = id;
    var v = id;
    // Each step goes to an earlier definition. A longer chain gets the next round.
    for (0..8) |_| {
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
    var arena = std.heap.ArenaAllocator.init(t.allocator);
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
    var id = f.insts.items(.lhs)[f.insts.len - 1];
    while (f.insts.items(.op)[id] == .copy) id = f.insts.items(.lhs)[id];
    const last = f.insts.items(.op)[id];
    try t.expect(last == .bit_and or last == .lsr);
}

test "what a copy says of a masked word is not said of the word without its mask" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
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
    var arena = std.heap.ArenaAllocator.init(t.allocator);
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
    var arena = std.heap.ArenaAllocator.init(t.allocator);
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
