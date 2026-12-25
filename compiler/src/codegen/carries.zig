//! `s = x + y` wraps if `s < x`, and just as well if `s < y`.
//!
//! Where `x` is a sum that a loop goes on with, and `s` its next value, the first question needs both at once: two
//! registers, and a copy from one to the other in every turn. The second one lets `x` end where `s` begins. Programs
//! ask the first one, because that is how a checked sum is written.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const F = ssa.Function;

/// `lowered` is a copy of `original` that may change. It is made here when there was none.
pub fn lower(scratch: std.mem.Allocator, original: *const F, lowered: *?F) !void {
    if (!opt.passes.runs(.carries)) return;
    const seen: *const F = if (lowered.*) |*f| f else original;
    for (0..seen.insts.len) |i| {
        const found = match(seen, @intCast(i)) orelse continue;
        if (lowered.* == null) lowered.* = try original.clone(scratch);
        const insts = lowered.*.?.insts;
        if (found.right) insts.items(.rhs)[i] = found.other else insts.items(.lhs)[i] = found.other;
    }
}

/// The other operand of the sum that the comparison `i` asks about, and on which side it goes.
fn match(f: *const F, i: u32) ?struct { other: u32, right: bool } {
    const x = f.insts.get(i);
    // `s < x` says that it wraps, `x <= s` that it does not.
    const s, const old, const right = switch (x.op) {
        .cmp_ult => .{ x.lhs, x.rhs, true },
        .cmp_ule => .{ x.rhs, x.lhs, false },
        else => return null,
    };
    // Behind the sum itself the other operand is still where the sum found it.
    if (s + 1 != i or f.insts.items(.op)[old] != .phi) return null;
    const sum = f.insts.get(s);
    if (sum.op != .add or sum.ty != .u64 or f.insts.items(.ty)[old] != .u64 or sum.lhs == sum.rhs) return null;
    const other = if (sum.lhs == old) sum.rhs else if (sum.rhs == old) sum.lhs else return null;
    if (f.insts.items(.ty)[other] != .u64) return null;
    // A constant can need a register of its own for the question.
    if (f.insts.items(.op)[other] == .const_u64 or f.insts.items(.op)[other] == .phi) return null;
    for (f.phiArgsOf(old)) |in| if (in.value == s) return .{ .other = other, .right = right };
    return null;
}

test "whether a running sum wraps is asked of what was added" {
    const t = std.testing;
    const a = t.allocator;
    const Case = struct { ule: bool = false, swapped: bool = false, next: bool = true, done: bool = true };
    for ([_]Case{ .{}, .{ .ule = true }, .{ .swapped = true }, .{ .next = false, .done = false } }) |case| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "f", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const wrapped = try b.createBlock();
        const out = try b.createBlock();
        b.switchToBlock(entry);
        const step = try b.param(0);
        const turns = try b.param(1);
        const zero = try b.constU64(0);
        try b.writeVar(0, entry, zero);
        try b.writeVar(1, entry, zero);
        try b.jump(head);
        b.switchToBlock(head);
        const total = try b.readVar(0, head);
        const k = try b.readVar(1, head);
        const y = try b.bitXor(step, k);
        const sum = if (case.swapped) try b.add(y, total) else try b.add(total, y);
        if (case.ule) {
            try b.branch(try b.cmp(.cmp_ule, total, sum), body, wrapped);
        } else {
            try b.branch(try b.cmp(.cmp_ult, sum, total), wrapped, body);
        }
        b.switchToBlock(body);
        try b.writeVar(0, body, if (case.next) sum else y);
        const more = try b.add(k, try b.constU64(1));
        try b.writeVar(1, body, more);
        try b.branch(try b.cmp(.cmp_ult, more, turns), head, out);
        try b.sealBlock(head);
        b.switchToBlock(wrapped);
        try b.ret(try b.constU64(7));
        b.switchToBlock(out);
        try b.ret(sum);
        const before = try b.finish();
        _ = try m.addFunction(a, before);
        var changed: ?F = null;
        try lower(a, &m.functions.items[0], &changed);
        try t.expectEqual(case.done, changed != null);
        _ = try m.addFunction(a, changed orelse continue);
        try ssa.validateModule(a, &m);
        for ([_]u64{ 0, 1, 1 << 63, std.math.maxInt(u64) }) |v| {
            for ([_]u64{ 1, 2, 9 }) |n| {
                var got: [2]u64 = undefined;
                for (&got, 0..) |*g, f| {
                    var vm = ssa.Interp.init(a, &m, .{});
                    g.* = try (try vm.call(@intCast(f), &.{ .{ .word = v }, .{ .word = n } })).bits();
                }
                try t.expectEqual(got[0], got[1]);
            }
        }
    }
}
