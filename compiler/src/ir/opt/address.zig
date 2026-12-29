//! An address as a sum: one value, `scale` times another one, and a number.
//!
//! The same address is written in several orders, `(p + 8) + i` and `(p + i) + 8`, and which one a pass meets depends
//! on the rules that ran before it. So whoever asks what an address is made of asks here and not for the form of its
//! sum. All sums wrap as words do, so the order never matters to what they are.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Place = @import("memory_ssa.zig").Place;
const F = ssa.Function;
const Id = ssa.ValueId;
const Address = @This();

/// Where `scale` is 1 neither of the two is before the other, and the lower one stands first.
parts: [2]Id,
scale: u32,
at: u64,

/// Null where `id` is not a sum of two values.
pub fn of(f: *const F, id: Id) ?Address {
    const outer = known(f, id);
    const x = f.insts.get(outer.from);
    if (x.op != .add and x.op != .gep or !word(f, outer.from)) return null;
    const scale: u32 = if (x.op == .add) 1 else x.aux;
    const parts = [2]Place{ known(f, x.lhs), known(f, x.rhs) };
    var sum: Address = .{
        .parts = .{ parts[0].from, parts[1].from },
        .scale = scale,
        .at = outer.at +% parts[0].at +% parts[1].at *% scale,
    };
    if (scale == 1 and sum.parts[1] < sum.parts[0]) std.mem.swap(Id, &sum.parts[0], &sum.parts[1]);
    return sum;
}

/// The value that `id` names again or is at a known distance from.
pub fn known(f: *const F, id: Id) Place {
    var p: Place = .{ .from = id };
    // Chains of these are folded, so few are left in one.
    for (0..8) |_| {
        const x = f.insts.get(p.from);
        const next, const by: Id, const scale: u32, const negate: bool = switch (x.op) {
            .copy, .reinterpret => .{ x.lhs, ssa.NONE, 0, false },
            .gep => .{ x.lhs, x.rhs, x.aux, false },
            .add => if (number(f, x.rhs)) .{ x.lhs, x.rhs, 1, false } else .{ x.rhs, x.lhs, 1, false },
            .sub => .{ x.lhs, x.rhs, 1, true },
            else => break,
        };
        // Fewer bits than an address has wrap earlier.
        if (by != ssa.NONE and !number(f, by) or !word(f, p.from) or !word(f, next)) break;
        if (by != ssa.NONE) {
            const delta = f.constValueAt(by) *% scale;
            if (negate) p.at -%= delta else p.at +%= delta;
        }
        p.from = next;
    }
    return p;
}

/// `base + index * scale + at`.
pub const Element = struct { index: Id, scale: u64, at: u64 };

/// The sum as an element behind `base`, which is one of `parts`. A shift, a product and a number inside of the index
/// are counted in `scale` and `at`: `base + ((i + 2) << 3)` is `i`, 8 and 16.
pub fn over(s: Address, f: *const F, base: Id) ?Element {
    const index = if (s.parts[0] == base)
        s.parts[1]
    else if (s.scale == 1 and s.parts[1] == base)
        s.parts[0]
    else
        return null;
    var e: Element = .{ .index = index, .scale = s.scale, .at = s.at };
    for (0..4) |_| {
        const inner = known(f, e.index);
        e.at +%= inner.at *% e.scale;
        e.index = inner.from;
        const x = f.insts.get(e.index);
        if (x.ty != .u64 or (x.op != .shl and x.op != .mul) or !number(f, x.rhs)) break;
        const by = f.constValueAt(x.rhs);
        // A shift counts modulo the width of the word.
        e.scale *%= if (x.op == .mul) by else @as(u64, 1) << @truncate(by);
        e.index = x.lhs;
    }
    return e;
}

/// `index` and `scale` where `end` is `start + index * scale`.
pub fn between(f: *const F, start: Id, end: Id) ?struct { index: Id, scale: u32 } {
    const from = known(f, start);
    const whole = known(f, end);
    const x = f.insts.get(whole.from);
    if (x.op != .add and x.op != .gep or !word(f, whole.from)) return null;
    const scale: u32 = if (x.op == .add) 1 else x.aux;
    // Only the number at `start` is looked through. One that belongs to the index stays there.
    for ([_][2]Id{ .{ x.lhs, x.rhs }, .{ x.rhs, x.lhs } }, 0..) |side, turned| {
        if (turned == 1 and x.op == .gep) break;
        const base = known(f, side[0]);
        if (base.from == from.from and base.at +% whole.at == from.at and f.insts.items(.ty)[side[1]] == .u64) {
            return .{ .index = side[1], .scale = scale };
        }
    }
    return null;
}

fn number(f: *const F, id: Id) bool {
    return f.insts.items(.op)[id] == .const_u64;
}

fn word(f: *const F, id: Id) bool {
    const ty = f.insts.items(.ty)[id];
    return ty == .u64 or ty == .ptr;
}

test "an address is the same sum in every order" {
    const t = std.testing;
    var b = try ssa.SsaBuilder.init(t.allocator, "address", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const base = try b.param(0);
    const by = try b.param(1);
    const two = try b.constU64(2);
    const eight = try b.constU64(8);
    const field = try b.add(base, eight);
    const bytes = 7;
    const words = 5;
    // Each is stored, as `finish` numbers the values anew.
    for ([_]Id{
        base,
        by,
        field,
        try b.add(try b.add(base, by), try b.constU64(9)),
        try b.binop(.add, .u32, by, eight),
        // `base + by + 8`. In the last one the number belongs to the index.
        try b.add(field, by),
        try b.add(by, field),
        try b.add(try b.add(base, by), eight),
        try b.add(eight, try b.add(by, base)),
        try b.gep(field, by, 1),
        try b.add(try b.gep(base, by, 1), eight),
        try b.add(base, try b.add(by, eight)),
        // `base + by * 4 + 8`.
        try b.gep(field, by, 4),
        try b.add(try b.gep(base, by, 4), eight),
        try b.gep(base, try b.add(by, two), 4),
        try b.add(try b.add(base, try b.shl(by, two)), eight),
        try b.add(try b.mul(try b.add(by, two), try b.constU64(4)), base),
    }) |value| try b.store64(base, value, 0);
    try b.ret(by);
    var f = try b.finish();
    defer f.deinit(t.allocator);
    var ids: [5 + bytes + words]Id = undefined;
    var count: usize = 0;
    for (f.insts.items(.op), f.insts.items(.rhs)) |op, value| {
        if (op == .store64) {
            ids[count] = value;
            count += 1;
        }
    }
    try t.expectEqual(ids.len, count);
    const p = ids[0];
    const i = ids[1];
    const start = ids[2];
    const ends = ids[5..][0..bytes];
    for (ends) |end| {
        const sum = Address.of(&f, end).?;
        try t.expectEqual(1, sum.scale);
        try t.expectEqual(8, sum.at);
        try t.expectEqual(Element{ .index = i, .scale = 1, .at = 8 }, sum.over(&f, p).?);
        try t.expectEqual(Element{ .index = p, .scale = 1, .at = 8 }, sum.over(&f, i).?);
    }
    for (ends[0 .. bytes - 1]) |end| try t.expectEqual(i, between(&f, start, end).?.index);
    const inside = between(&f, p, ends[bytes - 1]).?;
    try t.expectEqual(Place{ .from = i, .at = 8 }, known(&f, inside.index));
    for (ids[5 + bytes ..]) |end| {
        const sum = Address.of(&f, end).?;
        try t.expectEqual(Element{ .index = i, .scale = 4, .at = 8 }, sum.over(&f, p).?);
        try t.expectEqual(null, sum.over(&f, start));
    }
    for (ids[5 + bytes ..][0..2]) |end| try t.expectEqual(4, between(&f, start, end).?.scale);
    try t.expectEqual(null, between(&f, start, ids[3]));
    // One value and a number is no sum of two, and fewer bits than an address has are not looked through.
    try t.expectEqual(null, of(&f, start));
    try t.expectEqual(ids[4], known(&f, ids[4]).from);
}
