//! The complete population-count identity shared by scalar and vector selection.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Function = ssa.Function;
const Pattern = @This();

f: *const Function,
ops: []const ssa.Op,
l: []const u32,
r: []const u32,
pub fn lit(p: Pattern, v: u32, k: u64) bool {
    return p.ops[v] == .const_u64 and p.f.constValueAt(v) == k;
}
pub fn with(p: Pattern, v: u32, tag: ssa.Op, k: u64) ?u32 {
    if (p.ops[v] != tag) return null;
    if (p.lit(p.r[v], k)) return p.l[v];
    if (tag != .lsr and tag != .sub and p.lit(p.l[v], k)) return p.r[v];
    return null;
}
pub fn narrow(p: Pattern, comptime Word: type, v: u32) ?u32 {
    return if (Word == u32) p.with(v, .bit_and, std.math.maxInt(Word)) else v;
}
pub fn source(p: Pattern, i: u32, comptime Word: type) ?u32 {
    const ones = std.math.maxInt(Word);
    // The multiply accumulates byte totals modulo the word width. Without
    // truncation, shifting the full product would leave extra high bits.
    const product = p.narrow(Word, p.with(i, .lsr, @bitSizeOf(Word) - 8) orelse return null) orelse return null;
    const bytes = p.with(product, .mul, 0x0101010101010101 & ones) orelse return null;
    const sum = p.narrow(Word, p.with(bytes, .bit_and, 0x0f0f0f0f0f0f0f0f & ones) orelse return null) orelse return null;
    if (p.ops[sum] != .add) return null;
    const groups = @min(p.l[sum], p.r[sum]);
    if (p.with(@max(p.l[sum], p.r[sum]), .lsr, 4) != groups) return null;
    const pairs = p.narrow(Word, groups) orelse return null;
    if (p.ops[pairs] != .add) return null;
    const a = p.with(p.l[pairs], .bit_and, 0x3333333333333333 & ones) orelse return null;
    const b = p.with(p.r[pairs], .bit_and, 0x3333333333333333 & ones) orelse return null;
    const dif = @min(a, b);
    if (p.with(@max(a, b), .lsr, 2) != dif) return null;
    const sub = p.narrow(Word, dif) orelse return null;
    if (p.ops[sub] != .sub) return null;
    const x = p.l[sub];
    const half_bits = p.with(p.r[sub], .bit_and, 0x5555555555555555 & ones) orelse return null;
    if (p.with(half_bits, .lsr, 1) != x) return null;
    return x;
}
pub fn init(f: *const Function) Pattern {
    return .{ .f = f, .ops = f.insts.items(.op), .l = f.insts.items(.lhs), .r = f.insts.items(.rhs) };
}
