//! Several integer comparisons behind one branch, select or truth value: a compare, then one conditional compare for
//! each further comparison. `ccmp` compares only if the flags already say yes, and otherwise writes the four flags in
//! its last field. So a sequence says "all of these", and "any of these" is "not all of the opposites".
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const types = @import("types.zig");
const arithmetic = @import("arithmetic.zig");
const Function = ssa.Function;
const Cond = types.Cond;

/// The most comparisons in one sequence. Each one waits for the flags of the one before it, so a longer sequence takes
/// longer than comparisons beside each other.
pub const most = 4;

/// Where in a sequence a tree can stand.
const Place = enum { anywhere, first, nowhere };

pub fn isComparison(op: ssa.Op) bool {
    return switch (op) {
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => true,
        else => false,
    };
}

pub fn isJoin(op: ssa.Op) bool {
    return op == .bit_and or op == .bit_or;
}

/// Whether `v`, or with `not` its opposite, asks for all of its two sides. Otherwise one of them is enough.
fn asksAll(f: *const Function, v: u32, not: bool) bool {
    return (f.insts.items(.op)[v] == .bit_and) != not;
}

/// Any side being enough is the opposite of a whole sequence, which nothing can stand before.
fn place(f: *const Function, v: u32, not: bool) Place {
    if (isComparison(f.insts.items(.op)[v])) return .anywhere;
    if (!asksAll(f, v, not)) return if (place(f, v, !not) == .nowhere) .nowhere else .first;
    const l = place(f, f.insts.items(.lhs)[v], not);
    const r = place(f, f.insts.items(.rhs)[v], not);
    if (l == .nowhere or r == .nowhere or (l == .first and r == .first)) return .nowhere;
    return if (l == .first or r == .first) .first else .anywhere;
}

/// Whether the tree at `root`, all of whose leaves are comparisons, is one sequence.
pub fn possible(f: *const Function, root: u32) bool {
    return place(f, root, false) != .nowhere;
}

/// Whether the second compare of a sequence has no field for the constant of `v`, but the first one has.
fn wide(f: *const Function, v: u32) bool {
    if (!isComparison(f.insts.items(.op)[v])) return false;
    for ([_]u32{ f.insts.items(.lhs)[v], f.insts.items(.rhs)[v] }) |x| {
        if (f.insts.items(.op)[x] != .const_u64) continue;
        const k = f.constValueAt(x);
        if (k > arithmetic.conditional_limit and k <= arithmetic.compare_limit) return true;
    }
    return false;
}

/// Emits the tree at `v` and returns the condition under which it holds, or with `not` does not hold. With `held`, that
/// is also false wherever `held` was false before.
pub fn flags(a: std.mem.Allocator, code: *std.ArrayListUnmanaged(u32), f: *const Function, locs: []const types.Loc, v: u32, not: bool, held: ?Cond) types.CodegenError!Cond {
    if (isComparison(f.insts.items(.op)[v])) return arithmetic.integerFlags(a, code, f, .native, locs, v, not, held);
    if (!asksAll(f, v, not)) {
        std.debug.assert(held == null);
        return (try flags(a, code, f, locs, v, !not, null)).invert();
    }
    var sides = [2]u32{ f.insts.items(.lhs)[v], f.insts.items(.rhs)[v] };
    if (place(f, sides[0], not) != .first and (place(f, sides[1], not) == .first or (wide(f, sides[1]) and !wide(f, sides[0]))))
        std.mem.swap(u32, &sides[0], &sides[1]);
    return flags(a, code, f, locs, sides[1], not, try flags(a, code, f, locs, sides[0], not, held));
}
