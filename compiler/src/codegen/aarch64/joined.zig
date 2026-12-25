//! Several integer comparisons behind one branch, select or truth value: a compare, then one conditional compare for
//! each further comparison. `ccmp` compares only if the flags already say yes, and otherwise writes the four flags in
//! its last field. So a sequence says "all of these", and "any of these" is "not all of the opposites".
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const types = @import("types.zig");
const arithmetic = @import("arithmetic.zig");
const Function = ssa.Function;
const Cond = types.Cond;

const branches = @import("../../ir/opt.zig").joined_branches;
pub const most = branches.Sequence.most;
pub const isComparison = branches.isComparison;
pub const isJoin = branches.isJoin;

const Everything = struct {
    pub fn has(_: Everything, _: u32) bool {
        return true;
    }
};

/// Whether the tree at `root`, all of whose leaves are comparisons, is one sequence.
pub fn possible(f: *const Function, root: u32) bool {
    return branches.describe(f, root, Everything{}) != null;
}

/// Whether `v`, or with `not` its opposite, can only stand first.
fn first(f: *const Function, v: u32, not: bool) bool {
    return branches.describe(f, v, Everything{}).?.place[@intFromBool(not)] == .first;
}

/// Whether the second compare of a sequence has no field for the constant of `v`, but the first one has.
fn wide(f: *const Function, v: u32) bool {
    if (!isComparison(f.insts.items(.op)[v])) return false;
    for ([_]u32{ f.insts.items(.lhs)[v], f.insts.items(.rhs)[v] }) |x| {
        if (f.insts.items(.op)[x] != .const_u64) continue;
        const k = f.constValueAt(x);
        if (arithmetic.Field.init(f, v, k, true) == null and arithmetic.Field.init(f, v, k, false) != null) return true;
    }
    return false;
}

/// Emits the tree at `v` and returns the condition under which it holds, or with `not` does not hold. With `held`, that
/// is also false wherever `held` was false before.
pub fn flags(
    a: std.mem.Allocator,
    code: *std.ArrayListUnmanaged(u32),
    f: *const Function,
    locs: []const types.Loc,
    v: u32,
    not: bool,
    held: ?Cond,
) types.CodegenError!Cond {
    if (isComparison(f.insts.items(.op)[v])) return arithmetic.integerFlags(a, code, f, .native, locs, v, not, held);
    // Any side being enough is the opposite of a whole sequence.
    if ((f.insts.items(.op)[v] == .bit_or) != not) {
        std.debug.assert(held == null);
        return (try flags(a, code, f, locs, v, !not, null)).invert();
    }
    var sides = [2]u32{ f.insts.items(.lhs)[v], f.insts.items(.rhs)[v] };
    if (!first(f, sides[0], not) and (first(f, sides[1], not) or (wide(f, sides[1]) and !wide(f, sides[0]))))
        std.mem.swap(u32, &sides[0], &sides[1]);
    return flags(a, code, f, locs, sides[1], not, try flags(a, code, f, locs, sides[0], not, held));
}
