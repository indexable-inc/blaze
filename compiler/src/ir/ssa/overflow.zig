//! Signed arithmetic checks in the SSA emitted by the front end.
const ssa = @import("mod.zig");
const Id = ssa.ValueId;
const Op = ssa.Op;

/// What the test for an overflow asks: whether `a op b` has no signed word.
pub const Overflow = struct { op: Op, a: Id, b: Id, result: Id };

pub const Test = struct { of: Overflow, truth: bool };

/// The sign of `(a ^ r) & (b ^ r)` for addition and `(a ^ r) & (a ^ b)` for subtraction.
pub fn addSub(f: *const ssa.Function, x: ssa.Inst, lhs: ?u64, rhs: ?u64) ?Test {
    const sign = @as(u64, 1) << 63;
    // Each says that the sign of a word is set, or that it is not.
    const word_, const truth = switch (x.op) {
        .cmp_ule => if (lhs == sign) .{ x.rhs, true } else return null,
        .cmp_ult => if (rhs == sign) .{ x.lhs, false } else return null,
        .cmp_lt => if (rhs == 0) .{ x.lhs, true } else return null,
        .cmp_le => if (lhs == 0) .{ x.rhs, false } else return null,
        else => return null,
    };
    const both = made(f, word_, .bit_and) orelse return null;
    const l = made(f, both.lhs, .bit_xor) orelse return null;
    const r = made(f, both.rhs, .bit_xor) orelse return null;
    for ([_][2]Id{ .{ l.lhs, l.rhs }, .{ l.rhs, l.lhs }, .{ r.lhs, r.rhs }, .{ r.rhs, r.lhs } }, 0..) |pair, k| {
        const other = if (k < 2) r else l;
        const a = pair[1];
        if (made(f, pair[0], .add)) |sum| {
            const b = if (sum.lhs == a) sum.rhs else if (sum.rhs == a) sum.lhs else continue;
            if (pairs(other, pair[0], b)) return .{ .of = .{ .op = .add, .a = a, .b = b, .result = pair[0] }, .truth = truth };
        } else if (made(f, pair[0], .sub)) |rest| {
            if (rest.lhs == a and pairs(other, a, rest.rhs)) return .{ .of = .{ .op = .sub, .a = a, .b = rest.rhs, .result = pair[0] }, .truth = truth };
        }
    }
    return null;
}

pub fn pairs(x: ssa.Inst, a: Id, b: Id) bool {
    return x.lhs == a and x.rhs == b or x.lhs == b and x.rhs == a;
}

pub fn made(f: *const ssa.Function, id: Id, op: Op) ?ssa.Inst {
    if (id >= f.insts.len or f.insts.items(.op)[id] != op) return null;
    const x = f.insts.get(id);
    return if (x.ty == .u64) x else null;
}

/// A complete five-row signed check in order, from the arithmetic through its comparison.
/// A consumer can replace the whole group only when the intermediate results stay inside.
pub fn group(f: *const ssa.Function, first: Id, last: Id) ?bool {
    if (last - first != 4) return null;
    const ops = f.insts.items(.op);
    if (ops[first] != .add and ops[first] != .sub) return null;
    if (ops[first + 1] != .bit_xor or ops[first + 2] != .bit_xor or ops[first + 3] != .bit_and) return null;
    if (!pairs(f.insts.get(first + 3), first + 1, first + 2)) return null;
    const cmp = f.insts.get(last);
    if (cmp.lhs != first + 3 and cmp.rhs != first + 3) return null;
    const check = addSub(f, cmp, literal(f, cmp.lhs), literal(f, cmp.rhs)) orelse return null;
    return if (check.of.result == first) check.truth else null;
}

fn literal(f: *const ssa.Function, id: Id) ?u64 {
    return if (id < f.insts.len and f.insts.items(.op)[id] == .const_u64) f.constValueAt(id) else null;
}
