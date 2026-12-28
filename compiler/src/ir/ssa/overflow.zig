//! Signed arithmetic checks in the SSA emitted by the front end.
const std = @import("std");
const ssa = @import("mod.zig");
const Id = ssa.ValueId;
const Op = ssa.Op;

/// What the test for an overflow asks: whether `a op b` has no signed word.
pub const Overflow = struct { op: Op, a: Id, b: Id, result: Id };

pub const word_sign = @as(u64, 1) << 63;
pub const Test = struct { of: Overflow, truth: bool, sign: u64 = word_sign };

/// A low mask leaves the sign being tested and all the bits below it alone. This holds
/// through addition and subtraction too, even if only their operands were narrowed.
fn beforeMask(f: *const ssa.Function, id: Id, mask: u64) Id {
    if (mask == std.math.maxInt(u64)) return id;
    const x = made(f, id, .bit_and) orelse return id;
    if (literal(f, x.rhs) == mask) return x.lhs;
    if (literal(f, x.lhs) == mask) return x.rhs;
    return id;
}

fn operands(f: *const ssa.Function, id: Id, op: Op, mask: u64) ?ssa.Inst {
    var x = made(f, id, op) orelse return null;
    x.lhs = beforeMask(f, x.lhs, mask);
    x.rhs = beforeMask(f, x.rhs, mask);
    return x;
}

/// The sign of `(a ^ r) & (b ^ r)` for addition and `(a ^ r) & (a ^ b)` for subtraction.
/// A comparison sees all bits above the sign too. Only accept a narrow sign
/// when the caller has proved a ceiling on the words compared (or masked to the sign bit).
pub fn addSub(f: *const ssa.Function, x: ssa.Inst, lhs: ?u64, rhs: ?u64, ceiling: u64) ?Test {
    const word_, const truth, const sign, const masked = switch (x.op) {
        .cmp_ule => .{ x.rhs, true, lhs orelse return null, false },
        .cmp_ult => .{ x.lhs, false, rhs orelse return null, false },
        .cmp_lt => if (rhs == 0) .{ x.lhs, true, word_sign, false } else return null,
        .cmp_le => if (lhs == 0) .{ x.rhs, false, word_sign, false } else return null,
        .cmp_eq, .cmp_ne => blk: {
            const bit_id = if (rhs == 0) x.lhs else if (lhs == 0) x.rhs else return null;
            const masked_bit = made(f, bit_id, .bit_and) orelse return null;
            const src, const bit = if (literal(f, masked_bit.rhs)) |c|
                .{ masked_bit.lhs, c }
            else if (literal(f, masked_bit.lhs)) |c|
                .{ masked_bit.rhs, c }
            else
                return null;
            break :blk .{ src, x.op == .cmp_ne, bit, true };
        },
        else => return null,
    };
    if (sign == 0 or !std.math.isPowerOfTwo(sign)) return null;
    const mask = sign | (sign - 1);
    if (!masked and ceiling > mask) return null;
    const both = made(f, word_, .bit_and) orelse return null;
    const l = operands(f, both.lhs, .bit_xor, mask) orelse return null;
    const r = operands(f, both.rhs, .bit_xor, mask) orelse return null;
    for ([_][2]Id{ .{ l.lhs, l.rhs }, .{ l.rhs, l.lhs }, .{ r.lhs, r.rhs }, .{ r.rhs, r.lhs } }, 0..) |pair, k| {
        const other = if (k < 2) r else l;
        const a = pair[1];
        if (operands(f, pair[0], .add, mask)) |sum| {
            const b = if (sum.lhs == a) sum.rhs else if (sum.rhs == a) sum.lhs else continue;
            if (pairs(other, pair[0], b)) {
                return .{ .of = .{ .op = .add, .a = a, .b = b, .result = pair[0] }, .truth = truth, .sign = sign };
            }
        } else if (operands(f, pair[0], .sub, mask)) |rest| {
            if (rest.lhs == a and pairs(other, a, rest.rhs)) {
                return .{
                    .of = .{ .op = .sub, .a = a, .b = rest.rhs, .result = pair[0] },
                    .truth = truth,
                    .sign = sign,
                };
            }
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

pub const Group = struct {
    truth: bool,
    value: Id,
    narrow32: bool,
    a: Id,
    b: Id,
    is_sub: bool,
};

pub const MulGroup = struct {
    signed: bool,
    truth: bool,
    value: ?Id,
    a: Id,
    b: Id,
};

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
    // The hardware flag describes only the whole word.
    const check = addSub(f, cmp, literal(f, cmp.lhs), literal(f, cmp.rhs), std.math.maxInt(u64)) orelse return null;
    return if (check.of.result == first) check.truth else null;
}

/// A 32-bit masked signed add/sub check in order (`add/sub`, `& 0xffff_ffff`, `xor`, `xor`, `and`, `cmp` against
/// `0x8000_0000`, or with an extra `& 0x8000_0000` before `cmp_eq`/`cmp_ne` zero).
/// Caller must verify upper 32 bits of the XOR operands cannot pollute `cmp_ule`/`cmp_ult`.
pub fn group32(f: *const ssa.Function, first: Id, last: Id) ?Group {
    const span = last - first;
    if (span != 5 and span != 6) return null;
    const ops = f.insts.items(.op);
    if (ops[first] != .add and ops[first] != .sub) return null;
    const raw = made(f, first, ops[first]) orelse return null;
    const mask_inst = made(f, first + 1, .bit_and) orelse return null;
    const masked_ok = (mask_inst.lhs == first and literal(f, mask_inst.rhs) == 0xffff_ffff) or
        (mask_inst.rhs == first and literal(f, mask_inst.lhs) == 0xffff_ffff);
    if (!masked_ok) return null;
    if (ops[first + 2] != .bit_xor or ops[first + 3] != .bit_xor or ops[first + 4] != .bit_and) return null;
    if (!pairs(f.insts.get(first + 4), first + 2, first + 3)) return null;
    // The XORs must use the exact operands of `first` (not a separate masked copy) so the
    // hardware 32-bit `add`/`sub` reads every non-constant operand of the group and checks
    // the same high-bit properties as the original comparison.
    const x1 = f.insts.get(first + 2);
    const x2 = f.insts.get(first + 3);
    const val = first + 1;
    const exact = if (ops[first] == .add)
        (samePair(f, x1, raw.lhs, val) and samePair(f, x2, raw.rhs, val)) or
            (samePair(f, x1, raw.rhs, val) and samePair(f, x2, raw.lhs, val))
    else
        (samePair(f, x1, raw.lhs, val) and samePair(f, x2, raw.lhs, raw.rhs)) or
            (samePair(f, x1, raw.lhs, raw.rhs) and samePair(f, x2, raw.lhs, val));
    if (!exact) return null;
    const cmp = f.insts.get(last);
    if (span == 5) {
        if (cmp.lhs != first + 4 and cmp.rhs != first + 4) return null;
    } else {
        if (ops[first + 5] != .bit_and) return null;
        const bit_mask = f.insts.get(first + 5);
        if (bit_mask.lhs != first + 4 and bit_mask.rhs != first + 4) return null;
        if (cmp.lhs != first + 5 and cmp.rhs != first + 5) return null;
    }
    const check = addSub(f, cmp, literal(f, cmp.lhs), literal(f, cmp.rhs), 0xffff_ffff) orelse return null;
    if (check.sign != 0x8000_0000 or check.of.result != first) return null;
    return .{
        .truth = check.truth,
        .value = first + 1,
        .narrow32 = true,
        .a = raw.lhs,
        .b = raw.rhs,
        .is_sub = ops[first] == .sub,
    };
}

/// An unsigned add/sub carry or borrow check in order:
/// - 64-bit (2 rows): `add/sub` followed by `cmp_ult`/`cmp_ule`/`adds_c`/`subs_b`
/// - 32-bit (3 rows): `add/sub`, `& 0xffff_ffff`, followed by `cmp_ult`/`cmp_ule`
pub fn unsignedAddSub(f: *const ssa.Function, first: Id, last: Id) ?Group {
    const span = last - first;
    if (span != 1 and span != 2) return null;
    const ops = f.insts.items(.op);
    if (ops[first] != .add and ops[first] != .sub) return null;
    const arith = made(f, first, ops[first]) orelse return null;
    const is_sub = ops[first] == .sub;
    var val_id = first;
    if (span == 2) {
        const mask_inst = made(f, first + 1, .bit_and) orelse return null;
        const masked_ok = (mask_inst.lhs == first and literal(f, mask_inst.rhs) == 0xffff_ffff) or
            (mask_inst.rhs == first and literal(f, mask_inst.lhs) == 0xffff_ffff);
        if (!masked_ok) return null;
        val_id = first + 1;
    }
    const cmp = f.insts.get(last);
    if (cmp.ty != .u64 and cmp.ty != .i1) return null;
    const truth: bool = if (!is_sub) switch (cmp.op) {
        .cmp_ult => if (cmp.lhs == val_id and (cmp.rhs == arith.lhs or cmp.rhs == arith.rhs)) true else return null,
        .cmp_ule => if (cmp.rhs == val_id and (cmp.lhs == arith.lhs or cmp.lhs == arith.rhs)) false else return null,
        .adds_c => if (span == 1 and pairs(cmp, arith.lhs, arith.rhs)) true else return null,
        else => return null,
    } else switch (cmp.op) {
        .cmp_ult => if ((cmp.lhs == arith.lhs and cmp.rhs == arith.rhs) or
            (cmp.lhs == arith.lhs and cmp.rhs == val_id)) true else return null,
        .cmp_ule => if ((cmp.lhs == arith.rhs and cmp.rhs == arith.lhs) or
            (cmp.lhs == val_id and cmp.rhs == arith.lhs)) false else return null,
        .subs_b => if (span == 1 and cmp.lhs == arith.lhs and cmp.rhs == arith.rhs) true else return null,
        else => return null,
    };
    return .{
        .truth = truth,
        .value = val_id,
        .narrow32 = span == 2,
        .a = arith.lhs,
        .b = arith.rhs,
        .is_sub = is_sub,
    };
}

/// A 64-bit unsigned or signed checked multiply group in order:
/// - Unsigned standalone (2 rows): `umulh(a, b)`, `cmp_ne/cmp_eq(hi, 0)`
/// - Unsigned fused (3 rows): `mul(a, b)` + `umulh(a, b)` (either order), `cmp_ne/cmp_eq(hi, 0)`
/// - Signed fused (4 rows): `mul(a, b)`, `smulh(a, b)` + `asr(v, 63)` (either order), `cmp_ne/cmp_eq(hi, sign)`
pub fn mulGroup(f: *const ssa.Function, first: Id, last: Id) ?MulGroup {
    const span = last - first;
    if (span < 1 or span > 3) return null;
    const cmp = f.insts.get(last);
    if ((cmp.op != .cmp_ne and cmp.op != .cmp_eq) or (cmp.ty != .u64 and cmp.ty != .i1)) return null;
    const truth = cmp.op == .cmp_ne;
    if (span == 1) {
        const hi = made(f, first, .umulh) orelse return null;
        const ok = (cmp.lhs == first and literal(f, cmp.rhs) == 0) or
            (cmp.rhs == first and literal(f, cmp.lhs) == 0);
        if (!ok) return null;
        return .{ .signed = false, .truth = truth, .value = null, .a = hi.lhs, .b = hi.rhs };
    }
    if (span == 2) {
        const ops = f.insts.items(.op);
        const mul_id, const hi_id = if (ops[first] == .mul and ops[first + 1] == .umulh)
            .{ first, first + 1 }
        else if (ops[first] == .umulh and ops[first + 1] == .mul)
            .{ first + 1, first }
        else
            return null;
        const prod = made(f, mul_id, .mul) orelse return null;
        const hi = made(f, hi_id, .umulh) orelse return null;
        if (!pairs(hi, prod.lhs, prod.rhs)) return null;
        const ok = (cmp.lhs == hi_id and literal(f, cmp.rhs) == 0) or
            (cmp.rhs == hi_id and literal(f, cmp.lhs) == 0);
        if (!ok) return null;
        return .{ .signed = false, .truth = truth, .value = mul_id, .a = prod.lhs, .b = prod.rhs };
    }
    // span == 3: signed 64-bit multiply overflow (`mul`, `smulh` + `asr(v, 63)`, `cmp_ne`/`cmp_eq`).
    const prod = made(f, first, .mul) orelse return null;
    const ops = f.insts.items(.op);
    const hi_id, const sign_id = if (ops[first + 1] == .smulh and ops[first + 2] == .asr)
        .{ first + 1, first + 2 }
    else if (ops[first + 1] == .asr and ops[first + 2] == .smulh)
        .{ first + 2, first + 1 }
    else
        return null;
    const hi = made(f, hi_id, .smulh) orelse return null;
    const sign = made(f, sign_id, .asr) orelse return null;
    if (!pairs(hi, prod.lhs, prod.rhs)) return null;
    if (sign.lhs != first or literal(f, sign.rhs) != 63) return null;
    if (!pairs(cmp, hi_id, sign_id)) return null;
    return .{ .signed = true, .truth = truth, .value = first, .a = prod.lhs, .b = prod.rhs };
}

fn sameOperand(f: *const ssa.Function, a: Id, b: Id) bool {
    if (a == b) return true;
    const ca = literal(f, a) orelse return false;
    return ca == (literal(f, b) orelse return false);
}

fn samePair(f: *const ssa.Function, x: ssa.Inst, a: Id, b: Id) bool {
    return (sameOperand(f, x.lhs, a) and sameOperand(f, x.rhs, b)) or
        (sameOperand(f, x.lhs, b) and sameOperand(f, x.rhs, a));
}

fn literal(f: *const ssa.Function, id: Id) ?u64 {
    return if (id < f.insts.len and f.insts.items(.op)[id] == .const_u64) f.constValueAt(id) else null;
}
