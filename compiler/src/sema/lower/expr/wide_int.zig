const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const typeck = root.typeck;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;

pub fn pair128(ty: TypeId, lo: ValueId, hi: ValueId) Val {
    return .{ .kind = .int128, .ty = ty, .val = lo, .len = hi };
}

pub fn const128(self: *FnLowerer, ty: TypeId, bits: u128) !Val {
    return pair128(ty, try self.b.constU64(@truncate(bits)), try self.b.constU64(@truncate(bits >> 64)));
}

pub fn widen(self: *FnLowerer, v: Val, ty: TypeId) !Val {
    if (v.kind == .int128) return pair128(ty, v.val, v.len);
    const lo = try self.toScalar(v);
    const hi = if (self.tctx.isSigned(v.ty)) try self.b.asr(lo, try self.b.constU64(63)) else try self.b.constU64(0);
    return pair128(ty, lo, hi);
}

pub fn select128(self: *FnLowerer, cond: ValueId, x: Val, y: Val) !Val {
    return pair128(x.ty, try self.b.select(.u64, cond, x.val, y.val), try self.b.select(.u64, cond, x.len, y.len));
}

pub fn negate128(self: *FnLowerer, x: Val) !Val {
    const b = &self.b;
    const z = try b.constU64(0);
    return pair128(x.ty, try b.sub(z, x.val), try b.sub(try b.sub(z, x.len), try b.subsB(z, x.val)));
}

pub fn wideAddSub(self: *FnLowerer, x: Val, y: Val, sub: bool, overflow: ?*ValueId) !Val {
    const b = &self.b;
    const lo = if (sub) try b.sub(x.val, y.val) else try b.add(x.val, y.val);
    const carry = if (sub) try b.subsB(x.val, y.val) else try b.addsC(x.val, y.val);
    const upper = if (sub) try b.sub(x.len, y.len) else try b.add(x.len, y.len);
    const hi = if (sub) try b.sub(upper, carry) else try b.add(upper, carry);
    if (overflow) |out| {
        const first = if (sub) try b.subsB(x.len, y.len) else try b.addsC(x.len, y.len);
        const second = if (sub) try b.subsB(upper, carry) else try b.addsC(upper, carry);
        out.* = try b.bitOr(first, second);
    }
    return pair128(x.ty, lo, hi);
}

pub fn wideBinary(self: *FnLowerer, op: lexer.TokenTag, lhs: Val, rhs: Val) anyerror!Val {
    return self.wideBinaryMode(op, lhs, rhs, false);
}

pub fn wideBinaryMode(self: *FnLowerer, op: lexer.TokenTag, lhs: Val, rhs: Val, wrapping: bool) anyerror!Val {
    const b = &self.b;
    const ty = if (lhs.kind == .int128) lhs.ty else rhs.ty;
    const signed = ty == typeck.TY_I128;
    const x = try self.widen(lhs, ty);
    const y = try self.widen(rhs, ty);
    switch (op) {
        .plus, .plus_eq => return self.wideAddSub(x, y, false, null),
        .minus, .minus_eq => return self.wideAddSub(x, y, true, null),
        .star, .star_eq => {
            const cross = try b.add(try b.mul(x.len, y.val), try b.mul(x.val, y.len));
            return pair128(ty, try b.mul(x.val, y.val), try b.add(cross, try b.umulh(x.val, y.val)));
        },
        .amp, .amp_eq => return pair128(ty, try b.bitAnd(x.val, y.val), try b.bitAnd(x.len, y.len)),
        .pipe, .pipe_eq => return pair128(ty, try b.bitOr(x.val, y.val), try b.bitOr(x.len, y.len)),
        .caret, .caret_eq => return pair128(ty, try b.bitXor(x.val, y.val), try b.bitXor(x.len, y.len)),
        .shl, .shl_eq, .shr, .shr_eq => {
            const z = try b.constU64(0);
            const mask = try b.constU64(63);
            const n = try b.bitAnd(y.val, mask);
            const large = try b.bitAnd(y.val, try b.constU64(64));
            // Both select arms execute. Keep every limb shift in 0..63,
            // then discard the cross-limb carry when n == 0 (shift 0 or 64).
            const back = try b.bitAnd(try b.sub(z, n), mask);
            if (op == .shl or op == .shl_eq) {
                const low = try b.shl(x.val, n);
                const carry = try b.select(.u64, n, try b.lsr(x.val, back), z);
                return pair128(ty, try b.select(.u64, large, z, low), try b.select(.u64, large, low, try b.bitOr(try b.shl(x.len, n), carry)));
            }
            const high = if (signed) try b.asr(x.len, n) else try b.lsr(x.len, n);
            const fill = if (signed) try b.asr(x.len, try b.constU64(63)) else z;
            const carry = try b.select(.u64, n, try b.shl(x.len, back), z);
            return pair128(ty, try b.select(.u64, large, high, try b.bitOr(try b.lsr(x.val, n), carry)), try b.select(.u64, large, fill, high));
        },
        .slash, .slash_eq, .percent, .percent_eq => {
            const z = try b.constU64(0);
            try self.emitBoundsCheck(try b.cmp(.cmp_ne, try b.bitOr(y.val, y.len), z));
            const rem = op == .percent or op == .percent_eq;
            const nx = if (signed) try b.cmp(.cmp_lt, x.len, z) else z;
            const ny = if (signed) try b.cmp(.cmp_lt, y.len, z) else z;
            if (signed and !wrapping) {
                const min = try self.emitGenericEq(x, try self.const128(ty, 1 << 127));
                const neg_one = try self.emitGenericEq(y, try self.const128(ty, std.math.maxInt(u128)));
                try self.emitBoundsCheck(try b.cmp(.cmp_eq, try b.bitAnd(min, neg_one), z));
            }
            const a = if (signed) try self.select128(nx, try self.negate128(x), x) else x;
            const d = if (signed) try self.select128(ny, try self.negate128(y), y) else y;
            const slot = try self.emitEntryAlloca(32, 8);
            _ = try b.call(try self.helper(.udiv128), .void, &.{ slot, a.val, a.len, d.val, d.len });
            const result = try self.emitLoadTyped(slot, if (rem) 16 else 0, ty);
            if (!signed) return result;
            return self.select128(if (rem) nx else try b.bitXor(nx, ny), try self.negate128(result), result);
        },
        .eq_eq, .bang_eq, .lt, .gt, .lt_eq, .gt_eq => {
            const swap = op == .gt or op == .gt_eq;
            const a = if (swap) y else x;
            const d = if (swap) x else y;
            const same = try b.cmp(.cmp_eq, a.len, d.len);
            const result = if (op == .eq_eq or op == .bang_eq)
                try b.bitAnd(same, try b.cmp(.cmp_eq, a.val, d.val))
            else
                try b.select(.u64, same, try b.cmp(if (op == .gt_eq or op == .lt_eq) .cmp_ule else .cmp_ult, a.val, d.val), try b.cmp(if (signed) .cmp_lt else .cmp_ult, a.len, d.len));
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (op == .bang_eq) try b.cmp(.cmp_eq, result, try b.constU64(0)) else result };
        },
        else => return error.UnsupportedConstruct,
    }
}

pub fn pow128(self: *FnLowerer, base: Val, exponent: ValueId) !Val {
    const b = &self.b;
    const acc = try self.emitEntryAlloca(16, 8);
    const factor = try self.emitEntryAlloca(16, 8);
    const one = try self.const128(base.ty, 1);
    try self.emitStoreTyped(acc, 0, base.ty, one);
    try self.emitStoreTyped(factor, 0, base.ty, base);
    const exp = self.allocVarId();
    try b.writeVar(exp, b.current_block, exponent);
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const n = try b.readVar(exp, head);
    try b.branch(try b.cmp(.cmp_ne, n, one.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const x = try self.emitLoadTyped(factor, 0, base.ty);
    const r = try self.emitLoadTyped(acc, 0, base.ty);
    const product = try self.wideBinary(.star, r, x);
    try self.emitStoreTyped(acc, 0, base.ty, try self.select128(try b.bitAnd(n, one.val), product, r));
    try self.emitStoreTyped(factor, 0, base.ty, try self.wideBinary(.star, x, x));
    try b.writeVar(exp, body, try b.lsr(n, one.val));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return self.emitLoadTyped(acc, 0, base.ty);
}

// For |x|*|y|, any nonzero term above limb 1 or carry out of
// limb 1 exceeds u128. Signed products must also fit their sign's limit.
pub fn mulOverflow128(self: *FnLowerer, x: Val, y: Val) !ValueId {
    const b = &self.b;
    const z = try b.constU64(0);
    const signed = x.ty == typeck.TY_I128;
    const nx = try b.cmp(.cmp_lt, x.len, z);
    const ny = try b.cmp(.cmp_lt, y.len, z);
    const a = if (signed) try self.select128(nx, try self.negate128(x), x) else x;
    const d = if (signed) try self.select128(ny, try self.negate128(y), y) else y;
    const h = try b.umulh(a.val, d.val);
    const p = try b.mul(a.len, d.val);
    const q = try b.mul(a.val, d.len);
    const hp = try b.add(h, p);
    var overflow = try b.bitAnd(try b.cmp(.cmp_ne, a.len, z), try b.cmp(.cmp_ne, d.len, z));
    overflow = try b.bitOr(overflow, try b.bitOr(try b.umulh(a.len, d.val), try b.umulh(a.val, d.len)));
    overflow = try b.bitOr(overflow, try b.bitOr(try b.addsC(h, p), try b.addsC(hp, q)));
    if (signed) {
        const mag = pair128(typeck.TY_U128, try b.mul(a.val, d.val), try b.add(hp, q));
        const limit = try self.select128(try b.bitXor(nx, ny), try self.const128(mag.ty, 1 << 127), try self.const128(mag.ty, (1 << 127) - 1));
        overflow = try b.bitOr(overflow, (try self.wideBinary(.gt, mag, limit)).val);
    }
    return try b.cmp(.cmp_ne, overflow, z);
}
