const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const pair128 = FnLowerer.pair128;

pub fn spreadHighBit(self: *FnLowerer, value: ValueId, bits: u8) !ValueId {
    var v = value;
    var shift: u64 = 1;
    while (shift < bits) : (shift *= 2)
        v = try self.b.bitOr(v, try self.b.lsr(v, try self.b.constU64(shift)));
    return v;
}

pub fn integerLog(self: *FnLowerer, x: Val, method: typeck.IntegerLog, args: []const NodeIndex) anyerror!Val {
    const b = &self.b;
    const wide = self.tctx.isInt128(x.ty);
    const ty: TypeId = if (self.tctx.isSigned(x.ty)) typeck.TY_I128 else typeck.TY_U128;
    const value = try self.convertPrimitive(x, ty);
    const base = if (method.base) |fixed|
        try self.const128(ty, fixed)
    else
        try self.convertPrimitive(try self.lowerExprWithHint(args[0], x.ty), ty);
    const zero = try self.const128(ty, 0);
    const one = try self.const128(ty, 1);
    var valid = (try self.wideBinary(.gt, value, zero)).val;
    if (method.base == null)
        valid = try b.bitAnd(valid, (try self.wideBinary(.gt, base, one)).val);
    if (!method.checked) try self.emitBoundsCheck(valid);

    // After k divisions n = floor(x / base^k). Never divide on the None path.
    const lo = self.allocVarId();
    const hi = self.allocVarId();
    const count = self.allocVarId();
    try b.writeVar(lo, b.current_block, value.val);
    if (wide) try b.writeVar(hi, b.current_block, value.len);
    try b.writeVar(count, b.current_block, zero.val);
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const k = try b.readVar(count, head);
    const n = pair128(typeck.TY_U128, try b.readVar(lo, head), if (wide) try b.readVar(hi, head) else zero.val);
    const more = if (wide) (try self.wideBinary(.gt_eq, n, base)).val else try b.cmp(.cmp_ule, base.val, n.val);
    try b.branch(try b.bitAnd(valid, more), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    if (wide) {
        const q = try self.wideBinary(.slash, n, base);
        try b.writeVar(lo, b.current_block, q.val);
        try b.writeVar(hi, b.current_block, q.len);
    } else {
        try b.writeVar(lo, b.current_block, try b.udiv(n.val, base.val));
    }
    try b.writeVar(count, b.current_block, try b.add(k, one.val));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    if (method.checked) return self.scalarOption(typeck.TY_U32, k, valid);
    return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = k };
}

pub const IntEndian = enum { to_le, to_be, swap_bytes, reverse_bits };

pub fn swapLimb(self: *FnLowerer, value: ValueId, bits: u8, op: IntEndian) !ValueId {
    const b = &self.b;
    var v = value;
    // Bit reversal also exchanges adjacent bits, pairs and nibbles within each byte.
    const masks = [_]u64{ 0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f, 0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0xffffffff };
    const shifts = [_]u8{ 1, 2, 4, 8, 16, 32 };
    const start: usize = if (op == .reverse_bits) 0 else 3;
    for (masks[start..], shifts[start..]) |mask, shift| {
        if (shift >= bits) break;
        const m = try b.constU64(mask);
        const n = try b.constU64(shift);
        v = try b.bitOr(try b.shl(try b.bitAnd(v, m), n), try b.bitAnd(try b.lsr(v, n), m));
    }
    return v;
}

const BitCount = enum { count_ones, count_zeros, leading_zeros, leading_ones, trailing_zeros, trailing_ones };

fn countLimb(self: *FnLowerer, raw: ValueId, bits: u8, op: BitCount) !ValueId {
    const b = &self.b;
    // Mask signed narrow values too, since their high bits may be sign extended.
    const mask = try b.constU64(@as(u64, std.math.maxInt(u64)) >> @intCast(64 - bits));
    const x = try b.bitAnd(raw, mask);
    const value = switch (op) {
        .leading_ones, .trailing_ones => try b.bitXor(x, mask),
        .leading_zeros, .trailing_zeros, .count_ones, .count_zeros => x,
    };
    // Invert the filled prefix below the highest bit, or isolate the run
    // below the lowest bit. Both masks cover the whole limb for zero.
    var v = switch (op) {
        .leading_zeros, .leading_ones => try b.bitXor(mask, try self.spreadHighBit(value, bits)),
        .trailing_zeros, .trailing_ones => try b.bitAnd(try b.bitXor(value, mask), try b.sub(value, try b.constU64(1))),
        .count_ones, .count_zeros => value,
    };
    // Portable SWAR popcount for native and SFI.
    v = try b.sub(v, try b.bitAnd(try b.lsr(v, try b.constU64(1)), try b.constU64(0x5555_5555_5555_5555)));
    const pairs = try b.constU64(0x3333_3333_3333_3333);
    v = try b.add(try b.bitAnd(v, pairs), try b.bitAnd(try b.lsr(v, try b.constU64(2)), pairs));
    v = try b.bitAnd(try b.add(v, try b.lsr(v, try b.constU64(4))), try b.constU64(0x0F0F_0F0F_0F0F_0F0F));
    v = try b.lsr(try b.mul(v, try b.constU64(0x0101_0101_0101_0101)), try b.constU64(56));
    return if (op == .count_zeros) try b.sub(try b.constU64(bits), v) else v;
}

pub fn integerMethod(self: *FnLowerer, x: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const b = &self.b;
    const eq = std.mem.eql;
    const bits: u8 = @intCast(@max(@as(u32, 1), self.tctx.layoutOf(x.ty).size) * 8);
    const signed = self.tctx.isSigned(x.ty);

    if (typeck.IntegerLog.parse(name, args.len)) |method| return try self.integerLog(x, method, args);
    if (args.len == 0 and eq(u8, name, "wrapping_neg")) {
        if (x.kind == .int128) return try self.negate128(x);
        const masked = try self.maskToWidth(try b.sub(try b.constU64(0), try self.toScalar(x)), x.ty);
        return .{ .kind = .scalar, .ty = x.ty, .val = if (signed) try self.signExtendFromType(masked, x.ty) else masked };
    }
    const diff = args.len == 1 and eq(u8, name, "abs_diff");
    if (diff or (signed and args.len == 0 and eq(u8, name, "unsigned_abs"))) {
        const target: TypeId = if (!signed) x.ty else switch (x.ty) {
            typeck.TY_I8 => typeck.TY_U8,
            typeck.TY_I16 => typeck.TY_U16,
            typeck.TY_I32 => typeck.TY_U32,
            typeck.TY_I64 => typeck.TY_U64,
            typeck.TY_I128 => typeck.TY_U128,
            typeck.TY_ISIZE => typeck.TY_USIZE,
            else => return null,
        };
        if (diff) {
            const y = try self.lowerExprWithHint(args[0], x.ty);
            const less = try self.emitGenericLt(x, y);
            if (x.kind == .int128) {
                const delta = try self.wideBinary(.minus, x, y);
                return try self.convertPrimitive(try self.select128(less, try self.negate128(delta), delta), target);
            }
            const delta = try b.select(.u64, less, try b.sub(y.val, x.val), try b.sub(x.val, y.val));
            return .{ .kind = .scalar, .ty = target, .val = try self.maskToWidth(delta, target) };
        }
        const v = try self.convertPrimitive(x, typeck.TY_U128);
        const negative = try b.cmp(.cmp_lt, v.len, try b.constU64(0));
        return try self.convertPrimitive(try self.select128(negative, try self.negate128(v), v), target);
    }
    if (args.len == 0) {
        if (!signed and eq(u8, name, "next_power_of_two")) {
            const zero = try b.constU64(0);
            if (x.kind == .int128) {
                const one = try self.const128(x.ty, 1);
                const is_zero = try b.cmp(.cmp_eq, try b.bitOr(x.val, x.len), zero);
                const v = try self.wideAddSub(try self.select128(is_zero, one, x), one, true, null);
                // A set bit in the upper limb fills the entire lower limb.
                const lo = try b.select(.u64, try b.cmp(.cmp_eq, v.len, zero), try self.spreadHighBit(v.val, 64), try b.constU64(std.math.maxInt(u64)));
                const filled = pair128(x.ty, lo, try self.spreadHighBit(v.len, 64));
                return try self.wideAddSub(filled, one, false, null);
            }
            const one = try b.constU64(1);
            const value = try self.maskToWidth(try self.toScalar(x), x.ty);
            const v = try b.select(.u64, try b.cmp(.cmp_eq, value, zero), zero, try b.sub(value, one));
            const rounded = try b.add(try self.spreadHighBit(v, bits), one);
            return .{ .kind = .scalar, .ty = x.ty, .val = try self.maskToWidth(rounded, x.ty) };
        }
        if (std.meta.stringToEnum(IntEndian, name)) |op| {
            if (op == .to_le or (bits == 8 and op != .reverse_bits)) return x;
            if (x.kind == .int128) return pair128(x.ty, try self.swapLimb(x.len, 64, op), try self.swapLimb(x.val, 64, op));
            const raw = try self.swapLimb(try self.toScalar(x), bits, op);
            const masked = try self.maskToWidth(raw, x.ty);
            return Val{ .kind = .scalar, .ty = x.ty, .val = if (signed) try self.signExtendFromType(masked, x.ty) else masked };
        }
        const is_le = eq(u8, name, "to_le_bytes") or eq(u8, name, "to_ne_bytes");
        const is_be = eq(u8, name, "to_be_bytes");
        if (is_le or is_be) {
            const n_bytes = self.tctx.layoutOf(x.ty).size;
            const slot = try self.emitEntryAlloca(@max(n_bytes, 8), 8);
            if (x.kind == .int128) {
                var bi: u32 = 0;
                while (bi < 16) : (bi += 1) {
                    const logical = if (is_le) bi else 15 - bi;
                    const limb = if (logical < 8) x.val else x.len;
                    const shift_amt: u64 = @as(u64, logical & 7) * 8;
                    const shifted = if (shift_amt == 0) limb else try b.lsr(limb, try b.constU64(shift_amt));
                    try b.store8(slot, shifted, bi);
                }
            } else {
                const sv = try self.toScalar(x);
                var bi: u32 = 0;
                while (bi < n_bytes) : (bi += 1) {
                    const shift_amt: u64 = if (is_le) @as(u64, bi) * 8 else @as(u64, n_bytes - 1 - bi) * 8;
                    const shifted = if (shift_amt == 0) sv else try b.lsr(sv, try b.constU64(shift_amt));
                    try b.store8(slot, shifted, bi);
                }
            }
            const arr_ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, n_bytes);
            return .{ .kind = .agg_ptr, .ty = arr_ty, .val = slot };
        }
        if (!signed and eq(u8, name, "is_power_of_two")) {
            const zero = try b.constU64(0);
            const one = try b.constU64(1);
            const lo = if (x.kind == .int128) x.val else try self.maskToWidth(try self.toScalar(x), x.ty);
            var any = lo;
            var rest = try b.bitAnd(lo, try b.sub(lo, one));
            if (x.kind == .int128) {
                const borrow = try b.subsB(lo, one);
                rest = try b.bitOr(rest, try b.bitAnd(x.len, try b.sub(x.len, borrow)));
                any = try b.bitOr(lo, x.len);
            }
            const power = try b.bitAnd(try b.cmp(.cmp_ne, any, zero), try b.cmp(.cmp_eq, rest, zero));
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = power };
        }
        if (std.meta.stringToEnum(BitCount, name)) |op| {
            const result = if (x.kind == .int128) blk: {
                const low = try countLimb(self, x.val, 64, op);
                const high = try countLimb(self, x.len, 64, op);
                const total = try b.add(low, high);
                const first = switch (op) {
                    .count_ones, .count_zeros => break :blk total,
                    .leading_zeros, .leading_ones => high,
                    .trailing_zeros, .trailing_ones => low,
                };
                break :blk try b.select(.u64, try b.cmp(.cmp_eq, first, try b.constU64(64)), total, first);
            } else try countLimb(self, try self.toScalar(x), bits, op);
            return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = result };
        }
        return null;
    }

    if (args.len != 1) return null;
    const arg = args[0];

    if (eq(u8, name, "checked_next_multiple_of"))
        return try checkedNextMultiple(self, x, try self.lowerExprWithHint(arg, x.ty));

    if (eq(u8, name, "min") or eq(u8, name, "max")) {
        return try self.selectExtremum(x, try self.lowerExprWithHint(arg, x.ty), eq(u8, name, "min"));
    }
    if (!signed and x.kind == .int128 and eq(u8, name, "div_ceil")) {
        const rhs = try self.widen(try self.lowerExprWithHint(arg, x.ty), x.ty);
        const zero = try b.constU64(0);
        try self.emitBoundsCheck(try b.cmp(.cmp_ne, try b.bitOr(rhs.val, rhs.len), zero));
        const q = try self.wideBinary(.slash, x, rhs);
        const r = try self.wideBinary(.percent, x, rhs);
        const has_rem = try b.cmp(.cmp_ne, try b.bitOr(r.val, r.len), zero);
        const bump = try self.wideAddSub(q, try self.const128(x.ty, 1), false, null);
        return try self.select128(has_rem, bump, q);
    }
    if (x.kind != .int128) {
        if (eq(u8, name, "div_ceil")) {
            const zero = try b.constU64(0);
            const one = try b.constU64(1);
            if (signed) {
                const av = try self.signExtendFromType(try self.toScalar(x), x.ty);
                const bv = try self.signExtendFromType(try self.toScalar(try self.lowerExprWithHint(arg, x.ty)), x.ty);
                try self.emitBoundsCheck(try b.cmp(.cmp_ne, bv, zero));
                const q = try b.sdiv(av, bv);
                const r = try b.sub(av, try b.mul(q, bv));
                const has_rem = try b.cmp(.cmp_ne, r, zero);
                const same_sign = try b.cmp(.cmp_le, zero, try b.bitXor(av, bv));
                const bump = try b.bitAnd(has_rem, same_sign);
                const res = try b.add(q, try b.select(.u64, bump, one, zero));
                return .{ .kind = .scalar, .ty = x.ty, .val = try self.signExtendFromType(res, x.ty) };
            }
            const av = try self.maskToWidth(try self.toScalar(x), x.ty);
            const bv = try self.maskToWidth(try self.toScalar(try self.lowerExprWithHint(arg, x.ty)), x.ty);
            try self.emitBoundsCheck(try b.cmp(.cmp_ne, bv, zero));
            const q = try b.udiv(av, bv);
            const r = try b.urem(av, bv);
            const has_rem = try b.cmp(.cmp_ne, r, zero);
            return .{ .kind = .scalar, .ty = x.ty, .val = try b.add(q, try b.select(.u64, has_rem, one, zero)) };
        }
        if (eq(u8, name, "rotate_left") or eq(u8, name, "rotate_right")) {
            const sv = try self.maskToWidth(try self.toScalar(x), x.ty);
            const n_raw = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U32));
            const w_mask = try b.constU64(@as(u64, bits) - 1);
            const sh = try b.bitAnd(n_raw, w_mask);
            const inv = try b.bitAnd(try b.sub(try b.constU64(bits), sh), w_mask);
            const rotated = if (eq(u8, name, "rotate_left"))
                try b.bitOr(try b.shl(sv, sh), try b.lsr(sv, inv))
            else
                try b.bitOr(try b.lsr(sv, sh), try b.shl(sv, inv));
            const masked = try self.maskToWidth(rotated, x.ty);
            return .{ .kind = .scalar, .ty = x.ty, .val = if (signed) try self.signExtendFromType(masked, x.ty) else masked };
        }
        if (eq(u8, name, "wrapping_shl") or eq(u8, name, "wrapping_shr")) {
            const sv = try self.toScalar(x);
            const n_raw = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U32));
            const sh = try b.bitAnd(n_raw, try b.constU64(@as(u64, bits) - 1));
            const raw_val = if (eq(u8, name, "wrapping_shl"))
                try self.maskToWidth(try b.shl(sv, sh), x.ty)
            else if (signed)
                try b.asr(sv, sh)
            else
                try b.lsr(try self.maskToWidth(sv, x.ty), sh);
            const val = if (signed and eq(u8, name, "wrapping_shl")) try self.signExtendFromType(raw_val, x.ty) else raw_val;
            return .{ .kind = .scalar, .ty = x.ty, .val = val };
        }
        if (eq(u8, name, "overflowing_shl") or eq(u8, name, "overflowing_shr")) {
            const sv = try self.toScalar(x);
            const n_raw = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U32));
            const sh = try b.bitAnd(n_raw, try b.constU64(@as(u64, bits) - 1));
            const overflow = try b.cmp(.cmp_ule, try b.constU64(bits), n_raw);
            const raw_val = if (eq(u8, name, "overflowing_shl"))
                try self.maskToWidth(try b.shl(sv, sh), x.ty)
            else if (signed)
                try b.asr(sv, sh)
            else
                try b.lsr(try self.maskToWidth(sv, x.ty), sh);
            const val = if (signed and eq(u8, name, "overflowing_shl")) try self.signExtendFromType(raw_val, x.ty) else raw_val;
            const tup_ty = try self.tctx.internTuple(self.gpa, &.{ x.ty, typeck.TY_BOOL });
            const slot = try self.emitEntryAlloca(16, 8);
            try b.store64(slot, val, 0);
            try b.store64(slot, overflow, 8);
            return .{ .kind = .agg_ptr, .ty = tup_ty, .val = slot };
        }
        if (eq(u8, name, "checked_shl") or eq(u8, name, "checked_shr")) {
            const sv = try self.toScalar(x);
            const n_v = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U32));
            const ok = try b.cmp(.cmp_ult, n_v, try b.constU64(bits));
            const raw_val = if (eq(u8, name, "checked_shl"))
                try self.maskToWidth(try b.shl(sv, n_v), x.ty)
            else if (signed)
                try b.asr(sv, n_v)
            else
                try b.lsr(try self.maskToWidth(sv, x.ty), n_v);
            const val = if (signed and eq(u8, name, "checked_shl")) try self.signExtendFromType(raw_val, x.ty) else raw_val;
            const opt_ty = try self.tctx.internOption(self.gpa, x.ty);
            const slot = try self.emitEntryAlloca(16, 8);
            try b.store64(slot, ok, 0);
            try b.store64(slot, val, 8);
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }
        if (eq(u8, name, "checked_add_signed")) {
            const rhs_ty: TypeId = switch (x.ty) {
                typeck.TY_U8 => typeck.TY_I8,
                typeck.TY_U16 => typeck.TY_I16,
                typeck.TY_U32 => typeck.TY_I32,
                typeck.TY_USIZE => typeck.TY_ISIZE,
                else => typeck.TY_I64,
            };
            const bv = try self.signExtendFromType(try self.toScalar(try self.lowerExprWithHint(arg, rhs_ty)), rhs_ty);
            const sum = try self.wideBinary(.plus, try self.widen(x, typeck.TY_I128), try self.widen(.{ .kind = .scalar, .ty = rhs_ty, .val = bv }, typeck.TY_I128));
            const min_b = try self.const128(typeck.TY_I128, 0);
            const max_b = try self.const128(typeck.TY_I128, (@as(u128, 1) << @as(u7, @intCast(bits))) - 1);
            const ge_min = try b.cmp(.cmp_eq, (try self.wideBinary(.lt, sum, min_b)).val, try b.constU64(0));
            const le_max = try b.cmp(.cmp_eq, (try self.wideBinary(.gt, sum, max_b)).val, try b.constU64(0));
            const ok = try b.bitAnd(ge_min, le_max);
            const opt_ty = try self.tctx.internOption(self.gpa, x.ty);
            const slot = try self.emitEntryAlloca(16, 8);
            try b.store64(slot, ok, 0);
            try b.store64(slot, try self.maskToWidth(sum.val, x.ty), 8);
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }
        if (eq(u8, name, "wrapping_add") or eq(u8, name, "wrapping_sub") or eq(u8, name, "wrapping_mul")) {
            const av = try self.toScalar(x);
            const bv = try self.toScalar(try self.lowerExprWithHint(arg, x.ty));
            const raw = if (eq(u8, name, "wrapping_add"))
                try b.add(av, bv)
            else if (eq(u8, name, "wrapping_sub"))
                try b.sub(av, bv)
            else
                try b.mul(av, bv);
            const masked = try self.maskToWidth(raw, x.ty);
            return .{ .kind = .scalar, .ty = x.ty, .val = if (signed) try self.signExtendFromType(masked, x.ty) else masked };
        }
        if (eq(u8, name, "checked_add") or eq(u8, name, "checked_sub") or eq(u8, name, "checked_mul")) {
            const op_c: lexer.TokenTag = if (eq(u8, name, "checked_add")) .plus else if (eq(u8, name, "checked_sub")) .minus else .star;
            const rhs_v = try self.lowerExprWithHint(arg, x.ty);
            const wide_ty = if (!signed and op_c == .star) typeck.TY_U128 else typeck.TY_I128;
            const bound = @as(u128, 1) << (@as(u7, @intCast(bits)) - @as(u7, @intFromBool(signed)));
            const min_b = try self.const128(wide_ty, if (signed) 0 -% bound else 0);
            const max_b = try self.const128(wide_ty, bound - 1);
            const res128 = try self.wideBinary(op_c, try self.widen(x, wide_ty), try self.widen(rhs_v, wide_ty));
            const below = if (!signed and op_c == .star) try b.constU64(0) else (try self.wideBinary(.lt, res128, min_b)).val;
            const above = (try self.wideBinary(.gt, res128, max_b)).val;
            const ok = try b.cmp(.cmp_eq, try b.bitOr(below, above), try b.constU64(0));
            const val = if (signed) try self.signExtendFromType(res128.val, x.ty) else try self.maskToWidth(res128.val, x.ty);
            const opt_ty = try self.tctx.internOption(self.gpa, x.ty);
            const slot = try self.emitEntryAlloca(16, 8);
            try b.store64(slot, ok, 0);
            try b.store64(slot, val, 8);
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }
    }

    const sat = eq(u8, name, "saturating_add") or eq(u8, name, "saturating_sub") or eq(u8, name, "saturating_mul");
    const ovf = eq(u8, name, "overflowing_add") or eq(u8, name, "overflowing_sub") or eq(u8, name, "overflowing_mul");
    if (x.kind != .int128 and !sat and !ovf) return null;
    if (eq(u8, name, "pow")) return try self.pow128(x, try self.toScalar(try self.lowerExpr(arg)));
    const op: lexer.TokenTag = if (eq(u8, name, "checked_add") or eq(u8, name, "wrapping_add") or eq(u8, name, "saturating_add") or eq(u8, name, "overflowing_add"))
        .plus
    else if (eq(u8, name, "checked_sub") or eq(u8, name, "wrapping_sub") or eq(u8, name, "saturating_sub") or eq(u8, name, "overflowing_sub"))
        .minus
    else if (eq(u8, name, "checked_mul") or eq(u8, name, "wrapping_mul") or eq(u8, name, "saturating_mul") or eq(u8, name, "overflowing_mul"))
        .star
    else
        return null;
    const rhs = try self.lowerExprWithHint(arg, x.ty);
    if (x.kind != .int128) {
        const wide_ty = if (!signed and op == .star) typeck.TY_U128 else typeck.TY_I128;
        const bound = @as(u128, 1) << (@as(u7, @intCast(bits)) - @as(u7, @intFromBool(signed)));
        const min = try self.const128(wide_ty, if (signed) 0 -% bound else 0);
        const max = try self.const128(wide_ty, bound - 1);
        const res = try self.wideBinary(op, try self.widen(x, wide_ty), try self.widen(rhs, wide_ty));
        const below = if (!signed and op == .star) try b.constU64(0) else (try self.wideBinary(.lt, res, min)).val;
        const above = (try self.wideBinary(.gt, res, max)).val;
        if (ovf) {
            const wrapped = if (signed) try self.signExtendFromType(res.val, x.ty) else try self.maskToWidth(res.val, x.ty);
            return try self.tuplePair(.{ .kind = .scalar, .ty = x.ty, .val = wrapped }, .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.bitOr(below, above) });
        }
        const clamped = try b.select(.u64, below, min.val, try b.select(.u64, above, max.val, res.val));
        return Val{ .kind = .scalar, .ty = x.ty, .val = if (signed) try self.signExtendFromType(clamped, x.ty) else try self.maskToWidth(clamped, x.ty) };
    }
    const y = try self.widen(rhs, x.ty);
    if (std.mem.startsWith(u8, name, "wrapping_")) return try self.wideBinary(op, x, y);
    var carry: ValueId = undefined;
    const r = if (op == .star or signed)
        try self.wideBinary(op, x, y)
    else
        try self.wideAddSub(x, y, op == .minus, &carry);
    const z = try b.constU64(0);
    const overflow = if (op == .star) try self.mulOverflow128(x, y) else if (signed) blk: {
        const changed = try b.bitXor(x.len, r.len);
        const other = try b.bitXor(y.len, if (op == .plus) r.len else x.len);
        break :blk try b.cmp(.cmp_lt, try b.bitAnd(changed, other), z);
    } else carry;
    if (std.mem.startsWith(u8, name, "overflowing_"))
        return try self.tuplePair(r, .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = overflow });
    if (sat) {
        const neg_sign = if (op == .star) try b.bitXor(x.len, y.len) else x.len;
        const limit = if (signed) try self.select128(try b.cmp(.cmp_lt, neg_sign, z), try self.const128(x.ty, 1 << 127), try self.const128(x.ty, (1 << 127) - 1)) else try self.const128(x.ty, if (op == .plus or op == .star) std.math.maxInt(u128) else 0);
        return try self.select128(overflow, limit, r);
    }
    const option = try self.emitOptionSome(r, typeck.TY_ERROR);
    try b.store64(option.val, try b.cmp(.cmp_eq, overflow, z), 0);
    return option;
}

fn checkedNextMultiple(self: *FnLowerer, x: Val, rhs: Val) anyerror!Val {
    const b = &self.b;
    const wide = x.kind == .int128;
    const signed = self.tctx.isSigned(x.ty);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    var divisor = if (wide) try self.widen(rhs, x.ty) else rhs;
    const valid = try b.cmp(.cmp_ne, if (wide) try b.bitOr(divisor.val, divisor.len) else divisor.val, zero);
    // Substitute one before division so zero yields None without trapping.
    divisor.val = try b.select(.u64, valid, divisor.val, one);
    // A divisor of -1 always gives zero remainder, even at signed MIN.
    if (signed and !wide)
        divisor.val = try b.select(.u64, try b.cmp(.cmp_eq, divisor.val, try b.constU64(std.math.maxInt(u64))), one, divisor.val);
    const rem = if (wide) try self.wideBinaryMode(.percent, x, divisor, true) else try self.integerBinary(.percent, x.ty, x.val, divisor.val);
    const exact = try b.cmp(.cmp_eq, if (wide) try b.bitOr(rem.val, rem.len) else rem.val, zero);
    const negative = if (signed) try b.cmp(.cmp_lt, if (wide) divisor.len else divisor.val, zero) else zero;
    const opposite = if (signed) try b.cmp(.cmp_lt, try b.bitXor(if (wide) rem.len else rem.val, if (wide) divisor.len else divisor.val), zero) else zero;
    // For opposite signs, truncating division already rounds toward the desired multiple.
    const skip = try b.bitOr(exact, opposite);
    divisor.val = try b.select(.u64, skip, zero, divisor.val);
    if (wide) divisor.len = try b.select(.u64, skip, zero, divisor.len);
    const delta = if (wide) try self.wideBinary(.minus, divisor, rem) else try self.integerBinary(.minus, x.ty, divisor.val, rem.val);
    var sum = if (wide) try self.wideBinary(.plus, x, delta) else try self.integerBinary(.plus, x.ty, x.val, delta.val);
    if (!wide) sum.val = if (signed) try self.signExtendFromType(sum.val, x.ty) else try self.maskToWidth(sum.val, x.ty);
    const below = if (wide) (try self.wideBinary(.lt, sum, x)).val else try b.cmp(if (signed) .cmp_lt else .cmp_ult, sum.val, x.val);
    const above = if (!signed) zero else if (wide) (try self.wideBinary(.gt, sum, x)).val else try b.cmp(.cmp_lt, x.val, sum.val);
    const overflow = try b.select(.u64, negative, above, below);
    const option = try self.emitOptionSome(sum, typeck.TY_ERROR);
    try b.store64(option.val, try b.bitAnd(valid, try b.cmp(.cmp_eq, overflow, zero)), 0);
    return option;
}
