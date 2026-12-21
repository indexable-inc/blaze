const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;

// Both float types use binary64 registers. Only f32 memory has a
// different layout. Rebase normal exponents and scale subnormals exactly.
pub fn expandF32(self: *FnLowerer, bits: ValueId) !ValueId {
    const b = &self.b;
    const mag = try b.bitAnd(bits, try b.constU64(0x7fff_ffff));
    const sign = try b.shl(try b.bitAnd(bits, try b.constU64(0x8000_0000)), try b.constU64(32));
    const bias = try b.select(.u64, try b.cmp(.cmp_ult, mag, try b.constU64(0x7f80_0000)), try b.constU64(896 << 52), try b.constU64(1792 << 52));
    const normal = try b.add(try b.shl(mag, try b.constU64(29)), bias);
    const tiny = try b.fmul(try b.u64ToF64(mag), try b.constU64(@bitCast(@as(f64, 0x1p-149))));
    return b.bitOr(sign, try b.select(.u64, try b.cmp(.cmp_ult, mag, try b.constU64(1 << 23)), tiny, normal));
}

pub fn packF32(self: *FnLowerer, bits: ValueId) !ValueId {
    const b = &self.b;
    const mag = try b.bitAnd(bits, try b.constU64(0x7fff_ffff_ffff_ffff));
    const sign = try b.bitAnd(try b.lsr(bits, try b.constU64(32)), try b.constU64(0x8000_0000));
    // Round the discarded 29 bits to nearest, ties to even.
    const shift = try b.constU64(29);
    const odd = try b.bitAnd(try b.lsr(mag, shift), try b.constU64(1));
    const rounded = try b.add(mag, try b.add(odd, try b.constU64((1 << 28) - 1)));
    const normal = try b.lsr(try b.sub(rounded, try b.constU64(896 << 52)), shift);
    // Adding 2^-97 places the low bit of the sum at 2^-149.
    const bias = try b.constU64(@bitCast(@as(f64, 0x1p-97)));
    const tiny = try b.sub(try b.fadd(mag, bias), bias);
    const finite = try b.select(.u64, try b.cmp(.cmp_ult, mag, try b.constU64(897 << 52)), tiny, normal);
    // Invert expandF32's payload shift. A NaN with only discarded bits must stay a NaN.
    const fraction = try b.bitAnd(mag, try b.constU64(0x000f_ffff_ffff_ffff));
    const payload = try b.lsr(fraction, shift);
    const nan = try b.bitOr(try b.constU64(0x7f80_0000), try b.select(.u64, try b.cmp(.cmp_eq, payload, try b.constU64(0)), try b.constU64(0x0040_0000), payload));
    const special = try b.select(.u64, try b.cmp(.cmp_ult, try b.constU64(0x7ff0_0000_0000_0000), mag), nan, try b.constU64(0x7f80_0000));
    return b.bitOr(sign, try b.select(.u64, try b.cmp(.cmp_ult, mag, try b.constU64(1151 << 52)), finite, special));
}

pub fn floatExtrema(self: *FnLowerer, x: ValueId, y: ValueId, minimum: bool) !ValueId {
    const b = &self.b;
    const take_x = if (minimum) try b.cmp(.fcmp_lt, x, y) else try b.cmp(.fcmp_lt, y, x);
    const ordered = try b.select(.u64, take_x, x, y);
    const other = try b.select(.u64, try b.cmp(.fcmp_ne, x, x), y, ordered);
    return b.select(.u64, try b.cmp(.fcmp_ne, y, y), x, other);
}

pub const FpCategory = enum(u8) { Nan, Infinite, Zero, Subnormal, Normal };

pub fn floatBitsType(ty: TypeId) TypeId {
    return if (ty == typeck.TY_F32) typeck.TY_U32 else typeck.TY_U64;
}

pub fn floatQueryType(ty: TypeId, name: []const u8) ?TypeId {
    if (ty != typeck.TY_F32 and ty != typeck.TY_F64) return null;
    return switch (std.meta.stringToEnum(FloatMethod, name) orelse return null) {
        .classify => typeck.TY_FP_CATEGORY,
        .to_bits => floatBitsType(ty),
        .is_nan, .is_finite, .is_infinite, .is_normal, .is_subnormal => typeck.TY_BOOL,
        .abs, .sqrt, .exp, .min, .max, .clamp, .floor, .ceil, .round => null,
    };
}

pub const FloatMethod = enum { classify, to_bits, is_infinite, is_normal, is_subnormal, is_finite, is_nan, abs, sqrt, exp, min, max, clamp, floor, ceil, round };

pub fn floatMethod(self: *FnLowerer, recv: Val, ty: TypeId, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const op = std.meta.stringToEnum(FloatMethod, name) orelse return null;
    const arity: usize = switch (op) {
        .min, .max => 1,
        .clamp => 2,
        .classify, .to_bits, .is_infinite, .is_normal, .is_subnormal, .is_finite, .is_nan, .abs, .sqrt, .exp, .floor, .ceil, .round => 0,
    };
    if (args.len != arity) return null;
    var value = recv;
    while (value.ty != ty) value = try self.emitLoadTyped(value.val, 0, self.tctx.derefType(value.ty));
    const x = value.val;
    const b = &self.b;
    const result = switch (op) {
        .to_bits, .classify, .is_nan, .is_infinite, .is_finite, .is_normal, .is_subnormal => {
            // Signless IEEE encodings increase from zero through infinity, then NaNs.
            const single = ty == typeck.TY_F32;
            const bits = if (single) try self.packF32(x) else x;
            if (op == .to_bits) return Val{ .kind = .scalar, .ty = floatBitsType(ty), .val = bits };
            const mag = try b.bitAnd(bits, try b.constU64(if (single) 0x7fff_ffff else 0x7fff_ffff_ffff_ffff));
            const inf = try b.constU64(if (single) 0x7f80_0000 else 0x7ff0_0000_0000_0000);
            const min_normal = try b.constU64(if (single) 1 << 23 else 1 << 52);
            const answer = switch (op) {
                .is_nan => try b.cmp(.cmp_ult, inf, mag),
                .is_infinite => try b.cmp(.cmp_eq, mag, inf),
                .is_finite => try b.cmp(.cmp_ult, mag, inf),
                .is_normal => try b.bitAnd(try b.cmp(.cmp_ule, min_normal, mag), try b.cmp(.cmp_ult, mag, inf)),
                .is_subnormal => try b.bitAnd(try b.cmp(.cmp_ne, mag, try b.constU64(0)), try b.cmp(.cmp_ult, mag, min_normal)),
                .classify => blk: {
                    const tiny = try b.select(.u64, try b.cmp(.cmp_eq, mag, try b.constU64(0)), try b.constU64(@backingInt(FpCategory.Zero)), try b.constU64(@backingInt(FpCategory.Subnormal)));
                    const finite = try b.select(.u64, try b.cmp(.cmp_ult, mag, min_normal), tiny, try b.constU64(@backingInt(FpCategory.Normal)));
                    const special = try b.select(.u64, try b.cmp(.cmp_eq, mag, inf), try b.constU64(@backingInt(FpCategory.Infinite)), try b.constU64(@backingInt(FpCategory.Nan)));
                    break :blk try b.select(.u64, try b.cmp(.cmp_ult, mag, inf), finite, special);
                },
                else => unreachable,
            };
            return Val{ .kind = .scalar, .ty = if (op == .classify) typeck.TY_FP_CATEGORY else typeck.TY_BOOL, .val = answer };
        },
        .abs => try b.bitAnd(x, try b.constU64(0x7fff_ffff_ffff_ffff)),
        .sqrt, .exp => blk: {
            const result_value = if (op == .sqrt) try b.fsqrt(x) else try b.call(try self.helper(.f64_exp), .u64, &.{x});
            break :blk if (ty == typeck.TY_F32) try self.expandF32(try self.packF32(result_value)) else result_value;
        },
        .min, .max, .clamp => blk: {
            const y = try self.lowerExprWithHint(args[0], ty);
            const best = try self.floatExtrema(x, y.val, op == .min);
            if (op != .clamp) break :blk best;
            const hi = try self.lowerExprWithHint(args[1], ty);
            break :blk try self.floatExtrema(best, hi.val, true);
        },
        .floor, .ceil, .round => blk: {
            const sign = try b.bitAnd(x, try b.constU64(1 << 63));
            const mag = try b.bitXor(x, sign);
            const small = try b.cmp(.cmp_ult, mag, try b.constU64(@bitCast(@as(f64, 0x1p52))));
            const zero = try b.constU64(0);
            const safe = try b.select(.u64, small, mag, zero);
            const whole = try b.i64ToF64(try b.f64ToI64(safe));
            const frac = try b.fsub(safe, whole);
            const bump = if (op == .round)
                try b.cmp(.fcmp_le, try b.constU64(@bitCast(@as(f64, 0.5))), frac)
            else
                try b.bitAnd(try b.cmp(.fcmp_lt, zero, frac), try b.cmp(if (op == .floor) .cmp_ne else .cmp_eq, sign, zero));
            const up = try b.fadd(whole, try b.constU64(@bitCast(@as(f64, 1.0))));
            const signed = try b.bitOr(sign, try b.select(.u64, bump, up, whole));
            break :blk try b.select(.u64, small, signed, x);
        },
    };
    return Val{ .kind = .scalar, .ty = ty, .val = result };
}

pub fn tryIntoArray(self: *FnLowerer, recv: Val, hint: TypeId) !Val {
    const ok = if (hint < self.tctx.types.len and self.tctx.types.items(.tag)[hint] == .result_ty)
        self.tctx.types.items(.a)[hint]
    else
        hint;
    if (ok >= self.tctx.types.len) return error.UnsupportedConstruct;
    const target = self.tctx.types.items(.tag)[ok];
    const ty = switch (target) {
        .ref_imm, .ref_mut, .box_ty => self.tctx.types.items(.a)[ok],
        .array => ok,
        else => return error.UnsupportedConstruct,
    };
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .array) return error.UnsupportedConstruct;
    const boxed = target == .box_ty;
    if (boxed and (recv.kind != .slice or self.tctx.types.items(.tag)[recv.ty] != .box_ty or
        self.tctx.types.items(.b)[recv.ty] != 0 or self.tctx.types.items(.b)[ok] != 0 or
        self.tctx.types.items(.tag)[self.tctx.derefType(recv.ty)] != .slice))
        return error.UnsupportedConstruct;
    const seq = try self.coerceToByteSlice(recv);
    const elem = self.tctx.sliceElemType(seq.ty) orelse return error.UnsupportedConstruct;
    if (elem != self.tctx.types.items(.a)[ty]) return error.UnsupportedConstruct;
    const n = self.tctx.types.items(.b)[ty];
    const owned_vec = self.tctx.types.items(.tag)[recv.ty] == .vec_ty;
    if (owned_vec and target != .array) return error.UnsupportedConstruct;
    const result_ty = try self.tctx.internResult(self.gpa, ok, if (owned_vec or boxed) recv.ty else typeck.TY_I64);
    const layout = self.tctx.layoutOf(result_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const failed = try self.b.cmp(.cmp_ne, seq.len, try self.b.constU64(n));
    try self.b.store64(slot, failed, 0);
    if (owned_vec or boxed) {
        try self.emitStoreTyped(slot, 8, recv.ty, recv);
        // Both Box variants start with the same pointer. Only Err reads the length.
        if (boxed) return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
    } else {
        try self.b.store64(slot, try self.b.constU64(1), 8);
    }

    // Guard the copy so a short slice never reads past its end.
    const copy = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.branch(failed, done, copy);
    self.b.switchToBlock(copy);
    try self.b.sealBlock(copy);
    if (target != .array) {
        try self.b.store64(slot, seq.val, 8);
    } else {
        const payload = try self.b.gep(slot, try self.b.constU64(8), 1);
        try self.emitCopyBytes(payload, seq.val, self.tctx.layoutOf(ty).size);
    }
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
}

pub fn scalarOption(self: *FnLowerer, ty: TypeId, value: ValueId, valid: ValueId) !Val {
    const result = try self.emitOptionNone(try self.tctx.internOption(self.gpa, ty));
    try self.b.store64(result.val, valid, 0);
    const payload = try self.b.select(.u64, valid, value, try self.b.constU64(0));
    try self.emitStoreTyped(result.val, 8, ty, .{ .kind = .scalar, .ty = ty, .val = payload });
    return result;
}

pub const CharProperty = enum(u8) {
    is_alphabetic = 1,
    is_numeric = 2,
    is_alphanumeric = 3,
    is_lowercase = 4,
    is_uppercase = 8,
    is_whitespace = 16,
};

pub fn charProperty(self: *FnLowerer, cp: ValueId, property: CharProperty) !Val {
    const table = @import("../../char_properties.zig");
    if (self.out.char_tables == null) {
        self.out.char_tables = .{
            .pages = try self.out.module.addRodata(self.gpa, &table.pages),
            .data = try self.out.module.addRodata(self.gpa, &table.data),
        };
    }
    const offsets = self.out.char_tables.?;
    const b = &self.b;
    const pages = try b.strPtr(offsets.pages, table.pages.len);
    const data = try b.strPtr(offsets.data, table.data.len);
    // The high bits of a Unicode scalar index one of 0x1100 pages.
    const shift = try b.constU64(8);
    const page = try b.load8(try b.gep(pages, try b.lsr(cp, shift), 1), 0);
    const low = try b.bitAnd(cp, try b.constU64(255));
    const index = try b.bitOr(try b.shl(page, shift), low);
    const flags = try b.load8(try b.gep(data, index, 1), 0);
    const bits = try b.bitAnd(flags, try b.constU64(@backingInt(property)));
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_ne, bits, try b.constU64(0)) };
}

pub const AsciiMethod = enum {
    is_ascii,
    is_ascii_alphabetic,
    is_ascii_digit,
    is_ascii_octdigit,
    is_ascii_alphanumeric,
    is_ascii_hexdigit,
    is_ascii_lowercase,
    is_ascii_uppercase,
    is_ascii_whitespace,
    is_ascii_control,
    is_control,
    is_ascii_graphic,
    is_ascii_punctuation,
    to_ascii_lowercase,
    to_ascii_uppercase,
    eq_ignore_ascii_case,
};

pub fn scalarRange(self: *FnLowerer, v: ValueId, first: u32, last: u32) !ValueId {
    // Unsigned subtraction puts values below first above the range.
    const offset = try self.b.sub(v, try self.b.constU64(first));
    return self.b.cmp(.cmp_ule, offset, try self.b.constU64(last - first));
}

pub fn asciiCase(self: *FnLowerer, v: ValueId, lower: bool) !ValueId {
    const change = if (lower) try self.scalarRange(v, 'A', 'Z') else try self.scalarRange(v, 'a', 'z');
    const flipped = try self.b.bitXor(v, try self.b.constU64(0x20));
    return self.b.select(.u64, change, flipped, v);
}

pub fn asciiBuffer(self: *FnLowerer, ty: TypeId) bool {
    const base = self.tctx.derefAll(ty);
    if (base == typeck.TY_STR or self.tctx.sliceElemType(ty) == typeck.TY_U8) return true;
    if (base >= self.tctx.types.len) return false;
    const tag = self.tctx.types.items(.tag)[base];
    return tag == .string_ty or ((tag == .array or tag == .vec_ty) and !self.isDeque(base) and self.bufferElem(base) == typeck.TY_U8);
}

pub fn asciiBytes(self: *FnLowerer, source: Val, lower: bool, other: ?Val, string: bool) !Val {
    const b = &self.b;
    const src = try self.coerceToByteSlice(source);
    const hdr = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const iv = self.allocVarId();
    const equal = self.allocVarId();
    try b.writeVar(iv, b.current_block, try b.constU64(0));
    const out: ?Val = if (other == null) blk: {
        const buf = if (string) try self.newBuffer(try self.tctx.internString(self.gpa)) else try self.newVec(typeck.TY_U8);
        _ = try self.reserveVec(buf, typeck.TY_U8, src.len);
        break :blk buf;
    } else null;
    const data = if (out) |buf| try b.load64(buf.val, 0) else null;
    if (other) |rhs| {
        const same = try b.cmp(.cmp_eq, src.len, rhs.len);
        try b.writeVar(equal, b.current_block, same);
        try b.branch(same, hdr, done);
    } else try b.jump(hdr);
    b.switchToBlock(hdr);
    const i = try b.readVar(iv, hdr);
    try b.branch(try b.cmp(.cmp_ult, i, src.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const byte = try self.asciiCase(try b.load8(try b.gep(src.val, i, 1), 0), lower);
    try b.writeVar(iv, body, try b.add(i, try b.constU64(1)));
    if (other) |rhs| {
        const right = try b.load8(try b.gep(rhs.val, i, 1), 0);
        const same = try b.cmp(.cmp_eq, byte, try self.asciiCase(right, true));
        try b.writeVar(equal, body, same);
        try b.branch(same, hdr, done);
    } else {
        try b.store8(try b.gep(data.?, i, 1), byte, 0);
        try b.jump(hdr);
    }
    try b.sealBlock(hdr);
    b.switchToBlock(done);
    try b.sealBlock(done);
    if (out) |buf| {
        try b.store64(buf.val, src.len, 8);
        return buf;
    }
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.readVar(equal, done) };
}

pub fn charOrByteMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const x = try self.loadThroughRefs(recv);
    if (x.ty == typeck.TY_CHAR) {
        if (std.meta.stringToEnum(CharProperty, name)) |property| {
            if (args.len != 0) return error.UnsupportedConstruct;
            return try self.charProperty(x.val, property);
        }
        if (args.len == 0 and std.mem.eql(u8, name, "len_utf16")) {
            const bmp = try self.b.cmp(.cmp_ult, x.val, try self.b.constU64(0x10000));
            const units = try self.b.select(.u64, bmp, try self.b.constU64(1), try self.b.constU64(2));
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = units };
        }
        if (args.len == 0 and std.mem.eql(u8, name, "len_utf8")) {
            const encoded = try self.charBytes(x.val);
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = encoded.len };
        }
        if (args.len == 1 and std.mem.eql(u8, name, "encode_utf8")) {
            // Infer the element width before allocating a temporary like &mut [0; 4].
            const dst_ty = try self.mutableSliceRef(typeck.TY_SLICE_U8);
            const dst = try self.coercePair(try self.lowerExprWithHint(args[0], dst_ty), dst_ty);
            if (dst.kind != .slice or dst.ty != dst_ty) return error.UnsupportedConstruct;
            const encoded = try self.charBytes(x.val);
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ule, encoded.len, dst.len));
            const hdr = try self.b.createBlock();
            const body = try self.b.createBlock();
            const done = try self.b.createBlock();
            const iv = self.allocVarId();
            try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
            try self.b.jump(hdr);
            self.b.switchToBlock(hdr);
            const cur = try self.b.readVar(iv, hdr);
            try self.b.branch(try self.b.cmp(.cmp_ult, cur, encoded.len), body, done);
            self.b.switchToBlock(body);
            try self.b.sealBlock(body);
            const byte = try self.b.load8(try self.b.gep(encoded.val, cur, 1), 0);
            try self.b.store8(try self.b.gep(dst.val, cur, 1), byte, 0);
            try self.b.writeVar(iv, body, try self.b.add(cur, try self.b.constU64(1)));
            try self.b.jump(hdr);
            try self.b.sealBlock(hdr);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
            return .{ .kind = .slice, .ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, true), .val = dst.val, .len = encoded.len };
        }
    }
    const op = std.meta.stringToEnum(AsciiMethod, name) orelse return null;
    if (args.len != @intFromBool(op == .eq_ignore_ascii_case)) return error.UnsupportedConstruct;
    const v = x.val;
    const b = &self.b;
    const result = switch (op) {
        .is_ascii => try b.cmp(.cmp_ule, v, try b.constU64(0x7f)),
        .is_ascii_octdigit => try self.scalarRange(v, '0', '7'),
        .is_ascii_digit => try self.scalarRange(v, '0', '9'),
        .is_ascii_lowercase => try self.scalarRange(v, 'a', 'z'),
        .is_ascii_uppercase => try self.scalarRange(v, 'A', 'Z'),
        .is_ascii_alphabetic, .is_ascii_alphanumeric, .is_ascii_hexdigit => blk: {
            const folded = try b.bitOr(v, try b.constU64(0x20));
            const letter = try self.scalarRange(folded, 'a', if (op == .is_ascii_hexdigit) 'f' else 'z');
            if (op == .is_ascii_alphabetic) break :blk letter;
            break :blk try b.bitOr(letter, try self.scalarRange(v, '0', '9'));
        },
        .is_ascii_whitespace => blk: {
            // Rust excludes vertical tab (0x0b).
            const line = try b.bitOr(try self.scalarRange(v, 9, 10), try self.scalarRange(v, 12, 13));
            break :blk try b.bitOr(line, try b.cmp(.cmp_eq, v, try b.constU64(' ')));
        },
        .is_ascii_control => try b.bitOr(try b.cmp(.cmp_ule, v, try b.constU64(31)), try b.cmp(.cmp_eq, v, try b.constU64(127))),
        .is_control => blk: {
            if (x.ty != typeck.TY_CHAR) return null;
            break :blk try b.bitOr(try b.cmp(.cmp_ule, v, try b.constU64(0x1f)), try self.scalarRange(v, 0x7f, 0x9f));
        },
        .is_ascii_graphic => try self.scalarRange(v, '!', '~'),
        .is_ascii_punctuation => try b.bitOr(
            try b.bitOr(try self.scalarRange(v, '!', '/'), try self.scalarRange(v, ':', '@')),
            try b.bitOr(try self.scalarRange(v, '[', 0x60), try self.scalarRange(v, '{', '~')),
        ),
        .to_ascii_lowercase, .to_ascii_uppercase => return Val{
            .kind = .scalar,
            .ty = x.ty,
            .val = try self.asciiCase(v, op == .to_ascii_lowercase),
        },
        .eq_ignore_ascii_case => blk: {
            const other = try self.lowerExpr(args[0]);
            if (self.tctx.derefType(other.ty) != x.ty or other.ty == x.ty) return error.UnsupportedConstruct;
            const y = try self.loadThroughRefs(other);
            break :blk try b.cmp(.cmp_eq, try self.asciiCase(v, true), try self.asciiCase(y.val, true));
        },
    };
    return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = result };
}
