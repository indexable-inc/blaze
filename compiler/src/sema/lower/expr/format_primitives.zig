const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const FnId = root.FnId;
const Val = root.Val;
const ensureMonoFn = root.ensureMonoFn;
const ensureValidateUtf8Fn = root.ensureValidateUtf8Fn;
const FnLowerer = root.FnLowerer;
const FormatLoop = @import("format.zig").FormatLoop;

pub fn formatOk(self: *FnLowerer) !Val {
    const result_ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, typeck.TY_I64);
    // A later failed write sets the tag. fmt::Error has a zero i64 payload.
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = try self.zeroedSlot(result_ty) };
}

pub fn literalBytes(self: *FnLowerer, bytes: []const u8, ty: TypeId) !Val {
    const off = try self.out.module.addRodata(self.gpa, bytes);
    return .{
        .kind = .slice,
        .ty = ty,
        .val = try self.b.strPtr(off, @intCast(bytes.len)),
        .len = try self.b.constU64(bytes.len),
    };
}

pub fn formatLiteral(self: *FnLowerer, dest: Val, bytes: []const u8) !void {
    if (bytes.len != 0) try self.extendVec(dest, try self.literalBytes(bytes, typeck.TY_SLICE_U8));
}

pub fn formatInteger(self: *FnLowerer, dest: Val, value: Val, spec: []const u8) !void {
    const suffix = if (spec.len == 0) 0 else spec[spec.len - 1];
    const hex = suffix == 'x' or suffix == 'X';
    const alt = hex and spec.len >= 2 and spec[0] == '#';
    const hex_width_str = if (alt) spec[1 .. spec.len - 1] else if (hex) spec[0 .. spec.len - 1] else "";
    const decimal_pad = spec.len > 1 and spec[0] == '0' and !hex;
    if (!hex and !decimal_pad and spec.len != 0 and !std.mem.eql(u8, spec, "?")) return error.UnsupportedConstruct;
    const width = if (hex and hex_width_str.len > 0)
        try std.fmt.parseInt(u16, hex_width_str, 10)
    else if (decimal_pad)
        try std.fmt.parseInt(u16, spec[1..], 10)
    else
        1;
    if (alt) try self.formatLiteral(dest, if (suffix == 'X') "0X" else "0x");
    const b = &self.b;
    const zero = try b.constU64(0);
    const radix = try b.constU64(if (hex) 16 else 10);
    const wide = value.kind == .int128;
    var initial_hi = value.len;
    var initial = value.val;
    const bits = self.tctx.layoutOf(value.ty).size * 8;
    if (hex and bits < 64) {
        initial = try b.bitAnd(initial, try b.constU64((@as(u64, 1) << @intCast(bits)) - 1));
    } else if (!hex and self.tctx.isSigned(value.ty)) {
        const neg = try b.cmp(.cmp_lt, if (wide) initial_hi else initial, zero);
        if (wide) {
            const magnitude = try self.select128(neg, try self.negate128(value), value);
            initial = magnitude.val;
            initial_hi = magnitude.len;
        } else {
            initial = try b.select(.u64, neg, try b.sub(zero, initial), initial);
        }
        const sign = try self.emitEntryAlloca(1, 1);
        try b.store8(sign, try b.constU64('-'), 0);
        try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = sign, .len = neg });
    }

    // Generate digits backwards so the entire result needs one append.
    const capacity = @max(width, 39);
    const buf = try self.emitEntryAlloca(capacity, 1);
    const end = try b.add(buf, try b.constU64(capacity));
    const lo = self.allocVarId();
    const hi = self.allocVarId();
    const cursor = self.allocVarId();
    try b.writeVar(lo, b.current_block, initial);
    if (wide) try b.writeVar(hi, b.current_block, initial_hi);
    try b.writeVar(cursor, b.current_block, end);
    const loop = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(loop);
    b.switchToBlock(loop);
    const n = try b.readVar(lo, loop);
    const ptr = try b.sub(try b.readVar(cursor, loop), try b.constU64(1));
    var next: ValueId = undefined;
    var remaining: ValueId = undefined;
    var digit: ValueId = undefined;
    if (wide) {
        // Divide high to low. A remainder below 16 plus the next
        // 32-bit limb always fits in a single machine word.
        const upper = try b.readVar(hi, loop);
        const rest = try b.udiv(upper, radix);
        const shift = try b.constU64(32);
        const carry = try b.sub(upper, try b.mul(rest, radix));
        const middle = try b.bitOr(try b.shl(carry, shift), try b.lsr(n, shift));
        const q = try b.udiv(middle, radix);
        const low = try b.bitOr(try b.shl(try b.sub(middle, try b.mul(q, radix)), shift), try b.bitAnd(n, try b.constU64(0xffff_ffff)));
        const tail = try b.udiv(low, radix);
        digit = try b.sub(low, try b.mul(tail, radix));
        next = try b.bitOr(try b.shl(q, shift), tail);
        try b.writeVar(hi, loop, rest);
        remaining = try b.bitOr(next, rest);
    } else {
        next = try b.udiv(n, radix);
        digit = try b.sub(n, try b.mul(next, radix));
        remaining = next;
    }
    const letter = try b.constU64(if (suffix == 'X') 'A' - 10 else 'a' - 10);
    const base = try b.select(.u64, try b.cmp(.cmp_ult, digit, try b.constU64(10)), try b.constU64('0'), letter);
    try b.store8(ptr, try b.add(base, digit), 0);
    try b.writeVar(lo, loop, next);
    try b.writeVar(cursor, loop, ptr);
    const len = try b.sub(end, ptr);
    const pad = try b.cmp(.cmp_ult, len, try b.constU64(width));
    try b.branch(try b.bitOr(pad, try b.cmp(.cmp_ne, remaining, zero)), loop, done);
    try b.sealBlock(loop);
    b.switchToBlock(done);
    try b.sealBlock(done);
    try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = len });
}

pub fn isBoxedError(self: *FnLowerer, ty: TypeId) bool {
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .box_ty) return false;
    const trait_sym = self.tctx.dynTraitSym(self.tctx.derefType(ty)) orelse return false;
    return std.mem.eql(u8, self.ws.interner.get(trait_sym), "Error");
}

// A message converted to Box<dyn Error> owns its bytes independently
// of the source frame. Keep the String header on the heap as well.
pub fn boxErrorMessage(self: *FnLowerer, ty: TypeId, source: Val) anyerror!Val {
    const string_ty = try self.tctx.internAnyhowError(self.gpa, self.ws);
    const message = try self.eraseError(source, string_ty);
    const size = self.tctx.layoutOf(string_ty).size;
    const ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(size)});
    try self.emitStoreTyped(ptr, 0, string_ty, message);
    return .{ .kind = .dyn_obj, .ty = ty, .val = ptr, .len = try self.b.load64(ptr, 16) };
}

pub fn formatMethod(self: *FnLowerer, ty: TypeId, trait_name: []const u8) anyerror!FnId {
    const owner = self.tctx.structNameSym(ty) orelse return error.UnknownFunction;
    const trait_sym = self.ws.interner.lookup(trait_name) orelse return error.UnknownFunction;
    const fmt_sym = self.ws.interner.lookup("fmt") orelse return error.UnknownFunction;
    const method = self.lookupTraitMethod(ty, owner, trait_sym, fmt_sym) orelse return error.UnknownFunction;
    return ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, method, ty, @splat(typeck.TY_ERROR));
}

pub fn debugString(self: *FnLowerer, dest: Val, value: Val) !void {
    const bytes = try self.coerceToByteSlice(value);
    try self.formatLiteral(dest, "\"");
    const b = &self.b;
    const cursor = self.allocVarId();
    try b.writeVar(cursor, b.current_block, try b.constU64(0));
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(cursor, head);
    try b.branch(try b.cmp(.cmp_ult, i, bytes.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const ptr = try b.gep(bytes.val, i, 1);
    const ch = try b.load8(ptr, 0);
    const ascii = try b.createBlock();
    const high = try b.createBlock();
    const scalar = try b.createBlock();
    const invalid = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, ch, try b.constU64(128)), ascii, high);
    b.switchToBlock(high);
    try b.sealBlock(high);
    // Validate exactly one candidate scalar. A truncated suffix is invalid
    // and each of its bytes is escaped independently, as for OsStr.
    const wide = try b.select(.u64, try b.cmp(.cmp_ult, ch, try b.constU64(0xf0)), try b.constU64(3), try b.constU64(4));
    const width = try b.select(.u64, try b.cmp(.cmp_ult, ch, try b.constU64(0xe0)), try b.constU64(2), wide);
    const remaining = try b.sub(bytes.len, i);
    const bounded = try b.select(.u64, try b.cmp(.cmp_ult, remaining, width), remaining, width);
    const valid = try b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ ptr, bounded });
    try b.branch(valid, scalar, invalid);
    b.switchToBlock(scalar);
    try b.sealBlock(scalar);
    try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = bounded });
    try b.writeVar(cursor, b.current_block, try b.add(i, bounded));
    try b.jump(head);
    b.switchToBlock(invalid);
    try b.sealBlock(invalid);
    try self.formatLiteral(dest, "\\x");
    try self.formatInteger(dest, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = ch }, "02X");
    try b.writeVar(cursor, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    b.switchToBlock(ascii);
    try b.sealBlock(ascii);
    var start = ptr;
    var len = try b.constU64(1);
    inline for ("\x00\n\r\t\\\"", "0nrt\\\"") |raw, escaped| {
        const escape = try self.literalBytes(&.{ '\\', escaped }, typeck.TY_SLICE_U8);
        const matches = try b.cmp(.cmp_eq, ch, try b.constU64(raw));
        start = try b.select(.u64, matches, escape.val, start);
        len = try b.select(.u64, matches, escape.len, len);
    }
    try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = start, .len = len });
    try b.writeVar(cursor, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    try self.formatLiteral(dest, "\"");
}

pub fn debugSequence(self: *FnLowerer, dest: Val, value: Val, comptime style: enum { list, map, command }) anyerror!void {
    const ty = self.tctx.derefAll(value.ty);
    const slice = if (style == .map)
        (try self.iteratorSource(value, true) orelse return error.UnsupportedConstruct).source
    else
        try self.coerceToByteSlice(value);
    const elem = if (style == .map) self.tctx.types.items(.a)[ty] else self.tctx.sliceElemType(slice.ty) orelse return error.UnsupportedConstruct;
    const layout = if (style == .map) try self.collectionLayout(ty) else null;
    const stride = if (style == .map) layout.stride else @max(1, self.tctx.layoutOf(elem).size);
    if (style != .command) try self.formatLiteral(dest, if (style == .map) "{" else "[");
    const b = &self.b;
    const index = self.allocVarId();
    const zero = try b.constU64(0);
    try b.writeVar(index, b.current_block, zero);
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(index, head);
    try b.branch(try b.cmp(.cmp_ult, i, slice.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    var separator = try self.literalBytes(if (style == .command) " " else ", ", typeck.TY_SLICE_U8);
    separator.len = try b.select(.u64, try b.cmp(.cmp_eq, i, zero), zero, separator.len);
    try self.extendVec(dest, separator);
    const entry = try b.gep(slice.val, i, stride);
    try self.formatValue(dest, try self.emitLoadTyped(entry, 0, elem), "?");
    if (style == .map) {
        try self.formatLiteral(dest, ": ");
        const payload = self.tctx.types.items(.b)[ty];
        try self.formatValue(dest, try self.emitLoadTyped(entry, layout.value_offset, payload), "?");
    }
    try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    if (style != .command) try self.formatLiteral(dest, if (style == .map) "}" else "]");
}

// Scale the binary significand exactly before rounding to nearest-even.
// A floating multiply can turn a value just below a tie into a tie.
pub fn formatFixed(self: *FnLowerer, dest: Val, bits: ValueId, spec: []const u8) anyerror!void {
    const precision: u16 = if (spec.len == 0) 9 else try std.fmt.parseInt(u16, spec[1..], 10);
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const ten = try b.constU64(10);
    const exponent = try b.bitAnd(try b.lsr(bits, try b.constU64(52)), try b.constU64(2047));
    const fraction = try b.bitAnd(bits, try b.constU64((1 << 52) - 1));
    const special = try b.cmp(.cmp_eq, exponent, try b.constU64(2047));
    const nan = try b.bitAnd(special, try b.cmp(.cmp_ne, fraction, zero));
    var sign = try self.literalBytes("-", typeck.TY_SLICE_U8);
    sign.len = try b.select(.u64, nan, zero, try b.lsr(bits, try b.constU64(63)));
    try self.extendVec(dest, sign);
    const nonfinite = try b.createBlock();
    const finite = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(special, nonfinite, finite);
    b.switchToBlock(nonfinite);
    try b.sealBlock(nonfinite);
    var inf = try self.literalBytes("inf", typeck.TY_SLICE_U8);
    inf.val = try b.select(.u64, nan, (try self.literalBytes("NaN", typeck.TY_SLICE_U8)).val, inf.val);
    try self.extendVec(dest, inf);
    try b.jump(done);
    b.switchToBlock(finite);
    try b.sealBlock(finite);
    const subnormal = try b.cmp(.cmp_eq, exponent, zero);
    const mantissa = try b.select(.u64, subnormal, fraction, try b.bitOr(fraction, try b.constU64(1 << 52)));
    const power = try b.sub(try b.select(.u64, subnormal, one, exponent), try b.constU64(1075));
    const divide = try b.cmp(.cmp_lt, power, zero);
    const distance = try b.select(.u64, divide, try b.sub(zero, power), power);
    // Binary64 has at most 309 integer digits. Keep a big-endian decimal
    // coefficient, initially mantissa * 10^precision, with one carry digit.
    const size = 310 + @as(u32, precision);
    const data = try self.emitEntryAlloca(size, 1);
    const count = try b.constU64(size);
    const last = try b.constU64(size - 1);
    const init = try FormatLoop.begin(self, count);
    try b.store8(try b.add(data, init.index), zero, 0);
    try init.end(self);
    var m = mantissa;
    for (0..16) |i| {
        try b.store8(data, try b.urem(m, ten), @intCast(309 - i));
        m = try b.udiv(m, ten);
    }
    // Shift by up to 52 bits at a time. Both digit*factor+carry and
    // carry*10+digit fit into u64. Retain guard and sticky for ties.
    const chunk = try b.constU64(52);
    const guard = self.allocVarId();
    const sticky = self.allocVarId();
    const carry = self.allocVarId();
    try b.writeVar(guard, b.current_block, zero);
    try b.writeVar(sticky, b.current_block, zero);
    const shifts = try FormatLoop.begin(self, try b.udiv(try b.add(distance, try b.constU64(51)), chunk));
    const remaining = try b.sub(distance, try b.mul(shifts.index, chunk));
    const factor = try b.shl(one, try b.select(.u64, try b.cmp(.cmp_ult, remaining, chunk), remaining, chunk));
    try b.writeVar(carry, b.current_block, zero);
    const digits = try FormatLoop.begin(self, count);
    const ptr = try b.add(data, try b.select(.u64, divide, digits.index, try b.sub(last, digits.index)));
    const d = try b.load8(ptr, 0);
    const c = try b.readVar(carry, b.current_block);
    const n = try b.select(.u64, divide, try b.add(try b.mul(c, ten), d), try b.add(try b.mul(d, factor), c));
    const base = try b.select(.u64, divide, factor, ten);
    const q = try b.udiv(n, base);
    const r = try b.urem(n, base);
    try b.store8(ptr, try b.select(.u64, divide, q, r), 0);
    try b.writeVar(carry, b.current_block, try b.select(.u64, divide, r, q));
    try digits.end(self);
    const discarded = try b.readVar(carry, b.current_block);
    const half = try b.lsr(factor, one);
    const low = try b.bitAnd(discarded, try b.sub(half, one));
    const prior = try b.bitOr(try b.readVar(guard, b.current_block), try b.readVar(sticky, b.current_block));
    try b.writeVar(sticky, b.current_block, try b.bitOr(prior, low));
    try b.writeVar(guard, b.current_block, try b.cmp(.cmp_ule, half, discarded));
    try shifts.end(self);
    const odd = try b.bitAnd(try b.load8(try b.add(data, last), 0), one);
    const more = try b.cmp(.cmp_ne, try b.readVar(sticky, b.current_block), zero);
    const up = try b.bitAnd(try b.readVar(guard, b.current_block), try b.bitOr(odd, more));
    try b.writeVar(carry, b.current_block, up);
    const start = self.allocVarId();
    const end = self.allocVarId();
    const point = try b.constU64(310);
    try b.writeVar(start, b.current_block, try b.constU64(309));
    try b.writeVar(end, b.current_block, if (spec.len == 0) point else count);
    const round = try FormatLoop.begin(self, count);
    const offset = try b.sub(last, round.index);
    const addr = try b.add(data, offset);
    const sum = try b.add(try b.load8(addr, 0), try b.readVar(carry, b.current_block));
    const digit = try b.urem(sum, ten);
    try b.writeVar(carry, b.current_block, try b.udiv(sum, ten));
    try b.store8(addr, try b.add(digit, try b.constU64('0')), 0);
    const nonzero = try b.cmp(.cmp_ne, digit, zero);
    const left = try b.readVar(start, b.current_block);
    const right = try b.readVar(end, b.current_block);
    try b.writeVar(start, b.current_block, try b.select(.u64, try b.bitAnd(nonzero, try b.cmp(.cmp_ult, offset, left)), offset, left));
    try b.writeVar(end, b.current_block, try b.select(.u64, try b.bitAnd(nonzero, try b.cmp(.cmp_ule, right, offset)), try b.add(offset, one), right));
    try round.end(self);
    const first = try b.readVar(start, b.current_block);
    const len = try b.sub(try b.readVar(end, b.current_block), point);
    try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.add(data, first), .len = try b.sub(point, first) });
    if (precision != 0) {
        var dot = try self.literalBytes(".", typeck.TY_SLICE_U8);
        dot.len = try b.cmp(.cmp_ne, len, zero);
        try self.extendVec(dest, dot);
        try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.add(data, point), .len = len });
    }
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}
