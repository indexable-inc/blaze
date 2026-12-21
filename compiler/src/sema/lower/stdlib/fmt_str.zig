const enter = @import("../../runtime_helpers/common.zig").enter;
const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const parser = root.parser;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const VarId = root.VarId;
const Val = root.Val;
const ensureMonoFn = root.ensureMonoFn;
const FnLowerer = root.FnLowerer;
const primitiveFromName = root.primitiveFromName;
const netStruct = @import("net.zig").netStruct;
const netSwapPort = @import("net.zig").netSwapPort;
const parseSockaddrBytes = @import("net.zig").parseSockaddrBytes;
const netOwner = @import("net.zig").netOwner;

pub fn radixDigit(self: *FnLowerer, ch: ValueId, radix: ValueId) !ValueId {
    const b = &self.b;
    const decimal = try b.sub(ch, try b.constU64('0'));
    const letter = try b.sub(try b.bitOr(ch, try b.constU64(32)), try b.constU64('a'));
    const ten = try b.constU64(10);
    const alpha = try b.select(.u64, try b.cmp(.cmp_ult, letter, try b.constU64(26)), try b.add(letter, ten), radix);
    const digit = try b.select(.u64, try b.cmp(.cmp_ult, decimal, ten), decimal, alpha);
    return digit;
}

pub fn parsePathTarget(self: *FnLowerer, node: NodeIndex, hint: TypeId) ?TypeId {
    const a = self.ast();
    const start = a.nodes.items(.lhs)[node];
    const end = a.nodes.items(.rhs)[node];
    if (end < start + 3) return null;
    const name = self.tokSlice(end - 1);
    const owner = self.tokSlice(end - 3);
    if (std.mem.eql(u8, name, "from_str")) {
        if (primitiveFromName(owner)) |ty| return ty;
        const tags = self.lexed().tokens.items(.tag);
        if (end >= start + 7 and tags[start] == .lt and tags[start + 2] == .kw_as and
            tags[end - 3] == .gt and std.mem.eql(u8, self.tokSlice(end - 4), "FromStr"))
            return primitiveFromName(self.tokSlice(start + 1));
        if (!std.mem.eql(u8, owner, "FromStr")) return null;
    } else if (!std.mem.eql(u8, name, "parse") or !std.mem.eql(u8, owner, "str")) return null;
    for ([_]TypeId{ hint, self.abi.ret_ty }) |ty| {
        if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .result_ty) {
            const target = self.tctx.types.items(.a)[ty];
            if (target != typeck.TY_ERROR and target != typeck.TY_VOID) return target;
        }
    }
    return null;
}

fn addressNeedsPort(self: *FnLowerer, target: TypeId) ?bool {
    return switch (netOwner(self, target) orelse return null) {
        .Ipv4Addr, .IpAddr => false,
        .SocketAddr, .SocketAddrV4 => true,
        else => null,
    };
}

fn parseAddress(self: *FnLowerer, target: TypeId, input: Val, with_port: bool) !Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const addr = try self.emitEntryAlloca(16, 8);
    try b.store64(addr, zero, 0);
    const valid = try parseSockaddrBytes(self, input, addr, !with_port, zero, false);
    const slot = try self.emitEntryAlloca(16, 8);
    try b.store64(slot, try b.cmp(.cmp_eq, valid, zero), 0);
    try b.store64(slot, zero, 8);
    try b.store32(slot, try b.load32(addr, 4), 8);
    if (with_port) {
        const port = try netSwapPort(self, try b.load32(addr, 2));
        try b.store32(slot, port, 12);
    }
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, if (with_port) target else typeck.TY_U32, try self.parseErrorType(target)), .val = slot };
}

pub fn parseValue(self: *FnLowerer, target: TypeId, source: Val) anyerror!Val {
    const input = try self.coerceToByteSlice(try self.loadThroughRefs(source));
    if (addressNeedsPort(self, target)) |with_port| return parseAddress(self, target, input, with_port);
    if (self.tctx.isInt(target)) return self.parseInteger(target, input, try self.b.constU64(10));
    if (self.tctx.isFloat(target)) return self.parseFloat(target, input);
    if (target == typeck.TY_BOOL) {
        const yes = try self.emitGenericEq(input, try self.literalBytes("true", input.ty));
        const no = try self.emitGenericEq(input, try self.literalBytes("false", input.ty));
        const valid = try self.b.bitOr(yes, no);
        const slot = try self.emitEntryAlloca(16, 8);
        const failed = try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0));
        try self.b.store64(slot, failed, 0);
        try self.b.store64(slot, try self.b.bitOr(failed, yes), 8);
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, target, typeck.TY_I64), .val = slot };
    }
    if (target < self.tctx.types.len and self.tctx.types.items(.tag)[target] == .string_ty)
        return self.emitResultOk(try self.copyBuffer(target, input), typeck.TY_ERROR);
    if (self.tctx.structNameSym(target)) |owner| {
        const trait_name = try self.ws.interner.intern(self.gpa, "FromStr");
        const method = try self.ws.interner.intern(self.gpa, "from_str");
        if (self.lookupTraitMethod(target, owner, trait_name, method)) |item| {
            const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, target, @splat(typeck.TY_ERROR));
            return self.emitPreEvaluatedCall(id, null, &.{input});
        }
    }
    return error.UnsupportedConstruct;
}

pub fn parseErrorType(self: *FnLowerer, target: TypeId) !TypeId {
    if (addressNeedsPort(self, target) != null)
        return self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "AddrParseError"));
    if (self.tctx.isFloat(target))
        return self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "ParseFloatError"));
    if (!self.tctx.isInt(target)) return typeck.TY_I64;
    return self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "ParseIntError"));
}

pub fn parseFloat(self: *FnLowerer, ty: TypeId, input: Val) anyerror!Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const ten = try b.constU64(10);
    const result_ty = try self.tctx.internResult(self.gpa, ty, try self.parseErrorType(ty));
    const slot = try self.emitEntryAlloca(16, 8);
    const start = try b.createBlock();
    const head = try b.createBlock();
    const finish = try b.createBlock();
    const done = try b.createBlock();
    // Empty input and a bare sign both fail, with distinct error codes.
    const nonempty = try b.cmp(.cmp_ult, zero, input.len);
    try b.store64(slot, one, 0);
    try b.store64(slot, nonempty, 8);
    try b.branch(nonempty, start, done);
    try enter(b, start);
    const prefix = try b.load8(input.val, 0);
    const minus = try b.cmp(.cmp_eq, prefix, try b.constU64('-'));
    const first = try b.bitOr(minus, try b.cmp(.cmp_eq, prefix, try b.constU64('+')));
    const State = struct {
        pos: ValueId,
        digits: ValueId,
        point: ValueId,
        scale: ValueId,
        exponent: ValueId,
        in_exp: ValueId,
        after_e: ValueId,
        neg_exp: ValueId,
        seen_digit: ValueId,
        valid: ValueId,
        word: ValueId,
    };
    const fields = @typeInfo(State).@"struct".field_names;
    var vars: [fields.len]VarId = undefined;
    inline for (fields, 0..) |field_name, n| {
        vars[n] = self.allocVarId();
        const initial = if (comptime std.mem.eql(u8, field_name, "pos")) first else if (comptime std.mem.eql(u8, field_name, "valid")) one else zero;
        try b.writeVar(vars[n], start, initial);
    }
    try b.branch(try b.cmp(.cmp_ult, first, input.len), head, done);

    b.switchToBlock(head);
    var s: State = undefined;
    inline for (fields, 0..) |field_name, n| @field(s, field_name) = try b.readVar(vars[n], head);
    const ch = try b.load8(try b.gep(input.val, s.pos, 1), 0);
    const lower = try b.bitOr(ch, try b.constU64(32));
    const digit = try b.sub(ch, try b.constU64('0'));
    const decimal = try b.cmp(.cmp_ult, digit, ten);
    const dot = try b.bitAnd(try b.cmp(.cmp_eq, ch, try b.constU64('.')), try b.cmp(.cmp_eq, try b.bitOr(s.point, s.in_exp), zero));
    const mantissa = try b.bitXor(s.in_exp, one);
    const e = try b.bitAnd(try b.cmp(.cmp_eq, lower, try b.constU64('e')), try b.bitAnd(mantissa, s.seen_digit));
    const negative = try b.cmp(.cmp_eq, ch, try b.constU64('-'));
    const sign = try b.bitAnd(s.after_e, try b.bitOr(negative, try b.cmp(.cmp_eq, ch, try b.constU64('+'))));
    const legal = try b.bitOr(try b.bitOr(decimal, dot), try b.bitOr(e, sign));
    // Keep up to 19 significant digits. Further integral digits move
    // the decimal point, and further fractional digits leave it fixed.
    const full = try b.cmp(.cmp_ule, try b.constU64(1_000_000_000_000_000_000), s.digits);
    const take = try b.bitAnd(decimal, mantissa);
    const append = try b.bitAnd(take, try b.bitXor(full, one));
    const exp_digit = try b.bitAnd(try b.bitAnd(decimal, s.in_exp), try b.cmp(.cmp_ult, s.exponent, try b.constU64(1 << 56)));
    const next = State{
        .pos = try b.add(s.pos, one),
        .digits = try b.select(.u64, append, try b.add(try b.mul(s.digits, ten), digit), s.digits),
        .point = try b.bitOr(s.point, dot),
        .scale = try b.add(s.scale, try b.select(.u64, take, try b.sub(full, s.point), zero)),
        .exponent = try b.select(.u64, exp_digit, try b.add(try b.mul(s.exponent, ten), digit), s.exponent),
        .in_exp = try b.bitOr(s.in_exp, e),
        .after_e = e,
        .neg_exp = try b.bitOr(s.neg_exp, try b.bitAnd(sign, negative)),
        .seen_digit = try b.select(.u64, e, zero, try b.bitOr(decimal, s.seen_digit)),
        .valid = try b.bitAnd(s.valid, legal),
        .word = try b.bitOr(try b.shl(s.word, try b.constU64(8)), lower),
    };
    inline for (fields, 0..) |field_name, n| try b.writeVar(vars[n], head, @field(next, field_name));
    try b.branch(try b.cmp(.cmp_ult, next.pos, input.len), head, finish);
    try b.sealBlock(head);

    try enter(b, finish);
    const power = try b.add(next.scale, try b.select(.u64, next.neg_exp, try b.sub(zero, next.exponent), next.exponent));
    const divide = try b.cmp(.cmp_lt, power, zero);
    const magnitude = try b.select(.u64, divide, try b.sub(zero, power), power);
    const limit = try b.constU64(511);
    const bounded = try b.select(.u64, try b.cmp(.cmp_ult, magnitude, limit), magnitude, limit);
    // Build the factor first so ordinary powers through 10^22 use
    // a single rounded operation. Split off 10^256 to avoid overflow.
    var scale = try b.constU64(@bitCast(@as(f64, 1)));
    inline for ([_]f64{ 1e1, 1e2, 1e4, 1e8, 1e16, 1e32, 1e64, 1e128 }, 0..) |factor, bit| {
        const scaled = try b.fmul(scale, try b.constU64(@bitCast(factor)));
        const mask = try b.constU64(1 << bit);
        scale = try b.select(.u64, try b.cmp(.cmp_eq, try b.bitAnd(bounded, mask), mask), scaled, scale);
    }
    const significand = try b.u64ToF64(next.digits);
    const small = try b.select(.u64, divide, try b.fdiv(significand, scale), try b.fmul(significand, scale));
    const high = try b.constU64(@bitCast(@as(f64, 1e256)));
    const large = try b.select(.u64, divide, try b.fdiv(small, high), try b.fmul(small, high));
    var value = try b.select(.u64, try b.cmp(.cmp_ult, bounded, try b.constU64(256)), small, large);
    var valid = try b.bitAnd(next.valid, next.seen_digit);
    const len = try b.sub(input.len, first);
    inline for (.{ "inf", "infinity", "nan" }) |word| {
        const code = comptime blk: {
            var packed_word: u64 = 0;
            for (word) |byte| packed_word = (packed_word << 8) | byte;
            break :blk packed_word;
        };
        const match = try b.bitAnd(try b.cmp(.cmp_eq, len, try b.constU64(word.len)), try b.cmp(.cmp_eq, next.word, try b.constU64(code)));
        const special = if (comptime std.mem.eql(u8, word, "nan")) std.math.nan(f64) else std.math.inf(f64);
        value = try b.select(.u64, match, try b.constU64(@bitCast(special)), value);
        valid = try b.bitOr(valid, match);
    }
    const signed = try b.bitOr(value, try b.shl(minus, try b.constU64(63)));
    const bits = if (ty == typeck.TY_F32) try self.packF32(signed) else signed;
    try b.store64(slot, try b.bitXor(valid, one), 0);
    try b.store64(slot, try b.select(.u64, valid, bits, one), 8);
    try b.jump(done);
    try enter(b, done);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
}

pub fn parseInteger(self: *FnLowerer, ty: TypeId, input: Val, radix: ValueId) anyerror!Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const signed = self.tctx.isSigned(ty);
    const wide = self.tctx.isInt128(ty);
    const result_ty = try self.tctx.internResult(self.gpa, ty, try self.parseErrorType(ty));
    const layout = self.tctx.layoutOf(result_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const failure = self.allocVarId();
    try b.writeVar(failure, b.current_block, zero);
    const pos = self.allocVarId();
    const acc = self.allocVarId();
    const high = if (wide) self.allocVarId() else undefined;
    const start = try b.createBlock();
    const head = try b.createBlock();
    const advance = try b.createBlock();
    const fail = try b.createBlock();
    const ok = try b.createBlock();
    const done = try b.createBlock();
    const valid_base = try b.cmp(.cmp_ule, try b.sub(radix, try b.constU64(2)), try b.constU64(34));
    try b.branch(try b.bitAnd(valid_base, try b.cmp(.cmp_ult, zero, input.len)), start, fail);

    try enter(b, start);
    const prefix = try b.load8(input.val, 0);
    const plus = try b.cmp(.cmp_eq, prefix, try b.constU64('+'));
    const minus = if (signed) try b.cmp(.cmp_eq, prefix, try b.constU64('-')) else zero;
    const first = try b.bitOr(plus, minus);
    try b.writeVar(failure, start, one);
    try b.writeVar(pos, start, first);
    try b.writeVar(acc, start, zero);
    var lo: ValueId = undefined;
    var hi: ValueId = undefined;
    var tail: ValueId = undefined;
    if (wide) {
        try b.writeVar(high, start, zero);
        // Divide the exact magnitude limit once, including |i128::MIN|.
        const max_lo = try b.add(try b.constU64(std.math.maxInt(u64)), minus);
        const max_hi = try b.add(try b.constU64(if (signed) std.math.maxInt(i64) else std.math.maxInt(u64)), minus);
        const div = try self.emitEntryAlloca(32, 8);
        _ = try b.call(try self.helper(.udiv128), .void, &.{ div, max_lo, max_hi, radix, zero });
        lo = try b.load64(div, 0);
        hi = try b.load64(div, 8);
        tail = try b.load64(div, 16);
    }
    try b.branch(try b.cmp(.cmp_ult, first, input.len), head, fail);

    b.switchToBlock(head);
    const i = try b.readVar(pos, head);
    const prev = try b.readVar(acc, head);
    const ch = try b.load8(try b.gep(input.val, i, 1), 0);
    const digit = try self.radixDigit(ch, radix);
    const upper = if (wide) try b.readVar(high, head) else zero;
    // Accumulate magnitudes so the most negative signed value is legal.
    const fits = if (wide) blk: {
        const low_ok = try b.select(.u64, try b.cmp(.cmp_eq, prev, lo), try b.cmp(.cmp_ule, digit, tail), try b.cmp(.cmp_ult, prev, lo));
        break :blk try b.select(.u64, try b.cmp(.cmp_eq, upper, hi), low_ok, try b.cmp(.cmp_ult, upper, hi));
    } else blk: {
        const bits = self.tctx.layoutOf(ty).size * 8 - @as(u32, @intFromBool(signed));
        const max = try b.add(try b.constU64(@as(u64, std.math.maxInt(u64)) >> @intCast(64 - bits)), minus);
        break :blk try b.cmp(.cmp_ule, prev, try b.udiv(try b.sub(max, digit), radix));
    };
    const valid_digit = try b.cmp(.cmp_ult, digit, radix);
    try b.writeVar(failure, head, try b.select(.u64, valid_digit, try b.add(try b.constU64(2), minus), one));
    try b.branch(try b.bitAnd(valid_digit, fits), advance, fail);

    try enter(b, advance);
    const product = try b.mul(prev, radix);
    const value = try b.add(product, digit);
    const next_high = if (wide) try b.add(try b.add(try b.mul(upper, radix), try b.umulh(prev, radix)), try b.addsC(product, digit)) else zero;
    if (wide) try b.writeVar(high, advance, next_high);
    const next = try b.add(i, one);
    try b.writeVar(acc, advance, value);
    try b.writeVar(pos, advance, next);
    try b.branch(try b.cmp(.cmp_ult, next, input.len), head, ok);
    try b.sealBlock(head);

    try enter(b, ok);
    try b.store64(slot, zero, 0);
    try b.store64(slot, if (signed) try b.select(.u64, minus, try b.sub(zero, value), value) else value, 8);
    if (wide) {
        const neg_high = try b.sub(try b.sub(zero, next_high), try b.subsB(zero, value));
        try b.store64(slot, try b.select(.u64, minus, neg_high, next_high), 16);
    }
    try b.jump(done);
    try enter(b, fail);
    try b.store64(slot, one, 0);
    try b.store64(slot, try b.readVar(failure, fail), 8);
    try b.jump(done);
    try enter(b, done);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
}

pub fn resolveTypeSpan(self: *FnLowerer, start: u32, end: u32) Allocator.Error!TypeId {
    if (end == start + 5 and (std.mem.eql(u8, self.tokSlice(start), "std") or std.mem.eql(u8, self.tokSlice(start), "core")) and
        std.mem.eql(u8, self.tokSlice(start + 1), "::") and std.mem.eql(u8, self.tokSlice(start + 2), "net") and
        std.mem.eql(u8, self.tokSlice(start + 3), "::"))
    {
        const leaf = self.tokSlice(end - 1);
        inline for (.{ "SocketAddr", "SocketAddrV4", "Ipv4Addr", "IpAddr" }) |addr| {
            if (std.mem.eql(u8, leaf, addr)) {
                const socket = comptime std.mem.startsWith(u8, addr, "Socket");
                return netStruct(self, "$net::" ++ addr, if (socket) &.{ "ip", "port" } else &.{"ip"}, if (socket) &.{ typeck.TY_U32, typeck.TY_U16 } else &.{typeck.TY_U32}) catch |err| switch (err) {
                    error.UnsupportedConstruct => return typeck.TY_ERROR,
                    else => |e| return e,
                };
            }
        }
    }
    // A bare lock constructor has no generic arguments of its own. Recover
    // the annotated owner from the enclosing let (emitted after its initializer).
    if (self.lock_binding != parser.null_node and end == start + 1) {
        const name = self.tokSlice(start);
        const rw = std.mem.eql(u8, name, "RwLock");
        const a = self.ast();
        const stmt = self.lock_binding + 1;
        if ((rw or std.mem.eql(u8, name, "Mutex")) and stmt < a.nodes.len and a.nodes.items(.tag)[stmt] == .stmt_let) {
            const info = a.letInfo(stmt);
            if (info.init_expr == self.lock_binding and info.ty != parser.null_node) {
                const ty = try root.resolveLowerTypeInAst(a, self.gpa, self.ws, self.res, self.tctx, self.file_id, info.ty, &self.localSubst());
                if (self.tctx.types.items(.tag)[ty] == .mutex_ty and self.tctx.types.items(.b)[ty] == @as(u32, @intFromBool(rw))) return ty;
            }
        }
    }
    return typeck.resolveTypePathTokens(
        self.gpa,
        self.ws,
        self.res,
        self.tctx,
        self.file_id,
        start,
        end,
        &self.localSubst(),
    );
}

pub fn charFromCodePoint(self: *FnLowerer, cp: Val, unchecked_char: bool, try_char: bool) !Val {
    if (!self.tctx.isInt(cp.ty)) return error.UnsupportedConstruct;
    const raw = try self.toScalar(cp);
    const cp_val = if (try_char) raw else try self.b.bitAnd(raw, try self.b.constU64(0xffffffff));
    if (unchecked_char) return .{ .kind = .scalar, .ty = typeck.TY_CHAR, .val = cp_val };
    const below = try self.b.cmp(.cmp_ult, cp_val, try self.b.constU64(0xd800));
    const above = try self.scalarRange(cp_val, 0xe000, 0x10ffff);
    const valid = try self.b.bitOr(below, above);
    if (try_char) {
        const res_ty = try self.tctx.internResult(self.gpa, typeck.TY_CHAR, typeck.TY_VOID);
        const slot = try self.emitEntryAlloca(16, 8);
        try self.b.store64(slot, try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0)), 0);
        try self.b.store64(slot, cp_val, 8);
        return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
    }
    return self.scalarOption(typeck.TY_CHAR, cp_val, valid);
}

// Both variants own a byte buffer. The terminator is part of CString's
// buffer, while NulError retains the input with its original length.
pub fn newCString(self: *FnLowerer, source: Val) !Val {
    const tc = self.tctx;
    const bytes = try self.coerceToByteSlice(try self.loadThroughRefs(source));
    const vec = try tc.internVec(self.gpa, typeck.TY_U8);
    const b = &self.b;
    const zero = try b.constU64(0);
    const nul = try b.memchr(bytes.val, zero, bytes.len);
    const invalid = try b.cmp(.cmp_ult, nul, bytes.len);
    const owned = if (source.ty == vec or source.ty == try tc.internString(self.gpa))
        Val{ .kind = .agg_ptr, .ty = vec, .val = source.val }
    else
        try self.copyBuffer(vec, bytes);
    try self.pushVec(owned, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = zero });
    const ok = try tc.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "std::ffi::CString"));
    const err = try tc.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "std::ffi::NulError"));
    const result = try self.emitResultOk(.{ .kind = .agg_ptr, .ty = ok, .val = owned.val }, try tc.internResult(self.gpa, ok, err));
    try b.store64(result.val, invalid, 0);
    try b.store64(result.val, try b.select(.u64, invalid, bytes.len, try b.load64(owned.val, 8)), 16);
    return result;
}
