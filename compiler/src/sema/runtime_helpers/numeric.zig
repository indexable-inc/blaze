const Allocator = @import("common.zig").Allocator;
const ssa = @import("common.zig").ssa;
const SsaBuilder = @import("common.zig").SsaBuilder;
const ValueId = @import("common.zig").ValueId;
const enter = @import("common.zig").enter;

/// Shift the dividend out of q MSB-first, replacing each consumed bit
/// with the next quotient bit. The caller traps on a zero divisor.
pub fn emitUdiv128(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_udiv128", &.{ .ptr, .u64, .u64, .u64, .u64 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const done = try b.createBlock();
    try enter(&b, entry);
    const out = try b.param(0);
    try b.writeVar(0, entry, try b.param(1));
    try b.writeVar(1, entry, try b.param(2));
    const dl = try b.param(3);
    const dh = try b.param(4);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const top = try b.constU64(63);
    try b.writeVar(2, entry, zero);
    try b.writeVar(3, entry, zero);
    try b.writeVar(4, entry, try b.constU64(128));
    try b.jump(loop);
    b.switchToBlock(loop);
    const ql = try b.readVar(0, loop);
    const qh = try b.readVar(1, loop);
    const rl = try b.readVar(2, loop);
    const rh = try b.readVar(3, loop);
    const left = try b.readVar(4, loop);
    const hi = try b.bitOr(try b.shl(rh, one), try b.lsr(rl, top));
    const lo = try b.bitOr(try b.shl(rl, one), try b.lsr(qh, top));
    const take = try b.bitOr(try b.cmp(.cmp_ult, dh, hi), try b.bitAnd(try b.cmp(.cmp_eq, hi, dh), try b.cmp(.cmp_ule, dl, lo)));
    const diff_hi = try b.sub(try b.sub(hi, dh), try b.subsB(lo, dl));
    const next = [_]ValueId{
        try b.bitOr(try b.shl(ql, one), take),
        try b.bitOr(try b.shl(qh, one), try b.lsr(ql, top)),
        try b.select(.u64, take, try b.sub(lo, dl), lo),
        try b.select(.u64, take, diff_hi, hi),
    };
    inline for (next, 0..) |v, i| try b.writeVar(i, loop, v);
    const remaining = try b.sub(left, one);
    try b.writeVar(4, loop, remaining);
    try b.branch(try b.cmp(.cmp_eq, remaining, zero), done, loop);
    try b.sealBlock(loop);
    try enter(&b, done);
    inline for (next, 0..) |v, i| try b.store64(out, v, i * 8);
    try b.ret(null);
    return b.finish();
}

/// Binary64 exp, with input and result carried as raw bits.
pub fn emitF64Exp(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_f64_exp", &.{.u64}, .u64);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const x = try b.param(0);
    const zero = try b.constU64(0);
    const nan = try b.cmp(.fcmp_ne, x, x);
    const overflow = try b.cmp(.fcmp_le, try b.constU64(@bitCast(@as(f64, 709.782712893384))), x);
    const underflow = try b.cmp(.fcmp_le, x, try b.constU64(@bitCast(@as(f64, -745.1332191019412))));
    const exceptional = try b.createBlock();
    const finite = try b.createBlock();
    try b.branch(try b.bitOr(nan, try b.bitOr(overflow, underflow)), exceptional, finite);

    try enter(&b, exceptional);
    const limit = try b.select(.u64, overflow, try b.constU64(0x7ff0_0000_0000_0000), zero);
    try b.ret(try b.select(.u64, nan, x, limit));

    try enter(&b, finite);
    // Conversion truncates toward zero. Correct negative fractional values to floor.
    const quotient = try b.fmul(x, try b.constU64(@bitCast(@as(f64, 1.4426950408889634))));
    const shifted = try b.fadd(quotient, try b.constU64(@bitCast(@as(f64, 0.5))));
    const whole = try b.f64ToI64(shifted);
    const below = try b.cmp(.fcmp_lt, shifted, try b.i64ToF64(whole));
    const k = try b.sub(whole, try b.select(.u64, below, try b.constU64(1), zero));
    const kf = try b.i64ToF64(k);
    const hi = try b.fmul(kf, try b.constU64(@bitCast(@as(f64, 0.6931471803691238))));
    const lo = try b.fmul(kf, try b.constU64(@bitCast(@as(f64, 1.9082149292705877e-10))));
    const r = try b.fsub(try b.fsub(x, hi), lo);

    var p = try b.constU64(@bitCast(@as(f64, 1.0 / 39916800.0)));
    inline for (.{ 3628800, 362880, 40320, 5040, 720, 120, 24, 6, 2, 1, 1 }) |factorial| {
        const coefficient = try b.constU64(@bitCast(1.0 / @as(f64, @floatFromInt(factorial))));
        p = try b.fadd(coefficient, try b.fmul(r, p));
    }

    // Split both extremes so neither scale factor is subnormal or infinite.
    const bias = try b.constU64(1023);
    const exponent = try b.add(k, bias);
    const tiny = try b.cmp(.cmp_lt, exponent, try b.constU64(1));
    const huge = try b.cmp(.cmp_eq, exponent, try b.constU64(2047));
    const split = try b.select(.u64, tiny, try b.constU64(1023 - 512), try b.select(.u64, huge, try b.constU64(1023 + 512), bias));
    const first = try b.sub(try b.add(exponent, bias), split);
    const shift = try b.constU64(52);
    const scaled = try b.fmul(p, try b.shl(first, shift));
    try b.ret(try b.fmul(scaled, try b.shl(split, shift)));
    return b.finish();
}

pub fn emitSplitMix64(b: *SsaBuilder, input: ValueId) !ValueId {
    var x = input;
    x = try b.mul(try b.bitXor(x, try b.lsr(x, try b.constU64(30))), try b.constU64(0xbf58476d1ce4e5b9));
    x = try b.mul(try b.bitXor(x, try b.lsr(x, try b.constU64(27))), try b.constU64(0x94d049bb133111eb));
    return b.bitXor(x, try b.lsr(x, try b.constU64(31)));
}

pub fn emitHashBytes(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_hash_bytes", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const ptr = try b.param(0);
    const len = try b.param(1);
    const prime = try b.constU64(0x100000001b3);
    const end = try b.bitAnd(len, try b.constU64(~@as(u64, 7)));
    var offset = try b.constU64(0);
    var hash = try b.bitXor(try b.constU64(0xcbf29ce484222325), len);
    inline for (.{ 8, 1 }) |width| {
        const loop = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        try b.writeVar(0, b.current_block, offset);
        try b.writeVar(1, b.current_block, hash);
        try b.jump(loop);

        b.switchToBlock(loop);
        offset = try b.readVar(0, loop);
        hash = try b.readVar(1, loop);
        try b.branch(try b.cmp(.cmp_ult, offset, if (width == 8) end else len), body, done);

        try enter(&b, body);
        const p = try b.gep(ptr, offset, 1);
        const chunk = if (width == 8) try b.load64(p, 0) else try b.load8(p, 0);
        try b.writeVar(1, body, try b.mul(try b.bitXor(hash, chunk), prime));
        try b.writeVar(0, body, try b.add(offset, try b.constU64(width)));
        try b.jump(loop);
        try b.sealBlock(loop);
        try enter(&b, done);
    }
    try b.ret(try emitSplitMix64(&b, hash));
    return b.finish();
}

pub fn emitHashInsertSlot(gpa: Allocator) !ssa.Function {
    return emitHashSlot(gpa, false);
}

pub fn emitHashRepointSlot(gpa: Allocator) !ssa.Function {
    return emitHashSlot(gpa, true);
}

/// Insertion seeks an empty slot. Repointing seeks the unique old dense index
/// and stops at an empty slot if the probe chain ends first.
fn emitHashSlot(gpa: Allocator, comptime repoint: bool) !ssa.Function {
    var b = if (repoint)
        try SsaBuilder.init(gpa, "__blaze_hash_repoint_slot", &.{ .ptr, .u64, .u64, .u64, .u64 }, .void)
    else
        try SsaBuilder.init(gpa, "__blaze_hash_insert_slot", &.{ .ptr, .u64, .u64, .u64 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const next = try b.createBlock();
    const write = try b.createBlock();
    const done = try b.createBlock();
    try enter(&b, entry);
    const buckets = try b.param(0);
    const mask = try b.param(1);
    const hash = try b.param(2);
    const index_arg = try b.param(3);
    const replacement = if (repoint) try b.param(4) else index_arg;
    const zero = try b.constU64(0);
    const shift = try b.constU64(32);
    const target = if (repoint) index_arg else zero;
    const high = try b.shl(replacement, shift);
    try b.writeVar(0, entry, try b.bitAnd(hash, mask));
    try b.jump(loop);

    b.switchToBlock(loop);
    const slot = try b.readVar(0, loop);
    const p = try b.gep(buckets, slot, 8);
    const word = try b.load64(p, 0);
    const index = try b.lsr(word, shift);
    if (repoint) {
        const check = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, index, zero), done, check);
        try enter(&b, check);
    }
    try b.branch(try b.cmp(.cmp_eq, index, target), write, next);
    try enter(&b, next);
    try b.writeVar(0, next, try b.bitAnd(try b.add(slot, try b.constU64(1)), mask));
    try b.jump(loop);
    try b.sealBlock(loop);

    try enter(&b, write);
    const low = try b.bitAnd(if (repoint) word else hash, try b.constU64(0xffffffff));
    try b.store64(p, try b.bitOr(high, low), 0);
    try b.jump(done);
    try enter(&b, done);
    try b.ret(null);
    return b.finish();
}

pub fn emitHashDeleteSlot(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_hash_delete_slot", &.{ .ptr, .u64, .u64 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const check = try b.createBlock();
    const move = try b.createBlock();
    const next = try b.createBlock();
    const done = try b.createBlock();
    try enter(&b, entry);
    const buckets = try b.param(0);
    const mask = try b.param(1);
    const deleted = try b.param(2);
    const one = try b.constU64(1);
    const zero = try b.constU64(0);
    try b.writeVar(0, entry, deleted);
    try b.writeVar(1, entry, deleted);
    try b.jump(loop);

    b.switchToBlock(loop);
    const hole = try b.readVar(0, loop);
    const scan = try b.bitAnd(try b.add(try b.readVar(1, loop), one), mask);
    const word = try b.load64(try b.gep(buckets, scan, 8), 0);
    const dest = try b.gep(buckets, hole, 8);
    try b.branch(try b.cmp(.cmp_eq, try b.lsr(word, try b.constU64(32)), zero), done, check);

    // Move only when the probe path from home to scan crosses the hole.
    try enter(&b, check);
    const home = try b.bitAnd(word, mask);
    const dh = try b.bitAnd(try b.sub(hole, home), mask);
    const ds = try b.bitAnd(try b.sub(scan, home), mask);
    try b.writeVar(0, check, hole);
    try b.branch(try b.cmp(.cmp_ult, dh, ds), move, next);
    try enter(&b, move);
    try b.store64(dest, word, 0);
    try b.writeVar(0, move, scan);
    try b.jump(next);
    try enter(&b, next);
    _ = try b.readVar(0, next);
    try b.writeVar(1, next, scan);
    try b.jump(loop);
    try b.sealBlock(loop);

    try enter(&b, done);
    try b.store64(dest, zero, 0);
    try b.ret(null);
    return b.finish();
}
