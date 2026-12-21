const std = @import("common.zig").std;
const Allocator = @import("common.zig").Allocator;
const ssa = @import("common.zig").ssa;
const SsaBuilder = @import("common.zig").SsaBuilder;
const enter = @import("common.zig").enter;

/// `fn __blaze_bytes_eq(p1: *const u8, l1: usize, p2: *const u8, l2: usize) -> bool`
pub fn emitBytesEq(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_bytes_eq", &.{ .ptr, .u64, .ptr, .u64 }, .u64);
    defer b.deinit();

    const entry = try b.createBlock();
    const hdr = try b.createBlock();
    const body = try b.createBlock();
    const step = try b.createBlock();
    const eq_blk = try b.createBlock();
    const ne_blk = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const p1 = try b.param(0);
    const l1 = try b.param(1);
    const p2 = try b.param(2);
    const l2 = try b.param(3);
    const same_len = try b.cmp(.cmp_eq, l1, l2);
    const z = try b.constU64(0);
    try b.writeVar(0, entry, z);
    try b.branch(same_len, hdr, ne_blk);

    b.switchToBlock(hdr);
    const cur_i = try b.readVar(0, hdr);
    const more = try b.cmp(.cmp_ult, cur_i, l1);
    try b.branch(more, body, eq_blk);

    b.switchToBlock(body);
    try b.sealBlock(body);
    const b1 = try b.load8(try b.gep(p1, cur_i, 1), 0);
    const b2 = try b.load8(try b.gep(p2, cur_i, 1), 0);
    const same_b = try b.cmp(.cmp_eq, b1, b2);
    try b.branch(same_b, step, ne_blk);

    b.switchToBlock(step);
    try b.sealBlock(step);
    const one = try b.constU64(1);
    try b.writeVar(0, step, try b.add(cur_i, one));
    try b.jump(hdr);
    try b.sealBlock(hdr);

    b.switchToBlock(eq_blk);
    try b.sealBlock(eq_blk);
    try b.ret(try b.constU64(1));

    b.switchToBlock(ne_blk);
    try b.sealBlock(ne_blk);
    try b.ret(z);

    return b.finish();
}

/// `fn __blaze_validate_utf8(ptr: *const u8, len: usize) -> bool`
/// Validates RFC 3629 UTF-8 (ASCII, 2/3/4-byte sequences, rejects overlongs & UTF-16 surrogates).
pub fn emitValidateUtf8(gpa: Allocator) !ssa.Function {
    return validateUtf8(gpa, false);
}

/// Returns maxInt(u64) on success, else (valid_up_to << 2) | error_len.
/// An incomplete final scalar has error_len zero.
pub fn emitUtf8Error(gpa: Allocator) !ssa.Function {
    return validateUtf8(gpa, true);
}

fn validateUtf8(gpa: Allocator, comptime detailed: bool) !ssa.Function {
    var b = try SsaBuilder.init(gpa, if (detailed) "__blaze_utf8_error" else "__blaze_validate_utf8", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const hdr = try b.createBlock();
    const body = try b.createBlock();
    const multi = try b.createBlock();
    const success = try b.createBlock();
    const incomplete = try b.createBlock();
    const bad_lead = try b.createBlock();
    try enter(&b, entry);
    const ptr = try b.param(0);
    const len = try b.param(1);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    try b.writeVar(0, entry, zero);
    try b.jump(hdr);
    b.switchToBlock(hdr);
    const i = try b.readVar(0, hdr);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, success);
    try enter(&b, body);
    const lead = try b.load8(try b.gep(ptr, i, 1), 0);
    try b.writeVar(0, body, try b.add(i, one));
    try b.branch(try b.cmp(.cmp_ult, lead, try b.constU64(128)), hdr, multi);

    try enter(&b, multi);
    const base = if (detailed) try b.shl(i, try b.constU64(2)) else zero;
    const first = try b.createBlock();
    const legal = try b.cmp(.cmp_ule, try b.sub(lead, try b.constU64(0xc2)), try b.constU64(0xf4 - 0xc2));
    try b.branch(legal, first, bad_lead);
    try enter(&b, first);
    // Validate each available byte before testing for truncation at the next.
    inline for (1..4) |offset| {
        const read = try b.createBlock();
        const valid = try b.createBlock();
        const invalid = if (offset == 1) bad_lead else try b.createBlock();
        const n = try b.constU64(offset);
        const pos = try b.add(i, n);
        try b.branch(try b.cmp(.cmp_ult, pos, len), read, incomplete);
        try enter(&b, read);
        const byte = try b.load8(try b.gep(ptr, pos, 1), 0);
        var lo = try b.constU64(0x80);
        var hi = try b.constU64(0xbf);
        if (offset == 1) {
            // Exclude overlong forms, surrogate code points and values above U+10FFFF.
            lo = try b.select(.u64, try b.cmp(.cmp_eq, lead, try b.constU64(0xe0)), try b.constU64(0xa0), lo);
            lo = try b.select(.u64, try b.cmp(.cmp_eq, lead, try b.constU64(0xf0)), try b.constU64(0x90), lo);
            hi = try b.select(.u64, try b.cmp(.cmp_eq, lead, try b.constU64(0xed)), try b.constU64(0x9f), hi);
            hi = try b.select(.u64, try b.cmp(.cmp_eq, lead, try b.constU64(0xf4)), try b.constU64(0x8f), hi);
        }
        try b.branch(try b.bitAnd(try b.cmp(.cmp_ule, lo, byte), try b.cmp(.cmp_ule, byte, hi)), valid, invalid);
        try enter(&b, invalid);
        try b.ret(if (detailed) try b.bitOr(base, if (offset == 1) one else n) else zero);
        try enter(&b, valid);
        try b.writeVar(0, valid, try b.add(pos, one));
        if (offset == 3) {
            try b.jump(hdr);
        } else {
            const more = try b.createBlock();
            try b.branch(try b.cmp(.cmp_ult, lead, try b.constU64(if (offset == 1) 0xe0 else 0xf0)), hdr, more);
            try enter(&b, more);
        }
    }
    try b.sealBlock(hdr);
    try enter(&b, incomplete);
    try b.ret(base);
    try enter(&b, success);
    try b.ret(if (detailed) try b.constU64(std.math.maxInt(u64)) else one);
    return b.finish();
}

pub fn emitMemrchr(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_memrchr", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const scan = try b.createBlock();
    const found = try b.createBlock();
    const miss = try b.createBlock();
    try enter(&b, entry);
    const ptr = try b.param(0);
    const needle = try b.param(1);
    try b.writeVar(0, entry, try b.param(2));
    try b.jump(loop);
    b.switchToBlock(loop);
    const end = try b.readVar(0, loop);
    try b.branch(try b.cmp(.cmp_eq, end, try b.constU64(0)), miss, scan);
    try enter(&b, scan);
    const i = try b.sub(end, try b.constU64(1));
    const byte = try b.load8(try b.gep(ptr, i, 1), 0);
    try b.writeVar(0, scan, i);
    try b.branch(try b.cmp(.cmp_eq, byte, needle), found, loop);
    try b.sealBlock(loop);
    try enter(&b, found);
    try b.ret(i);
    try enter(&b, miss);
    try b.ret(try b.constU64(std.math.maxInt(u64)));
    return b.finish();
}

pub fn emitMemchrCount(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_memchr_count", &.{ .ptr, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const step = try b.createBlock();
    const done = try b.createBlock();
    try enter(&b, entry);
    const ptr = try b.param(0);
    const needle = try b.param(1);
    const len = try b.param(2);
    const zero = try b.constU64(0);
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, zero);
    try b.jump(loop);
    b.switchToBlock(loop);
    const off = try b.readVar(0, loop);
    const count = try b.readVar(1, loop);
    const remaining = try b.sub(len, off);
    const idx = try b.memchr(try b.gep(ptr, off, 1), needle, remaining);
    try b.branch(try b.cmp(.cmp_ult, idx, remaining), step, done);
    try enter(&b, step);
    const one = try b.constU64(1);
    try b.writeVar(0, step, try b.add(try b.add(off, idx), one));
    try b.writeVar(1, step, try b.add(count, one));
    try b.jump(loop);
    try b.sealBlock(loop);
    try enter(&b, done);
    try b.ret(count);
    return b.finish();
}
