const std = @import("common.zig").std;
const Allocator = @import("common.zig").Allocator;
const ssa = @import("common.zig").ssa;
const FnId = @import("common.zig").FnId;
const SsaBuilder = @import("common.zig").SsaBuilder;
const DARWIN_SYS_EXIT = @import("common.zig").DARWIN_SYS_EXIT;
const ValueId = @import("common.zig").ValueId;
const enter = @import("common.zig").enter;

pub fn emitStrRepeat(gpa: Allocator, reserve_fn: FnId) !ssa.Function {
    return emitStringCopy(gpa, reserve_fn, .repeat);
}

pub fn emitStrLowercase(gpa: Allocator, reserve_fn: FnId) !ssa.Function {
    return emitStringCopy(gpa, reserve_fn, .lowercase);
}

/// Construct an owned String in the caller's return slot. Lowercasing supports
/// ASCII only until Unicode full case mappings and contextual sigma are available.
fn emitStringCopy(gpa: Allocator, reserve_fn: FnId, comptime op: enum { repeat, lowercase }) !ssa.Function {
    var b = switch (op) {
        .repeat => try SsaBuilder.init(gpa, "__blaze_str_repeat", &.{ .ptr, .ptr, .u64, .u64 }, .void),
        .lowercase => try SsaBuilder.init(gpa, "__blaze_str_lowercase", &.{ .ptr, .ptr, .u64 }, .void),
    };
    defer b.deinit();
    const entry = try b.createBlock();
    const allocate = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try enter(&b, entry);
    const out = try b.param(0);
    const src = try b.param(1);
    const len = try b.param(2);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    inline for (.{ 0, 8, 16 }) |off| try b.store64(out, zero, off);
    const total = if (op == .repeat) blk: {
        const count = try b.param(3);
        const size = try b.mul(len, count);
        const overflow = try b.cmp(.cmp_ne, try b.umulh(len, count), zero);
        const too_large = try b.cmp(.cmp_ult, try b.constU64(std.math.maxInt(i64)), size);
        const fail = try b.createBlock();
        try b.branch(try b.bitOr(overflow, too_large), fail, allocate);
        try enter(&b, fail);
        _ = try b.syscall(DARWIN_SYS_EXIT, &.{try b.constU64(102)});
        try b.ret(null);
        break :blk size;
    } else blk: {
        try b.jump(allocate);
        break :blk len;
    };
    try enter(&b, allocate);
    _ = try b.call(reserve_fn, .void, &.{ out, total });
    const dst = try b.load64(out, 0);
    try b.writeVar(0, allocate, zero);
    try b.jump(header);

    b.switchToBlock(header);
    const i = try b.readVar(0, header);
    try b.branch(try b.cmp(.cmp_ult, i, total), body, done);
    try enter(&b, body);
    // A nonzero total guarantees a nonempty source.
    const index = if (op == .repeat) try b.urem(i, len) else i;
    const byte = try b.load8(try b.gep(src, index, 1), 0);
    const value = if (op == .lowercase) blk: {
        const upper = try b.cmp(.cmp_ult, try b.sub(byte, try b.constU64('A')), try b.constU64(26));
        break :blk try b.select(.u64, upper, try b.add(byte, try b.constU64('a' - 'A')), byte);
    } else byte;
    try b.store8(try b.gep(dst, i, 1), value, 0);
    try b.writeVar(0, body, try b.add(i, one));
    try b.jump(header);
    try b.sealBlock(header);
    try enter(&b, done);
    try b.store64(out, total, 8);
    try b.ret(null);
    return b.finish();
}

/// A Rust str is valid UTF-8. Reserve the byte count as an upper bound on
/// scalar count, then accumulate the six-bit payloads of continuation bytes.
pub fn emitStrChars(gpa: Allocator, reserve_elem_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_str_chars", &.{ .ptr, .ptr, .u64 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try enter(&b, entry);
    const out = try b.param(0);
    const src = try b.param(1);
    const len = try b.param(2);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    inline for (.{ 0, 8, 16 }) |off| try b.store64(out, zero, off);
    _ = try b.call(reserve_elem_fn, .void, &.{ out, try b.constU64(4), len });
    const dst = try b.load64(out, 0);
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, zero);
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(0, header);
    const count = try b.readVar(1, header);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    try enter(&b, body);
    const end, const scalar = try decodeScalar(&b, body, src, i);
    try b.store32(try b.gep(dst, count, 4), scalar, 0);
    try b.writeVar(0, b.current_block, end);
    try b.writeVar(1, b.current_block, try b.add(count, one));
    try b.jump(header);
    try b.sealBlock(header);
    try enter(&b, done);
    try b.store64(out, count, 8);
    try b.ret(null);
    return b.finish();
}

fn decodeScalar(b: *SsaBuilder, body: ssa.BlockId, src: ValueId, i: ValueId) !struct { ValueId, ValueId } {
    const continuation = try b.createBlock();
    const append = try b.createBlock();
    const one = try b.constU64(1);
    const lead = try b.load8(try b.gep(src, i, 1), 0);
    const ascii = try b.cmp(.cmp_ult, lead, try b.constU64(128));
    const two = try b.cmp(.cmp_ult, lead, try b.constU64(224));
    const three = try b.cmp(.cmp_ult, lead, try b.constU64(240));
    const multibyte_mask = try b.select(.u64, two, try b.constU64(31), try b.select(.u64, three, try b.constU64(15), try b.constU64(7)));
    const width = try b.select(.u64, ascii, one, try b.select(.u64, two, try b.constU64(2), try b.select(.u64, three, try b.constU64(3), try b.constU64(4))));
    const end = try b.add(i, width);
    try b.writeVar(2, body, try b.add(i, one));
    try b.writeVar(3, body, try b.select(.u64, ascii, lead, try b.bitAnd(lead, multibyte_mask)));
    try b.jump(continuation);
    b.switchToBlock(continuation);
    const pos = try b.readVar(2, continuation);
    const scalar = try b.readVar(3, continuation);
    const decode = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, pos, end), decode, append);
    try enter(b, decode);
    const next = try b.load8(try b.gep(src, pos, 1), 0);
    try b.writeVar(2, decode, try b.add(pos, one));
    try b.writeVar(3, decode, try b.bitOr(try b.shl(scalar, try b.constU64(6)), try b.bitAnd(next, try b.constU64(63))));
    try b.jump(continuation);
    try b.sealBlock(continuation);
    try enter(b, append);
    return .{ end, scalar };
}

/// Modes 0/1 skip whitespace/nonspace, 2 trims whitespace at end,
/// 3/4 trim a specified char at start/end. Return a UTF-8 byte boundary.
pub fn emitStrBoundary(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_str_boundary", &.{ .ptr, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const stop = try b.createBlock();
    const done = try b.createBlock();
    try enter(&b, entry);
    const src = try b.param(0);
    const len = try b.param(1);
    const mode = try b.param(2);
    const target = try b.param(3);
    const zero = try b.constU64(0);
    const trailing = try b.bitOr(try b.cmp(.cmp_eq, mode, try b.constU64(2)), try b.cmp(.cmp_eq, mode, try b.constU64(4)));
    try b.writeVar(0, entry, zero);
    try b.writeVar(1, entry, zero);
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(0, header);
    const last = try b.readVar(1, header);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    try enter(&b, body);
    const end, const scalar = try decodeScalar(&b, body, src, i);
    var ws = try b.cmp(.cmp_ule, try b.sub(scalar, try b.constU64(9)), try b.constU64(4));
    ws = try b.bitOr(ws, try b.cmp(.cmp_ule, try b.sub(scalar, try b.constU64(0x2000)), try b.constU64(10)));
    inline for (.{ 32, 0x85, 0xa0, 0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000 }) |cp|
        ws = try b.bitOr(ws, try b.cmp(.cmp_eq, scalar, try b.constU64(cp)));
    const matched = try b.select(.u64, try b.cmp(.cmp_ult, mode, try b.constU64(3)), try b.cmp(.cmp_ne, ws, try b.cmp(.cmp_eq, mode, try b.constU64(1))), try b.cmp(.cmp_eq, scalar, target));
    try b.writeVar(0, b.current_block, end);
    try b.writeVar(1, b.current_block, try b.select(.u64, matched, last, end));
    try b.branch(try b.bitOr(trailing, matched), header, stop);
    try b.sealBlock(header);
    try enter(&b, stop);
    try b.ret(i);
    try enter(&b, done);
    try b.ret(try b.select(.u64, trailing, last, len));
    return b.finish();
}

/// Match non-overlapping substrings. Empty patterns also match after the final scalar.
pub fn emitReplace(gpa: Allocator, extend: FnId, eq: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_replace", &.{ .ptr, .ptr, .u64, .ptr, .u64, .ptr, .u64 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const header = try b.createBlock();
    const compare = try b.createBlock();
    const hit = try b.createBlock();
    const copy = try b.createBlock();
    const scalar = try b.createBlock();
    const done = try b.createBlock();
    try enter(&b, entry);
    const out = try b.param(0);
    const src = try b.param(1);
    const len = try b.param(2);
    const needle = try b.param(3);
    const n = try b.param(4);
    const repl = try b.param(5);
    const r = try b.param(6);
    const zero = try b.constU64(0);
    inline for (.{ 0, 8, 16 }) |off| try b.store64(out, zero, off);
    try b.writeVar(0, entry, zero);
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(0, header);
    const p = try b.gep(src, i, 1);
    try b.branch(try b.cmp(.cmp_ule, n, try b.sub(len, i)), compare, copy);
    try enter(&b, compare);
    const matched = try b.call(eq, .u64, &.{ p, n, needle, n });
    try b.branch(matched, hit, copy);
    try enter(&b, hit);
    _ = try b.call(extend, .void, &.{ out, repl, r });
    try b.writeVar(0, hit, try b.add(i, n));
    try b.branch(try b.cmp(.cmp_eq, n, zero), copy, header);
    try enter(&b, copy);
    try b.branch(try b.cmp(.cmp_ult, i, len), scalar, done);
    try enter(&b, scalar);
    const end, _ = try decodeScalar(&b, scalar, src, i);
    _ = try b.call(extend, .void, &.{ out, p, try b.sub(end, i) });
    try b.writeVar(0, b.current_block, end);
    try b.jump(header);
    try b.sealBlock(header);
    try enter(&b, done);
    try b.ret(null);
    return b.finish();
}
