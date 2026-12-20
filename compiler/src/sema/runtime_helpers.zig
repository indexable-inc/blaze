//! Demand-driven, zero-libc SSA runtime helpers for Darwin ARM64.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa.zig");

const FnId = ssa.FnId;
const SsaBuilder = ssa.SsaBuilder;

/// Darwin ARM64 `SYS_mmap` = 197 (`PROT_READ|PROT_WRITE = 3`, `MAP_PRIVATE|MAP_ANON = 0x1002`).
const DARWIN_SYS_MMAP: u32 = 197;
const DARWIN_SYS_MUNMAP: u32 = 73;
const DARWIN_SYS_EXIT: u32 = 1;
const PROT_RW: u64 = 3;
const MAP_PRIVATE_ANON: u64 = 0x1002;

/// `fn __blaze_vec_reserve(vec_ptr: *mut Vec<u8>, extra: usize)`
/// `Vec<u8>` layout: `{ ptr: u64 @ 0, len: u64 @ 8, cap: u64 @ 16 }`.
pub fn emitVecReserve(gpa: Allocator) !ssa.Function {
    return reserve(gpa, false);
}

pub fn emitVecReserveElem(gpa: Allocator) !ssa.Function {
    return reserve(gpa, true);
}

fn reserve(gpa: Allocator, comptime generic: bool) !ssa.Function {
    var b = if (generic)
        try SsaBuilder.init(gpa, "__blaze_vec_reserve_elem", &.{ .ptr, .u64, .u64 }, .void)
    else
        try SsaBuilder.init(gpa, "__blaze_vec_reserve", &.{ .ptr, .u64 }, .void);
    defer b.deinit();

    const entry = try b.createBlock();
    const grow_blk = try b.createBlock();
    const oom_blk = try b.createBlock();
    const copy_hdr = try b.createBlock();
    const copy_body = try b.createBlock();
    const commit_blk = try b.createBlock();
    const done_blk = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const vec_ptr = try b.param(0);
    const stride = if (generic) try b.param(1) else try b.constU64(1);
    const extra = try b.param(if (generic) 2 else 1);
    const old_ptr = try b.load64(vec_ptr, 0);
    const old_len = try b.load64(vec_ptr, 8);
    const old_cap = try b.load64(vec_ptr, 16);
    const needed = try b.add(old_len, extra);
    const check = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, needed, old_len), oom_blk, check);
    b.switchToBlock(check);
    try b.sealBlock(check);
    if (generic) {
        // Zero-sized elements never require a backing mapping.
        const empty = try b.createBlock();
        const sized = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, stride, try b.constU64(0)), empty, sized);
        try enter(&b, empty);
        try b.store64(vec_ptr, try b.constU64(std.math.maxInt(u64)), 16);
        try b.jump(done_blk);
        try enter(&b, sized);
    }
    const fits = try b.cmp(.cmp_ule, needed, old_cap);
    try b.branch(fits, done_blk, grow_blk);

    b.switchToBlock(grow_blk);
    try b.sealBlock(grow_blk);
    const doubled = try b.add(old_cap, old_cap);
    const need_gt_dbl = try b.cmp(.cmp_ult, doubled, needed);
    const c1 = try b.select(.u64, need_gt_dbl, needed, doubled);
    const z = try b.constU64(0);
    const page = try b.constU64(4096);
    const min_cap = if (generic) try b.udiv(page, stride) else page;
    const new_cap = try b.select(.u64, try b.cmp(.cmp_ult, c1, min_cap), min_cap, c1);
    const bytes = try b.mul(new_cap, stride);
    const copy_len = try b.mul(old_len, stride);
    const map = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, try b.umulh(new_cap, stride), z), oom_blk, map);
    b.switchToBlock(map);
    try b.sealBlock(map);
    const prot = try b.constU64(PROT_RW);
    const flags = try b.constU64(MAP_PRIVATE_ANON);
    const neg1 = try b.constU64(std.math.maxInt(u64));
    const new_ptr = try b.syscall(DARWIN_SYS_MMAP, &.{ z, bytes, prot, flags, neg1, z });
    const failed = try b.bitOr(try b.cmp(.cmp_lt, new_ptr, z), try b.cmp(.cmp_ult, new_ptr, page));
    try b.writeVar(0, map, z);
    try b.branch(failed, oom_blk, copy_hdr);

    b.switchToBlock(oom_blk);
    try b.sealBlock(oom_blk);
    const oom_code = try b.constU64(102);
    _ = try b.syscall(DARWIN_SYS_EXIT, &.{oom_code});
    try b.ret(null);

    b.switchToBlock(copy_hdr);
    const cur_i = try b.readVar(0, copy_hdr);
    const has_more = try b.cmp(.cmp_ult, cur_i, copy_len);
    try b.branch(has_more, copy_body, commit_blk);

    b.switchToBlock(copy_body);
    try b.sealBlock(copy_body);
    const src_p = try b.gep(old_ptr, cur_i, 1);
    const dst_p = try b.gep(new_ptr, cur_i, 1);
    const byte_v = try b.load8(src_p, 0);
    try b.store8(dst_p, byte_v, 0);
    const one = try b.constU64(1);
    try b.writeVar(0, copy_body, try b.add(cur_i, one));
    try b.jump(copy_hdr);
    try b.sealBlock(copy_hdr);

    b.switchToBlock(commit_blk);
    try b.sealBlock(commit_blk);
    try b.store64(vec_ptr, new_ptr, 0);
    try b.store64(vec_ptr, new_cap, 16);
    const release = try b.createBlock();
    const mapped = try b.bitAnd(try b.cmp(.cmp_ne, old_cap, z), try b.cmp(.cmp_ne, old_ptr, z));
    try b.branch(mapped, release, done_blk);
    try enter(&b, release);
    const old_bytes = if (generic) try b.mul(old_cap, stride) else old_cap;
    _ = try b.syscall(DARWIN_SYS_MUNMAP, &.{ old_ptr, old_bytes });
    try b.jump(done_blk);

    b.switchToBlock(done_blk);
    try b.sealBlock(done_blk);
    try b.ret(null);

    return b.finish();
}

/// `fn __blaze_vec_push(vec_ptr: *mut Vec<u8>, byte: u8)`
pub fn emitVecPush(gpa: Allocator, reserve_fn_id: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_vec_push", &.{ .ptr, .u64 }, .void);
    defer b.deinit();

    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);

    const vec_ptr = try b.param(0);
    const byte_v = try b.param(1);
    const one = try b.constU64(1);
    _ = try b.call(reserve_fn_id, .void, &.{ vec_ptr, one });
    const ptr = try b.load64(vec_ptr, 0);
    const len = try b.load64(vec_ptr, 8);
    const dst = try b.gep(ptr, len, 1);
    try b.store8(dst, byte_v, 0);
    try b.store64(vec_ptr, try b.add(len, one), 8);
    try b.ret(null);

    return b.finish();
}

/// `fn __blaze_vec_extend(vec_ptr: *mut Vec<u8>, src_ptr: *const u8, src_len: usize)`
pub fn emitVecExtend(gpa: Allocator, reserve_fn_id: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_vec_extend", &.{ .ptr, .ptr, .u64 }, .void);
    defer b.deinit();

    const entry = try b.createBlock();
    const copy_init = try b.createBlock();
    const copy_hdr = try b.createBlock();
    const copy_body = try b.createBlock();
    const commit_blk = try b.createBlock();
    const done_blk = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const vec_ptr = try b.param(0);
    const src_ptr = try b.param(1);
    const src_len = try b.param(2);
    const z = try b.constU64(0);
    const is_empty = try b.cmp(.cmp_eq, src_len, z);
    try b.branch(is_empty, done_blk, copy_init);

    b.switchToBlock(copy_init);
    try b.sealBlock(copy_init);
    _ = try b.call(reserve_fn_id, .void, &.{ vec_ptr, src_len });
    const ptr = try b.load64(vec_ptr, 0);
    const old_len = try b.load64(vec_ptr, 8);
    const dst_base = try b.gep(ptr, old_len, 1);
    try b.writeVar(0, copy_init, z);
    try b.jump(copy_hdr);

    b.switchToBlock(copy_hdr);
    const cur_i = try b.readVar(0, copy_hdr);
    const more = try b.cmp(.cmp_ult, cur_i, src_len);
    try b.branch(more, copy_body, commit_blk);

    b.switchToBlock(copy_body);
    try b.sealBlock(copy_body);
    const sp = try b.gep(src_ptr, cur_i, 1);
    const dp = try b.gep(dst_base, cur_i, 1);
    const bv = try b.load8(sp, 0);
    try b.store8(dp, bv, 0);
    const one = try b.constU64(1);
    try b.writeVar(0, copy_body, try b.add(cur_i, one));
    try b.jump(copy_hdr);
    try b.sealBlock(copy_hdr);

    b.switchToBlock(commit_blk);
    try b.sealBlock(commit_blk);
    try b.store64(vec_ptr, try b.add(old_len, src_len), 8);
    try b.jump(done_blk);

    b.switchToBlock(done_blk);
    try b.sealBlock(done_blk);
    try b.ret(null);

    return b.finish();
}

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

pub const DARWIN_SYS_READ = 3;
pub const DARWIN_SYS_WRITE = 4;
pub const DARWIN_SYS_OPEN = 5;
pub const DARWIN_SYS_CLOSE = 6;
pub const DARWIN_SYS_STAT64 = 338;
pub const DARWIN_SYS_FSTAT64 = 339;
pub const DARWIN_SYS_GETDIRENTRIES64 = 344;

const ValueId = ssa.ValueId;

fn enter(b: *SsaBuilder, block: ssa.BlockId) !void {
    b.switchToBlock(block);
    try b.sealBlock(block);
}

fn ioErr(b: *SsaBuilder, out: ValueId, errno: ValueId) !void {
    try b.store64(out, try b.constU64(1), 0);
    try b.store64(out, errno, 8);
    try b.ret(null);
}

/// Leave the builder in the success block, with ownership of the descriptor.
fn openPath(b: *SsaBuilder, out: ValueId, comptime writing: bool) !ValueId {
    const path = try b.param(1);
    const len = try b.param(2);
    const zero = try b.constU64(0);
    const buf = try b.stackAlloc(4096, 8);
    const too_long = try b.createBlock();
    const valid = try b.createBlock();
    const invalid = try b.createBlock();
    const init = try b.createBlock();
    const loop = try b.createBlock();
    const copy = try b.createBlock();
    const open = try b.createBlock();
    const failed = try b.createBlock();
    const success = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, len, try b.constU64(4096)), valid, too_long);
    try enter(b, too_long);
    try ioErr(b, out, try b.constU64(63)); // ENAMETOOLONG
    try enter(b, valid);
    const nul = try b.memchr(path, zero, len);
    try b.branch(try b.cmp(.cmp_ult, nul, len), invalid, init);
    try enter(b, invalid);
    try ioErr(b, out, try b.constU64(22)); // EINVAL
    try enter(b, init);
    try b.writeVar(0, init, zero);
    try b.jump(loop);
    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const dst = try b.gep(buf, i, 1);
    try b.branch(try b.cmp(.cmp_ult, i, len), copy, open);
    try enter(b, copy);
    try b.store8(dst, try b.load8(try b.gep(path, i, 1), 0), 0);
    try b.writeVar(0, copy, try b.add(i, try b.constU64(1)));
    try b.jump(loop);
    try b.sealBlock(loop);
    try enter(b, open);
    try b.store8(dst, zero, 0);
    const flags = try b.constU64(if (writing) 0x601 else 0);
    const mode = try b.constU64(if (writing) 0o644 else 0);
    const fd = try b.syscall(DARWIN_SYS_OPEN, &.{ buf, flags, mode });
    try b.branch(try b.cmp(.cmp_lt, fd, zero), failed, success);
    try enter(b, failed);
    try ioErr(b, out, try b.sub(zero, fd));
    try enter(b, success);
    return fd;
}

fn finishIo(b: *SsaBuilder, out: ValueId, fd: ?ValueId) !void {
    const zero = try b.constU64(0);
    if (fd) |owned| {
        const rc = try b.syscall(DARWIN_SYS_CLOSE, &.{owned});
        const err = try b.createBlock();
        const ok = try b.createBlock();
        try b.branch(try b.cmp(.cmp_lt, rc, zero), err, ok);
        try enter(b, err);
        try ioErr(b, out, try b.sub(zero, rc));
        try enter(b, ok);
    }
    try b.store64(out, zero, 0);
    try b.ret(null);
}

pub fn emitFsRead(gpa: Allocator, vec_reserve_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_fs_read", &.{ .ptr, .ptr, .u64 }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const fd = try openPath(&b, out, false);
    const zero = try b.constU64(0);
    const page = try b.constU64(4096);
    const vec = try b.gep(out, try b.constU64(8), 1);
    inline for (.{ 0, 8, 16 }) |off| try b.store64(vec, zero, off);
    comptime {
        if (@import("builtin").os.tag == .macos) {
            std.debug.assert(@offsetOf(std.c.Stat, "size") == 96 and @sizeOf(std.c.Stat) == 144);
        }
    }
    const stat = try b.stackAlloc(144, 8);
    const rc = try b.syscall(DARWIN_SYS_FSTAT64, &.{ fd, stat });
    const stat_err = try b.createBlock();
    const init = try b.createBlock();
    const loop = try b.createBlock();
    const fail = try b.createBlock();
    const advance = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, rc, zero), stat_err, init);
    try enter(&b, stat_err);
    _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
    try ioErr(&b, out, try b.sub(zero, rc));
    try enter(&b, init);
    const size = try b.load64(stat, 96);
    // Leave one byte for the EOF probe. Nonnegative off_t fits in 63 bits,
    // so adding one as u64 cannot overflow. Negative hints use one page.
    const hint = try b.select(.u64, try b.cmp(.cmp_lt, size, zero), zero, size);
    const with_probe = try b.add(hint, try b.constU64(1));
    const initial = try b.select(.u64, try b.cmp(.cmp_ult, with_probe, page), page, with_probe);
    _ = try b.call(vec_reserve_fn, .void, &.{ vec, initial });
    try b.jump(loop);
    b.switchToBlock(loop);
    _ = try b.call(vec_reserve_fn, .void, &.{ vec, try b.constU64(1) });
    const len = try b.load64(vec, 8);
    const ptr = try b.gep(try b.load64(vec, 0), len, 1);
    const avail = try b.sub(try b.load64(vec, 16), len);
    const n = try b.syscall(DARWIN_SYS_READ, &.{ fd, ptr, try ioChunk(&b, avail) });
    try b.branch(try b.cmp(.cmp_lt, n, zero), fail, advance);
    try enter(&b, fail);
    _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
    try ioErr(&b, out, try b.sub(zero, n));
    try enter(&b, advance);
    try b.store64(vec, try b.add(len, n), 8);
    try b.branch(try b.cmp(.cmp_eq, n, zero), done, loop);
    try b.sealBlock(loop);
    try enter(&b, done);
    try finishIo(&b, out, fd);
    return b.finish();
}

// Darwin rejects read/write counts larger than INT_MAX.
fn ioChunk(b: *SsaBuilder, len: ValueId) !ValueId {
    const max = try b.constU64(std.math.maxInt(i32));
    return b.select(.u64, try b.cmp(.cmp_ult, len, max), len, max);
}

pub fn emitFsWrite(gpa: Allocator) !ssa.Function {
    return writeAll(gpa, true);
}

pub fn emitFdWriteAll(gpa: Allocator) !ssa.Function {
    return writeAll(gpa, false);
}

fn writeAll(gpa: Allocator, comptime owned: bool) !ssa.Function {
    var b = if (owned)
        try SsaBuilder.init(gpa, "__blaze_fs_write", &.{ .ptr, .ptr, .u64, .ptr, .u64 }, .void)
    else
        try SsaBuilder.init(gpa, "__blaze_fd_write_all", &.{ .ptr, .u64, .ptr, .u64 }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const ptr = try b.param(if (owned) 3 else 2);
    const len = try b.param(if (owned) 4 else 3);
    const fd = if (owned) try openPath(&b, out, true) else try b.param(1);
    const zero = try b.constU64(0);
    const init = try b.createBlock();
    const loop = try b.createBlock();
    const write = try b.createBlock();
    const fail = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(init);
    try enter(&b, init);
    try b.writeVar(1, init, zero);
    try b.jump(loop);
    b.switchToBlock(loop);
    const off = try b.readVar(1, loop);
    try b.branch(try b.cmp(.cmp_ult, off, len), write, done);
    try enter(&b, write);
    const n = try b.syscall(DARWIN_SYS_WRITE, &.{ fd, try b.gep(ptr, off, 1), try ioChunk(&b, try b.sub(len, off)) });
    try b.writeVar(1, write, try b.add(off, n));
    try b.branch(try b.cmp(.cmp_le, n, zero), fail, loop);
    try b.sealBlock(loop);
    try enter(&b, fail);
    if (owned) _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
    // A zero-byte write on a nonempty slice cannot make progress.
    try ioErr(&b, out, try b.select(.u64, try b.cmp(.cmp_eq, n, zero), try b.constU64(5), try b.sub(zero, n)));
    try enter(&b, done);
    try finishIo(&b, out, if (owned) fd else null);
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

/// `fn __blaze_box_alloc(byte_len: usize) -> *mut u8`
/// Allocates `max(byte_len, 8)` bytes via Darwin anonymous `SYS_mmap` (for `Box::new`).
pub fn emitBoxAlloc(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_box_alloc", &.{.u64}, .ptr);
    defer b.deinit();
    const entry = try b.createBlock();
    const oom = try b.createBlock();
    const ok = try b.createBlock();
    try enter(&b, entry);
    const req = try b.param(0);
    const zero = try b.constU64(0);
    const page = try b.constU64(4096);
    const bytes = try b.select(.u64, try b.cmp(.cmp_ult, req, page), page, req);
    const prot = try b.constU64(PROT_RW);
    const flags = try b.constU64(MAP_PRIVATE_ANON);
    const neg1 = try b.constU64(std.math.maxInt(u64));
    const ptr = try b.syscall(DARWIN_SYS_MMAP, &.{ zero, bytes, prot, flags, neg1, zero });
    const failed = try b.bitOr(try b.cmp(.cmp_lt, ptr, zero), try b.cmp(.cmp_ult, ptr, page));
    try b.branch(failed, oom, ok);
    try enter(&b, oom);
    _ = try b.syscall(DARWIN_SYS_EXIT, &.{try b.constU64(102)});
    try b.ret(zero);
    try enter(&b, ok);
    try b.ret(ptr);
    return b.finish();
}

/// `fn __blaze_args_next(sret_opt_string: *mut Option<String>, args_ptr: *mut __Args)`
/// `__Args` layout: `{ argc: u64 @ 0, argv: *const *const u8 @ 8, idx: u64 @ 16 }`.
/// Reads Darwin `argv[idx]`, measures NUL-terminated length, copies into an owned `String`,
/// increments `idx`, and writes `Some(String)` or `None` into `sret_opt_string`.
pub fn emitArgsNext(gpa: Allocator, vec_reserve_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_args_next", &.{ .ptr, .ptr }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const none_blk = try b.createBlock();
    const some_blk = try b.createBlock();
    const len_hdr = try b.createBlock();
    const len_body = try b.createBlock();
    const alloc_blk = try b.createBlock();
    const reserve_blk = try b.createBlock();
    const copy_hdr = try b.createBlock();
    const copy_body = try b.createBlock();
    const done_blk = try b.createBlock();

    try enter(&b, entry);
    const out = try b.param(0);
    const args = try b.param(1);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const argc = try b.load64(args, 0);
    const argv = try b.load64(args, 8);
    const idx = try b.load64(args, 16);
    const has_more = try b.bitAnd(try b.cmp(.cmp_ult, idx, argc), try b.cmp(.cmp_ne, argv, zero));
    try b.branch(has_more, some_blk, none_blk);

    try enter(&b, some_blk);
    try b.store64(args, try b.add(idx, one), 16);
    const cstr = try b.load64(try b.gep(argv, idx, 8), 0);
    try b.writeVar(0, some_blk, zero);
    try b.branch(try b.cmp(.cmp_eq, cstr, zero), none_blk, len_hdr);

    try enter(&b, none_blk);
    try b.store64(out, zero, 0);
    try b.ret(null);

    b.switchToBlock(len_hdr);
    const n = try b.readVar(0, len_hdr);
    const ch = try b.load8(try b.gep(cstr, n, 1), 0);
    try b.branch(try b.cmp(.cmp_eq, ch, zero), alloc_blk, len_body);

    try enter(&b, len_body);
    try b.writeVar(0, len_body, try b.add(n, one));
    try b.jump(len_hdr);
    try b.sealBlock(len_hdr);

    try enter(&b, alloc_blk);
    const str_slot = try b.gep(out, try b.constU64(8), 1);
    inline for (.{ 0, 8, 16 }) |off| try b.store64(str_slot, zero, off);
    const non_empty = try b.cmp(.cmp_ne, n, zero);
    try b.branch(non_empty, reserve_blk, done_blk);

    try enter(&b, reserve_blk);
    _ = try b.call(vec_reserve_fn, .void, &.{ str_slot, n });
    const dst = try b.load64(str_slot, 0);
    try b.writeVar(1, reserve_blk, zero);
    try b.jump(copy_hdr);

    b.switchToBlock(copy_hdr);
    const ci = try b.readVar(1, copy_hdr);
    try b.branch(try b.cmp(.cmp_ult, ci, n), copy_body, done_blk);

    try enter(&b, copy_body);
    const bv = try b.load8(try b.gep(cstr, ci, 1), 0);
    try b.store8(try b.gep(dst, ci, 1), bv, 0);
    try b.writeVar(1, copy_body, try b.add(ci, one));
    try b.jump(copy_hdr);
    try b.sealBlock(copy_hdr);

    try enter(&b, done_blk);
    try b.store64(str_slot, n, 8);
    try b.store64(out, one, 0);
    try b.ret(null);
    return b.finish();
}

/// Helper: copies `(path, len)` into a NUL-terminated 4096B stack buffer, validating length and NUL bytes.
fn copyCPath(b: *SsaBuilder, out: ValueId, path: ValueId, len: ValueId) !ValueId {
    const zero = try b.constU64(0);
    const buf = try b.stackAlloc(4096, 8);
    const too_long = try b.createBlock();
    const valid = try b.createBlock();
    const invalid = try b.createBlock();
    const init = try b.createBlock();
    const loop = try b.createBlock();
    const copy = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, len, try b.constU64(4096)), valid, too_long);
    try enter(b, too_long);
    try ioErr(b, out, try b.constU64(63)); // ENAMETOOLONG
    try enter(b, valid);
    const nul = try b.memchr(path, zero, len);
    try b.branch(try b.cmp(.cmp_ult, nul, len), invalid, init);
    try enter(b, invalid);
    try ioErr(b, out, try b.constU64(22)); // EINVAL
    try enter(b, init);
    try b.writeVar(0, init, zero);
    try b.jump(loop);
    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const dst = try b.gep(buf, i, 1);
    try b.branch(try b.cmp(.cmp_ult, i, len), copy, done);
    try enter(b, copy);
    try b.store8(dst, try b.load8(try b.gep(path, i, 1), 0), 0);
    try b.writeVar(0, copy, try b.add(i, try b.constU64(1)));
    try b.jump(loop);
    try b.sealBlock(loop);
    try enter(b, done);
    try b.store8(dst, zero, 0);
    return buf;
}

/// `fn __blaze_fs_metadata(sret: *mut Result<Metadata, u64>, path_ptr: *const u8, path_len: usize)`
/// Calls Darwin `SYS_stat64` (338). Writes `tag=0`, `st_mode @ 8`, `st_size @ 16` on success.
pub fn emitFsMetadata(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_fs_metadata", &.{ .ptr, .ptr, .u64 }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const path = try b.param(1);
    const len = try b.param(2);
    const zero = try b.constU64(0);
    const cpath = try copyCPath(&b, out, path, len);
    const stat = try b.stackAlloc(144, 8);
    const rc = try b.syscall(DARWIN_SYS_STAT64, &.{ cpath, stat });
    const fail = try b.createBlock();
    const ok = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, rc, zero), fail, ok);
    try enter(&b, fail);
    try ioErr(&b, out, try b.sub(zero, rc));
    try enter(&b, ok);
    const mode = try b.bitAnd(try b.load32(stat, 4), try b.constU64(0xFFFF));
    const size = try b.load64(stat, 96);
    try b.store64(out, zero, 0);
    try b.store64(out, mode, 8);
    try b.store64(out, size, 16);
    try b.ret(null);
    return b.finish();
}

/// `fn __blaze_fs_read_dir(sret: *mut Result<ReadDir, u64>, path_ptr: *const u8, path_len: usize)`
/// Opens directory via Darwin `SYS_open(O_RDONLY | O_DIRECTORY)`, reads all entries via
/// `SYS_getdirentries64` (344), skips `.` and `..`, builds `DirEntry` records (40 bytes each:
/// `{ path_ptr @ 0, path_len @ 8, path_cap @ 16, name_off @ 24, d_type @ 32 }`), and closes `fd`.
pub fn emitFsReadDir(gpa: Allocator, vec_reserve_elem_fn: FnId, vec_reserve_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_fs_read_dir", &.{ .ptr, .ptr, .u64 }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const dir_ptr = try b.param(1);
    const dir_len = try b.param(2);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const cpath = try copyCPath(&b, out, dir_ptr, dir_len);

    // O_RDONLY | O_DIRECTORY = 0x100000 on Darwin.
    const fd = try b.syscall(DARWIN_SYS_OPEN, &.{ cpath, try b.constU64(0x100000), zero });
    const open_fail = try b.createBlock();
    const open_ok = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, fd, zero), open_fail, open_ok);
    try enter(&b, open_fail);
    try ioErr(&b, out, try b.sub(zero, fd));

    try enter(&b, open_ok);
    // ReadDir at `out + 8`: { ptr @ 0, len @ 8, cap @ 16, idx @ 24 }.
    const rd = try b.gep(out, try b.constU64(8), 1);
    inline for (.{ 0, 8, 16, 24 }) |off| try b.store64(rd, zero, off);

    // Strip trailing `/` from dir_len if len > 1 so joined paths never double-slash.
    const has_slash_blk = try b.createBlock();
    const no_slash_blk = try b.createBlock();
    const prep_loop = try b.createBlock();
    const gt1 = try b.cmp(.cmp_ult, one, dir_len);
    try b.branch(gt1, has_slash_blk, no_slash_blk);
    try enter(&b, has_slash_blk);
    const last_b = try b.load8(try b.gep(dir_ptr, try b.sub(dir_len, one), 1), 0);
    const trim_len = try b.select(.u64, try b.cmp(.cmp_eq, last_b, try b.constU64('/')), try b.sub(dir_len, one), dir_len);
    try b.writeVar(5, has_slash_blk, trim_len);
    try b.jump(prep_loop);
    try enter(&b, no_slash_blk);
    try b.writeVar(5, no_slash_blk, dir_len);
    try b.jump(prep_loop);

    try enter(&b, prep_loop);
    const clean_dir_len = try b.readVar(5, prep_loop);
    const buf = try b.stackAlloc(4096, 8);
    const basep = try b.stackAlloc(8, 8);
    try b.store64(basep, zero, 0);

    const read_hdr = try b.createBlock();
    const read_fail = try b.createBlock();
    const read_done = try b.createBlock();
    const parse_hdr = try b.createBlock();
    const parse_entry = try b.createBlock();
    const check_dot = try b.createBlock();
    const check_dotdot = try b.createBlock();
    const keep_entry = try b.createBlock();
    const copy_dir_hdr = try b.createBlock();
    const copy_dir_body = try b.createBlock();
    const write_sep = try b.createBlock();
    const copy_name_hdr = try b.createBlock();
    const copy_name_body = try b.createBlock();
    const commit_entry = try b.createBlock();
    const next_entry = try b.createBlock();

    try b.jump(read_hdr);
    b.switchToBlock(read_hdr);
    const nread = try b.syscall(DARWIN_SYS_GETDIRENTRIES64, &.{ fd, buf, try b.constU64(4096), basep });
    const neg = try b.cmp(.cmp_lt, nread, zero);
    const check_eof = try b.createBlock();
    try b.branch(neg, read_fail, check_eof);

    try enter(&b, read_fail);
    _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
    try ioErr(&b, out, try b.sub(zero, nread));

    try enter(&b, check_eof);
    try b.writeVar(1, check_eof, zero); // off = 0
    try b.branch(try b.cmp(.cmp_eq, nread, zero), read_done, parse_hdr);

    b.switchToBlock(parse_hdr);
    const off = try b.readVar(1, parse_hdr);
    try b.branch(try b.cmp(.cmp_ult, off, nread), parse_entry, read_hdr);

    try enter(&b, parse_entry);
    const ent = try b.gep(buf, off, 1);
    const reclen_lo = try b.load8(ent, 16);
    const reclen_hi = try b.load8(ent, 17);
    const reclen = try b.bitOr(reclen_lo, try b.shl(reclen_hi, try b.constU64(8)));
    const namlen_lo = try b.load8(ent, 18);
    const namlen_hi = try b.load8(ent, 19);
    const namlen = try b.bitOr(namlen_lo, try b.shl(namlen_hi, try b.constU64(8)));
    const dtype = try b.load8(ent, 20);
    const name_ptr = try b.gep(ent, try b.constU64(21), 1);
    // Stop on zero reclen to prevent infinite loop.
    try b.branch(try b.cmp(.cmp_eq, reclen, zero), read_hdr, check_dot);

    // Skip "." and ".."
    try enter(&b, check_dot);
    const b0 = try b.load8(name_ptr, 0);
    const is_dot = try b.bitAnd(try b.cmp(.cmp_eq, namlen, one), try b.cmp(.cmp_eq, b0, try b.constU64('.')));
    try b.branch(is_dot, next_entry, check_dotdot);

    try enter(&b, check_dotdot);
    const b1 = try b.load8(name_ptr, 1);
    const is_dotdot = try b.bitAnd(
        try b.cmp(.cmp_eq, namlen, try b.constU64(2)),
        try b.bitAnd(try b.cmp(.cmp_eq, b0, try b.constU64('.')), try b.cmp(.cmp_eq, b1, try b.constU64('.'))),
    );
    try b.branch(is_dotdot, next_entry, keep_entry);

    try enter(&b, keep_entry);
    // Reserve 1 DirEntry slot (40 bytes) in `rd`.
    _ = try b.call(vec_reserve_elem_fn, .void, &.{ rd, try b.constU64(40), one });
    const rd_ptr = try b.load64(rd, 0);
    const rd_len = try b.load64(rd, 8);
    const slot = try b.gep(rd_ptr, rd_len, 40);
    inline for (.{ 0, 8, 16, 24, 32 }) |soff| try b.store64(slot, zero, soff);
    // Compute full path length: clean_dir_len + 1 ('/') + namlen (or just namlen if clean_dir_len == 0)
    const add_sep = try b.cmp(.cmp_ne, clean_dir_len, zero);
    const sep_bytes = try b.select(.u64, add_sep, one, zero);
    const name_off = try b.add(clean_dir_len, sep_bytes);
    const total_len = try b.add(name_off, namlen);
    _ = try b.call(vec_reserve_fn, .void, &.{ slot, total_len });
    const dst_buf = try b.load64(slot, 0);
    try b.writeVar(2, keep_entry, zero);
    try b.jump(copy_dir_hdr);

    b.switchToBlock(copy_dir_hdr);
    const di = try b.readVar(2, copy_dir_hdr);
    try b.branch(try b.cmp(.cmp_ult, di, clean_dir_len), copy_dir_body, write_sep);

    try enter(&b, copy_dir_body);
    try b.store8(try b.gep(dst_buf, di, 1), try b.load8(try b.gep(dir_ptr, di, 1), 0), 0);
    try b.writeVar(2, copy_dir_body, try b.add(di, one));
    try b.jump(copy_dir_hdr);
    try b.sealBlock(copy_dir_hdr);

    try enter(&b, write_sep);
    const put_sep = try b.createBlock();
    const after_sep = try b.createBlock();
    try b.branch(add_sep, put_sep, after_sep);
    try enter(&b, put_sep);
    try b.store8(try b.gep(dst_buf, clean_dir_len, 1), try b.constU64('/'), 0);
    try b.jump(after_sep);
    try enter(&b, after_sep);
    try b.writeVar(3, after_sep, zero);
    try b.jump(copy_name_hdr);

    b.switchToBlock(copy_name_hdr);
    const ni = try b.readVar(3, copy_name_hdr);
    try b.branch(try b.cmp(.cmp_ult, ni, namlen), copy_name_body, commit_entry);

    try enter(&b, copy_name_body);
    try b.store8(try b.gep(dst_buf, try b.add(name_off, ni), 1), try b.load8(try b.gep(name_ptr, ni, 1), 0), 0);
    try b.writeVar(3, copy_name_body, try b.add(ni, one));
    try b.jump(copy_name_hdr);
    try b.sealBlock(copy_name_hdr);

    try enter(&b, commit_entry);
    try b.store64(slot, total_len, 8);
    try b.store64(slot, name_off, 24);
    try b.store64(slot, dtype, 32);
    try b.store64(rd, try b.add(rd_len, one), 8);
    try b.jump(next_entry);

    try enter(&b, next_entry);
    try b.writeVar(1, next_entry, try b.add(off, reclen));
    try b.jump(parse_hdr);
    try b.sealBlock(parse_hdr);
    try b.sealBlock(read_hdr);

    try enter(&b, read_done);
    try finishIo(&b, out, fd);
    return b.finish();
}

/// `fn __blaze_fmt_u64(vec_ptr: *mut String, val: u64)` — appends ASCII decimal digits.
pub fn emitFmtU64(gpa: Allocator, vec_push_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_fmt_u64", &.{ .ptr, .u64 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const zero_blk = try b.createBlock();
    const loop_hdr = try b.createBlock();
    const loop_body = try b.createBlock();
    const emit_hdr = try b.createBlock();
    const emit_body = try b.createBlock();
    const done = try b.createBlock();

    try enter(&b, entry);
    const vec = try b.param(0);
    const val = try b.param(1);
    const z = try b.constU64(0);
    const one = try b.constU64(1);
    const ten = try b.constU64(10);
    const c0 = try b.constU64('0');
    const tmp = try b.stackAlloc(24, 8);
    try b.writeVar(0, entry, val);
    try b.writeVar(1, entry, z);
    try b.branch(try b.cmp(.cmp_eq, val, z), zero_blk, loop_hdr);

    try enter(&b, zero_blk);
    _ = try b.call(vec_push_fn, .void, &.{ vec, c0 });
    try b.jump(done);

    b.switchToBlock(loop_hdr);
    const cur = try b.readVar(0, loop_hdr);
    const cnt = try b.readVar(1, loop_hdr);
    try b.branch(try b.cmp(.cmp_ne, cur, z), loop_body, emit_hdr);

    try enter(&b, loop_body);
    const digit = try b.urem(cur, ten);
    try b.store8(try b.gep(tmp, cnt, 1), try b.add(digit, c0), 0);
    try b.writeVar(0, loop_body, try b.udiv(cur, ten));
    try b.writeVar(1, loop_body, try b.add(cnt, one));
    try b.jump(loop_hdr);
    try b.sealBlock(loop_hdr);

    b.switchToBlock(emit_hdr);
    const rem = try b.readVar(1, emit_hdr);
    try b.branch(try b.cmp(.cmp_ne, rem, z), emit_body, done);

    try enter(&b, emit_body);
    const next_rem = try b.sub(rem, one);
    const ch = try b.load8(try b.gep(tmp, next_rem, 1), 0);
    _ = try b.call(vec_push_fn, .void, &.{ vec, ch });
    try b.writeVar(1, emit_body, next_rem);
    try b.jump(emit_hdr);
    try b.sealBlock(emit_hdr);

    try enter(&b, done);
    try b.ret(null);
    return b.finish();
}

/// `fn __blaze_fmt_i64(vec_ptr: *mut String, val: i64)` — appends signed ASCII decimal digits.
pub fn emitFmtI64(gpa: Allocator, fmt_u64_fn: FnId, vec_push_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_fmt_i64", &.{ .ptr, .u64 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const neg_blk = try b.createBlock();
    const pos_blk = try b.createBlock();
    const done = try b.createBlock();
    try enter(&b, entry);
    const vec = try b.param(0);
    const val = try b.param(1);
    const z = try b.constU64(0);
    try b.branch(try b.cmp(.cmp_lt, val, z), neg_blk, pos_blk);
    try enter(&b, neg_blk);
    _ = try b.call(vec_push_fn, .void, &.{ vec, try b.constU64('-') });
    _ = try b.call(fmt_u64_fn, .void, &.{ vec, try b.sub(z, val) });
    try b.jump(done);
    try enter(&b, pos_blk);
    _ = try b.call(fmt_u64_fn, .void, &.{ vec, val });
    try b.jump(done);
    try enter(&b, done);
    try b.ret(null);
    return b.finish();
}

/// `fn __blaze_bstr_escape(sret_string: *mut String, ptr: *const u8, len: usize)`
/// Implements `bstr::ByteSlice::escape_bytes`: escapes `\0`, `\t`, `\r`, `\n`, `\\`, and
/// non-printable ASCII / non-UTF-8 bytes as `\xHH` (uppercase hex).
pub fn emitBstrEscape(gpa: Allocator, vec_push_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_bstr_escape", &.{ .ptr, .ptr, .u64 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const body = try b.createBlock();
    const esc_nul = try b.createBlock();
    const chk_tab = try b.createBlock();
    const esc_tab = try b.createBlock();
    const chk_nl = try b.createBlock();
    const esc_nl = try b.createBlock();
    const chk_cr = try b.createBlock();
    const esc_cr = try b.createBlock();
    const chk_bs = try b.createBlock();
    const esc_bs = try b.createBlock();
    const chk_ascii = try b.createBlock();
    const emit_raw = try b.createBlock();
    const emit_hex = try b.createBlock();
    const step = try b.createBlock();
    const done = try b.createBlock();

    try enter(&b, entry);
    const out = try b.param(0);
    const ptr = try b.param(1);
    const len = try b.param(2);
    const z = try b.constU64(0);
    const one = try b.constU64(1);
    const bs = try b.constU64('\\');
    inline for (.{ 0, 8, 16 }) |off| try b.store64(out, z, off);
    try b.writeVar(0, entry, z);
    try b.jump(loop);

    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);

    try enter(&b, body);
    const ch = try b.load8(try b.gep(ptr, i, 1), 0);
    try b.branch(try b.cmp(.cmp_eq, ch, z), esc_nul, chk_tab);

    try enter(&b, esc_nul);
    _ = try b.call(vec_push_fn, .void, &.{ out, bs });
    _ = try b.call(vec_push_fn, .void, &.{ out, try b.constU64('0') });
    try b.jump(step);

    try enter(&b, chk_tab);
    try b.branch(try b.cmp(.cmp_eq, ch, try b.constU64('\t')), esc_tab, chk_nl);
    try enter(&b, esc_tab);
    _ = try b.call(vec_push_fn, .void, &.{ out, bs });
    _ = try b.call(vec_push_fn, .void, &.{ out, try b.constU64('t') });
    try b.jump(step);

    try enter(&b, chk_nl);
    try b.branch(try b.cmp(.cmp_eq, ch, try b.constU64('\n')), esc_nl, chk_cr);
    try enter(&b, esc_nl);
    _ = try b.call(vec_push_fn, .void, &.{ out, bs });
    _ = try b.call(vec_push_fn, .void, &.{ out, try b.constU64('n') });
    try b.jump(step);

    try enter(&b, chk_cr);
    try b.branch(try b.cmp(.cmp_eq, ch, try b.constU64('\r')), esc_cr, chk_bs);
    try enter(&b, esc_cr);
    _ = try b.call(vec_push_fn, .void, &.{ out, bs });
    _ = try b.call(vec_push_fn, .void, &.{ out, try b.constU64('r') });
    try b.jump(step);

    try enter(&b, chk_bs);
    try b.branch(try b.cmp(.cmp_eq, ch, bs), esc_bs, chk_ascii);
    try enter(&b, esc_bs);
    _ = try b.call(vec_push_fn, .void, &.{ out, bs });
    _ = try b.call(vec_push_fn, .void, &.{ out, bs });
    try b.jump(step);

    try enter(&b, chk_ascii);
    const ge20 = try b.cmp(.cmp_ule, try b.constU64(0x20), ch);
    const le7e = try b.cmp(.cmp_ule, ch, try b.constU64(0x7e));
    try b.branch(try b.bitAnd(ge20, le7e), emit_raw, emit_hex);

    try enter(&b, emit_raw);
    _ = try b.call(vec_push_fn, .void, &.{ out, ch });
    try b.jump(step);

    try enter(&b, emit_hex);
    _ = try b.call(vec_push_fn, .void, &.{ out, bs });
    _ = try b.call(vec_push_fn, .void, &.{ out, try b.constU64('x') });
    const hi = try b.lsr(ch, try b.constU64(4));
    const lo = try b.bitAnd(ch, try b.constU64(0xF));
    const ten = try b.constU64(10);
    const c0 = try b.constU64('0');
    const cA = try b.constU64('A' - 10);
    const hi_c = try b.select(.u64, try b.cmp(.cmp_ult, hi, ten), try b.add(hi, c0), try b.add(hi, cA));
    const lo_c = try b.select(.u64, try b.cmp(.cmp_ult, lo, ten), try b.add(lo, c0), try b.add(lo, cA));
    _ = try b.call(vec_push_fn, .void, &.{ out, hi_c });
    _ = try b.call(vec_push_fn, .void, &.{ out, lo_c });
    try b.jump(step);

    try enter(&b, step);
    try b.writeVar(0, step, try b.add(i, one));
    try b.jump(loop);
    try b.sealBlock(loop);

    try enter(&b, done);
    try b.ret(null);
    return b.finish();
}

/// Helper: decodes ASCII hex digit byte -> 0..15, or 255 if invalid.
fn decodeHexDigit(b: *SsaBuilder, ch: ValueId) !ValueId {
    const is_09 = try b.bitAnd(try b.cmp(.cmp_ule, try b.constU64('0'), ch), try b.cmp(.cmp_ule, ch, try b.constU64('9')));
    const is_af = try b.bitAnd(try b.cmp(.cmp_ule, try b.constU64('a'), ch), try b.cmp(.cmp_ule, ch, try b.constU64('f')));
    const is_AF = try b.bitAnd(try b.cmp(.cmp_ule, try b.constU64('A'), ch), try b.cmp(.cmp_ule, ch, try b.constU64('F')));
    const v_09 = try b.sub(ch, try b.constU64('0'));
    const v_af = try b.add(try b.sub(ch, try b.constU64('a')), try b.constU64(10));
    const v_AF = try b.add(try b.sub(ch, try b.constU64('A')), try b.constU64(10));
    const r1 = try b.select(.u64, is_AF, v_AF, try b.constU64(255));
    const r2 = try b.select(.u64, is_af, v_af, r1);
    return b.select(.u64, is_09, v_09, r2);
}

/// `fn __blaze_bstr_unescape(sret_vec: *mut Vec<u8>, ptr: *const u8, len: usize)`
/// Implements `bstr::ByteVec::unescape_bytes`: `\0`, `\t`, `\r`, `\n`, `\\`, `\xHH`.
pub fn emitBstrUnescape(gpa: Allocator, vec_push_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_bstr_unescape", &.{ .ptr, .ptr, .u64 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const body = try b.createBlock();
    const emit_lit = try b.createBlock();
    const handle_esc = try b.createBlock();
    const esc_nul = try b.createBlock();
    const chk_t = try b.createBlock();
    const esc_t = try b.createBlock();
    const chk_n = try b.createBlock();
    const esc_n = try b.createBlock();
    const chk_r = try b.createBlock();
    const esc_r = try b.createBlock();
    const chk_bs = try b.createBlock();
    const esc_bs = try b.createBlock();
    const chk_x = try b.createBlock();
    const try_hex = try b.createBlock();
    const emit_hex = try b.createBlock();
    const emit_unknown = try b.createBlock();
    const done = try b.createBlock();

    try enter(&b, entry);
    const out = try b.param(0);
    const ptr = try b.param(1);
    const len = try b.param(2);
    const z = try b.constU64(0);
    const one = try b.constU64(1);
    const two = try b.constU64(2);
    const bs = try b.constU64('\\');
    inline for (.{ 0, 8, 16 }) |off| try b.store64(out, z, off);
    try b.writeVar(0, entry, z);
    try b.jump(loop);

    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);

    try enter(&b, body);
    const ch = try b.load8(try b.gep(ptr, i, 1), 0);
    const next_i = try b.add(i, one);
    const is_esc = try b.bitAnd(try b.cmp(.cmp_eq, ch, bs), try b.cmp(.cmp_ult, next_i, len));
    try b.branch(is_esc, handle_esc, emit_lit);

    try enter(&b, emit_lit);
    _ = try b.call(vec_push_fn, .void, &.{ out, ch });
    try b.writeVar(0, emit_lit, next_i);
    try b.jump(loop);

    try enter(&b, handle_esc);
    const c2 = try b.load8(try b.gep(ptr, next_i, 1), 0);
    const next_2 = try b.add(i, two);
    try b.branch(try b.cmp(.cmp_eq, c2, try b.constU64('0')), esc_nul, chk_t);

    try enter(&b, esc_nul);
    _ = try b.call(vec_push_fn, .void, &.{ out, z });
    try b.writeVar(0, esc_nul, next_2);
    try b.jump(loop);

    try enter(&b, chk_t);
    try b.branch(try b.cmp(.cmp_eq, c2, try b.constU64('t')), esc_t, chk_n);
    try enter(&b, esc_t);
    _ = try b.call(vec_push_fn, .void, &.{ out, try b.constU64('\t') });
    try b.writeVar(0, esc_t, next_2);
    try b.jump(loop);

    try enter(&b, chk_n);
    try b.branch(try b.cmp(.cmp_eq, c2, try b.constU64('n')), esc_n, chk_r);
    try enter(&b, esc_n);
    _ = try b.call(vec_push_fn, .void, &.{ out, try b.constU64('\n') });
    try b.writeVar(0, esc_n, next_2);
    try b.jump(loop);

    try enter(&b, chk_r);
    try b.branch(try b.cmp(.cmp_eq, c2, try b.constU64('r')), esc_r, chk_bs);
    try enter(&b, esc_r);
    _ = try b.call(vec_push_fn, .void, &.{ out, try b.constU64('\r') });
    try b.writeVar(0, esc_r, next_2);
    try b.jump(loop);

    try enter(&b, chk_bs);
    try b.branch(try b.cmp(.cmp_eq, c2, bs), esc_bs, chk_x);
    try enter(&b, esc_bs);
    _ = try b.call(vec_push_fn, .void, &.{ out, bs });
    try b.writeVar(0, esc_bs, next_2);
    try b.jump(loop);

    try enter(&b, chk_x);
    const next_4 = try b.add(i, try b.constU64(4));
    const has_hex = try b.bitAnd(try b.cmp(.cmp_eq, c2, try b.constU64('x')), try b.cmp(.cmp_ule, next_4, len));
    try b.branch(has_hex, try_hex, emit_unknown);

    try enter(&b, try_hex);
    const h1 = try decodeHexDigit(&b, try b.load8(try b.gep(ptr, next_2, 1), 0));
    const h2 = try decodeHexDigit(&b, try b.load8(try b.gep(ptr, try b.add(i, try b.constU64(3)), 1), 0));
    const ok_hex = try b.bitAnd(try b.cmp(.cmp_ult, h1, try b.constU64(16)), try b.cmp(.cmp_ult, h2, try b.constU64(16)));
    try b.branch(ok_hex, emit_hex, emit_unknown);

    try enter(&b, emit_hex);
    const bv = try b.bitOr(try b.shl(h1, try b.constU64(4)), h2);
    _ = try b.call(vec_push_fn, .void, &.{ out, bv });
    try b.writeVar(0, emit_hex, next_4);
    try b.jump(loop);

    try enter(&b, emit_unknown);
    _ = try b.call(vec_push_fn, .void, &.{ out, bs });
    _ = try b.call(vec_push_fn, .void, &.{ out, c2 });
    try b.writeVar(0, emit_unknown, next_2);
    try b.jump(loop);
    try b.sealBlock(loop);

    try enter(&b, done);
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
    const fail = try b.createBlock();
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
        try b.branch(try b.bitOr(overflow, too_large), fail, allocate);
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
    const write = if (op == .lowercase) blk: {
        const ascii = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ult, byte, try b.constU64(128)), ascii, fail);
        try enter(&b, ascii);
        break :blk ascii;
    } else body;
    const value = if (op == .lowercase) blk: {
        const upper = try b.cmp(.cmp_ult, try b.sub(byte, try b.constU64('A')), try b.constU64(26));
        break :blk try b.select(.u64, upper, try b.add(byte, try b.constU64('a' - 'A')), byte);
    } else byte;
    try b.store8(try b.gep(dst, i, 1), value, 0);
    try b.writeVar(0, write, try b.add(i, one));
    try b.jump(header);
    try b.sealBlock(header);

    try enter(&b, fail);
    _ = try b.syscall(DARWIN_SYS_EXIT, &.{try b.constU64(if (op == .repeat) 102 else 103)});
    try b.ret(null);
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
