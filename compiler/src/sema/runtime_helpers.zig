//! Demand-driven, zero-libc SSA runtime helpers for Darwin ARM64.

const typeck = @import("typeck.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa.zig");

const FnId = ssa.FnId;
const SsaBuilder = ssa.SsaBuilder;

/// Darwin ARM64 `SYS_mmap` = 197 (`PROT_READ|PROT_WRITE = 3`, `MAP_PRIVATE|MAP_ANON = 0x1002`).
pub const DARWIN_SYS_MMAP: u32 = 197;
pub const DARWIN_SYS_MUNMAP: u32 = 73;
const DARWIN_SYS_EXIT: u32 = 1;
pub const PROT_RW: u64 = 3;
pub const MAP_PRIVATE_ANON: u64 = 0x1002;

/// User-space 4 MiB bump-slab allocator layout inside `__DATA,__bss` (`globals`):
///   offset 32: bump_cur  (u64)
///   offset 40: bump_end  (u64)
/// Small/medium allocations (`<= 64 KiB`) are 16-byte-aligned bump allocations out of
/// OS-zeroed 4 MiB anonymous slabs (zero syscalls on fast path, zero UAF on shallow copies).
/// Large allocations (`> 64 KiB`) use direct anonymous `SYS_mmap` with a 16-byte header
/// `[p - 16] = total_bytes`, `[p - 8] = ALLOC_MAGIC` and `SYS_munmap` on free.
const ALLOC_BUMP_CUR_OFF: u32 = 32;
const ALLOC_BUMP_END_OFF: u32 = 40;
pub const ALLOC_TLS_GET_FN_OFF: u32 = 48;
pub const ALLOC_TLS_SET_FN_OFF: u32 = 56;
pub const ALLOC_TLS_KEY_OFF: u32 = 64;
pub const LOCAL_KEY_OFF: u32 = 72;
pub const MPSC_INIT_LOCK_OFF: u32 = 80;
pub const ONCE_LOCK_OFF: u32 = 88;
pub const ONCE_OWNER_OFF: u32 = 96;
pub const CATCH_TOP_OFF: u32 = 112;
pub const PANICKING_OFF: u32 = 120;
const ALLOC_MAX_SMALL: u64 = 65536;
const ALLOC_SLAB_BYTES: u64 = 4 * 1024 * 1024;
const ALLOC_HEADER_BYTES: u64 = 16;
const ALLOC_MAGIC: u64 = 0x424C_5A41_4C4C_4F43; // "BLZALLOC"

/// Darwin has no BSD nanosleep syscall. With no descriptors, select waits
/// solely for its timeval. Round up and bound each wait so conversion cannot
/// overflow and an interrupt can cost at most one second of repeated work.
pub fn emitThreadSleep(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_thread_sleep", &.{.u64}, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const wait = try b.createBlock();
    const checked = try b.createBlock();
    const failed = try b.createBlock();
    const done = try b.createBlock();

    try enter(&b, entry);
    const tv = try b.stackAlloc(16, 8);
    const zero = try b.constU64(0);
    const second = try b.constU64(std.time.ns_per_s);
    try b.writeVar(0, entry, try b.param(0));
    try b.jump(loop);

    b.switchToBlock(loop);
    const left = try b.readVar(0, loop);
    try b.branch(try b.cmp(.cmp_eq, left, zero), done, wait);

    try enter(&b, wait);
    const chunk = try b.select(.u64, try b.cmp(.cmp_ult, left, second), left, second);
    const micros = try b.udiv(try b.add(chunk, try b.constU64(999)), try b.constU64(1000));
    const scale = try b.constU64(std.time.us_per_s);
    try b.store64(tv, try b.udiv(micros, scale), 0);
    try b.store64(tv, try b.urem(micros, scale), 8);
    const rc = try b.syscall(93, &.{ zero, zero, zero, zero, tv });
    try b.writeVar(0, wait, left);
    try b.branch(try b.cmp(.cmp_eq, rc, try b.sub(zero, try b.constU64(4))), loop, checked); // EINTR

    try enter(&b, checked);
    try b.writeVar(0, checked, try b.sub(left, chunk));
    try b.branch(try b.cmp(.cmp_eq, rc, zero), loop, failed);
    try b.sealBlock(loop);

    try enter(&b, failed);
    _ = try b.syscall(DARWIN_SYS_EXIT, &.{try b.constU64(101)});
    try b.ret(null);
    try enter(&b, done);
    try b.ret(null);
    return b.finish();
}

pub fn emitThreadYield(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_thread_yield", &.{}, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    // Darwin Mach swtch() offers the processor to another runnable thread.
    _ = try b.syscall(@bitCast(@as(i32, -60)), &.{});
    try b.ret(null);
    return b.finish();
}

/// `fn __blaze_vec_reserve(vec_ptr: *mut Vec<u8>, extra: usize)`
/// `Vec<u8>` layout: `{ ptr: u64 @ 0, len: u64 @ 8, cap: u64 @ 16 }`.
pub fn emitVecReserve(gpa: Allocator, alloc_fn: FnId, free_fn: FnId) !ssa.Function {
    return reserve(gpa, false, alloc_fn, free_fn);
}

pub fn emitVecReserveElem(gpa: Allocator, alloc_fn: FnId, free_fn: FnId) !ssa.Function {
    return reserve(gpa, true, alloc_fn, free_fn);
}

fn emitWordCopy(b: *SsaBuilder, dst: ValueId, src: ValueId, len: ValueId, var_id: u32) !void {
    const z = try b.constU64(0);
    const one = try b.constU64(1);
    const eight = try b.constU64(8);
    const words_end = try b.bitAnd(len, try b.constU64(~@as(u64, 7)));

    const word_hdr = try b.createBlock();
    const word_body = try b.createBlock();
    const byte_hdr = try b.createBlock();
    const byte_body = try b.createBlock();
    const copy_done = try b.createBlock();

    try b.writeVar(var_id, b.current_block, z);
    try b.jump(word_hdr);

    b.switchToBlock(word_hdr);
    const wi = try b.readVar(var_id, word_hdr);
    try b.branch(try b.cmp(.cmp_ult, wi, words_end), word_body, byte_hdr);

    try enter(b, word_body);
    const w = try b.load64(try b.gep(src, wi, 1), 0);
    try b.store64(try b.gep(dst, wi, 1), w, 0);
    try b.writeVar(var_id, word_body, try b.add(wi, eight));
    try b.jump(word_hdr);
    try b.sealBlock(word_hdr);

    b.switchToBlock(byte_hdr);
    const bi = try b.readVar(var_id, byte_hdr);
    try b.branch(try b.cmp(.cmp_ult, bi, len), byte_body, copy_done);

    try enter(b, byte_body);
    const bv = try b.load8(try b.gep(src, bi, 1), 0);
    try b.store8(try b.gep(dst, bi, 1), bv, 0);
    try b.writeVar(var_id, byte_body, try b.add(bi, one));
    try b.jump(byte_hdr);
    try b.sealBlock(byte_hdr);

    try enter(b, copy_done);
}

fn reserve(gpa: Allocator, comptime generic: bool, alloc_fn: FnId, free_fn: FnId) !ssa.Function {
    var b = if (generic)
        try SsaBuilder.init(gpa, "__blaze_vec_reserve_elem", &.{ .ptr, .u64, .u64 }, .void)
    else
        try SsaBuilder.init(gpa, "__blaze_vec_reserve", &.{ .ptr, .u64 }, .void);
    defer b.deinit();

    const entry = try b.createBlock();
    const grow_blk = try b.createBlock();
    const oom_blk = try b.createBlock();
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
    const one = try b.constU64(1);
    const init_bytes = try b.constU64(32);
    const min_cap = if (generic) blk: {
        const q = try b.udiv(init_bytes, stride);
        break :blk try b.select(.u64, try b.cmp(.cmp_eq, q, z), one, q);
    } else init_bytes;
    const new_cap = try b.select(.u64, try b.cmp(.cmp_ult, c1, min_cap), min_cap, c1);
    const bytes = try b.mul(new_cap, stride);
    const copy_len = try b.mul(old_len, stride);
    const map = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, try b.umulh(new_cap, stride), z), oom_blk, map);
    b.switchToBlock(map);
    try b.sealBlock(map);
    const new_ptr = try b.call(alloc_fn, .ptr, &.{bytes});
    try emitWordCopy(&b, new_ptr, old_ptr, copy_len, 0);
    try b.jump(commit_blk);

    b.switchToBlock(oom_blk);
    try b.sealBlock(oom_blk);
    const oom_code = try b.constU64(102);
    _ = try b.syscall(DARWIN_SYS_EXIT, &.{oom_code});
    try b.ret(null);

    b.switchToBlock(commit_blk);
    try b.sealBlock(commit_blk);
    try b.store64(vec_ptr, new_ptr, 0);
    try b.store64(vec_ptr, new_cap, 16);
    const release = try b.createBlock();
    const mapped = try b.bitAnd(try b.cmp(.cmp_ne, old_cap, z), try b.cmp(.cmp_ne, old_ptr, z));
    try b.branch(mapped, release, done_blk);
    try enter(&b, release);
    _ = try b.call(free_fn, .void, &.{old_ptr});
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
    try emitWordCopy(&b, dst_base, src_ptr, src_len, 0);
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
const DARWIN_SYS_IOCTL = 54;
pub const DARWIN_SYS_STAT64 = 338;
pub const DARWIN_SYS_FSTAT64 = 339;
const DARWIN_SYS_LSTAT64 = 340;
const DARWIN_SYS_FCNTL = 92;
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
fn openPath(b: *SsaBuilder, out: ValueId, access: ValueId, mode: ValueId) !ValueId {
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
    // Darwin O_CLOEXEC keeps owned descriptors out of unrelated children.
    const flags = try b.bitOr(access, try b.constU64(0x1000000));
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

/// Duplicate atomically with close-on-exec. Returns the new fd or negative errno.
pub fn cloneFd(b: *SsaBuilder, fd: ValueId) !ValueId {
    const f_dupfd_cloexec = try b.constU64(67);
    return b.syscall(DARWIN_SYS_FCNTL, &.{ fd, f_dupfd_cloexec, try b.constU64(0) });
}

pub fn emitFdIsTerminal(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_fd_is_terminal", &.{.u64}, .u64);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    // Darwin arm64 TIOCGETA encodes the 72-byte struct termios size.
    const tiocgeta = try b.constU64(0x40487413);
    const termios = try b.stackAlloc(72, 8);
    const rc = try b.syscall(DARWIN_SYS_IOCTL, &.{ try b.param(0), tiocgeta, termios });
    const zero = try b.constU64(0);
    try b.ret(try b.select(.u64, try b.cmp(.cmp_eq, rc, zero), try b.constU64(1), zero));
    return b.finish();
}

pub fn isPathSeparator(b: *SsaBuilder, ch: ssa.ValueId) !ssa.ValueId {
    return b.cmp(.cmp_eq, ch, try b.constU64('/'));
}

pub fn emitPathSeparator(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_path_separator", &.{.u64}, .u64);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const matches = try isPathSeparator(&b, try b.param(0));
    try b.ret(try b.select(.u64, matches, try b.constU64(1), try b.constU64(0)));
    return b.finish();
}

pub fn emitFileOpen(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_file_open", &.{ .ptr, .ptr, .u64, .u64, .u64 }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const fd = try openPath(&b, out, try b.param(3), try b.param(4));
    try b.store64(out, fd, 8);
    try finishIo(&b, out, null);
    return b.finish();
}

/// Drain both child pipes concurrently. Reading either pipe to EOF first
/// can block forever if the other fills up. Returns the first errno or zero.
pub fn emitCapture(gpa: Allocator, reserve_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_capture", &.{ .ptr, .ptr }, .u64);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const child = try b.param(0);
    const output = try b.param(1);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const disabled = try b.constU64(0xffff_ffff);
    const eintr = try b.constU64(4);
    const err = try b.stackAlloc(8, 8);
    try b.store64(err, zero, 0);
    // Darwin pollfd { fd: i32, events: i16, revents: i16 }.
    const fds = try b.stackAlloc(16, 8);
    inline for (0..2) |i| {
        const offset = 24 + i * 16;
        const fd = try b.select(.u64, try b.load64(child, offset), try b.load64(child, offset + 8), disabled);
        try b.store32(fds, fd, i * 8);
        try b.store32(fds, one, i * 8 + 4); // POLLIN
        try b.store64(child, zero, offset);
    }
    const check = try b.createBlock();
    const poll = try b.createBlock();
    const ready = try b.createBlock();
    const failed = try b.createBlock();
    const finish = try b.createBlock();
    try b.jump(check);
    b.switchToBlock(check);
    const active = try b.bitOr(try b.cmp(.cmp_ne, try b.load32(fds, 0), disabled), try b.cmp(.cmp_ne, try b.load32(fds, 8), disabled));
    try b.branch(active, poll, finish);
    try enter(&b, poll);
    const count = try b.syscall(230, &.{ fds, try b.constU64(2), try b.constU64(std.math.maxInt(u64)) });
    try b.branch(try b.cmp(.cmp_lt, count, zero), failed, ready);
    try enter(&b, failed);
    const errno = try b.sub(zero, count);
    const abort_poll = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, errno, eintr), check, abort_poll);
    try enter(&b, abort_poll);
    try b.store64(err, errno, 0);
    try b.jump(finish);
    try enter(&b, ready);
    inline for (0..2) |i| {
        const read = try b.createBlock();
        const advance = try b.createBlock();
        const fail = try b.createBlock();
        const abort_read = try b.createBlock();
        const next = try b.createBlock();
        const eof = try b.createBlock();
        const events = try b.lsr(try b.load32(fds, i * 8 + 4), try b.constU64(16));
        try b.branch(events, read, next);
        b.switchToBlock(read);
        const fd = try b.load32(fds, i * 8);
        const vec = try b.gep(output, try b.constU64(8 + i * 24), 1);
        const chunk = try b.constU64(8192);
        _ = try b.call(reserve_fn, .void, &.{ vec, chunk });
        const len = try b.load64(vec, 8);
        const ptr = try b.gep(try b.load64(vec, 0), len, 1);
        const n = try b.syscall(DARWIN_SYS_READ, &.{ fd, ptr, chunk });
        try b.branch(try b.cmp(.cmp_lt, n, zero), fail, advance);
        try enter(&b, fail);
        const read_errno = try b.sub(zero, n);
        try b.branch(try b.cmp(.cmp_eq, read_errno, eintr), read, abort_read);
        try b.sealBlock(read);
        try enter(&b, abort_read);
        try b.store64(err, read_errno, 0);
        try b.jump(finish);
        try enter(&b, advance);
        try b.store64(vec, try b.add(len, n), 8);
        try b.branch(try b.cmp(.cmp_eq, n, zero), eof, next);
        try enter(&b, eof);
        _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
        try b.store32(fds, disabled, i * 8);
        try b.jump(next);
        try enter(&b, next);
    }
    try b.jump(check);
    try b.sealBlock(check);
    try enter(&b, finish);
    inline for (0..2) |i| {
        const fd = try b.load32(fds, i * 8);
        const close = try b.createBlock();
        const next = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, fd, disabled), next, close);
        try enter(&b, close);
        _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
        try b.jump(next);
        try enter(&b, next);
    }
    try b.ret(try b.load64(err, 0));
    return b.finish();
}

pub fn emitFsRead(gpa: Allocator, vec_reserve_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_fs_read", &.{ .ptr, .ptr, .u64 }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const fd = try openPath(&b, out, try b.constU64(0), try b.constU64(0));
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
    try readToEnd(&b, vec_reserve_fn, out, fd, vec, true);
    return b.finish();
}

pub fn emitFdReadToEnd(gpa: Allocator, vec_reserve_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_fd_read_to_end", &.{ .ptr, .u64, .ptr }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    try readToEnd(&b, vec_reserve_fn, try b.param(0), try b.param(1), try b.param(2), false);
    return b.finish();
}

fn readToEnd(b: *SsaBuilder, vec_reserve_fn: FnId, out: ValueId, fd: ValueId, vec: ValueId, comptime owned: bool) !void {
    const zero = try b.constU64(0);
    const start = try b.load64(vec, 8);
    const loop = try b.createBlock();
    const fail = try b.createBlock();
    const advance = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(loop);
    b.switchToBlock(loop);
    _ = try b.call(vec_reserve_fn, .void, &.{ vec, try b.constU64(1) });
    const len = try b.load64(vec, 8);
    const ptr = try b.gep(try b.load64(vec, 0), len, 1);
    const avail = try b.sub(try b.load64(vec, 16), len);
    const n = try b.syscall(DARWIN_SYS_READ, &.{ fd, ptr, try ioChunk(b, avail) });
    const checked = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, n, try b.sub(zero, try b.constU64(4))), loop, checked); // EINTR
    try enter(b, checked);
    try b.branch(try b.cmp(.cmp_lt, n, zero), fail, advance);
    try enter(b, fail);
    if (owned) _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
    try ioErr(b, out, try b.sub(zero, n));
    try enter(b, advance);
    try b.store64(vec, try b.add(len, n), 8);
    try b.branch(try b.cmp(.cmp_eq, n, zero), done, loop);
    try b.sealBlock(loop);
    try enter(b, done);
    if (!owned) try b.store64(out, try b.sub(len, start), 8);
    try finishIo(b, out, if (owned) fd else null);
}

// Darwin rejects read/write counts larger than INT_MAX.
pub fn ioChunk(b: *SsaBuilder, len: ValueId) !ValueId {
    const max = try b.constU64(std.math.maxInt(i32));
    return b.select(.u64, try b.cmp(.cmp_ult, len, max), len, max);
}

/// A borrowed destination of exactly n bytes always satisfies Vec::reserve.
fn copyReadBytes(b: *SsaBuilder, extend: FnId, scratch: ValueId, dst: ValueId, src: ValueId, n: ValueId) !void {
    try b.store64(scratch, dst, 0);
    try b.store64(scratch, try b.constU64(0), 8);
    try b.store64(scratch, n, 16);
    _ = try b.call(extend, .void, &.{ scratch, src, n });
}

pub const ReadOp = enum { fill_buf, consume, read, read_until, read_line, read_to_end, read_to_string };

/// (result, receiver, kind, operation, destination, amount or delimiter)
/// kind: &[u8], BufReader<&[u8]>, BufReader<File>. Buffered readers store
/// backing pointer, position, filled length, capacity and inline reader.
pub fn emitBufRead(gpa: Allocator, extend: FnId, validate: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_buf_read", &.{ .ptr, .ptr, .u64, .u64, .ptr, .u64 }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const rdr = try b.param(1);
    const kind = try b.param(2);
    const op = try b.param(3);
    const dst = try b.param(4);
    const arg = try b.param(5);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const raw = try b.cmp(.cmp_eq, kind, zero);
    const consume = try b.cmp(.cmp_eq, op, try b.constU64(@backingInt(ReadOp.consume)));
    const read = try b.cmp(.cmp_eq, op, try b.constU64(@backingInt(ReadOp.read)));
    const append = try b.cmp(.cmp_ule, try b.constU64(@backingInt(ReadOp.read_until)), op);
    const line = try b.cmp(.cmp_eq, op, try b.constU64(@backingInt(ReadOp.read_line)));
    const delimited = try b.cmp(.cmp_ult, op, try b.constU64(@backingInt(ReadOp.read_to_end)));
    const delim = try b.select(.u64, line, try b.constU64('\n'), arg);
    const scratch = try b.stackAlloc(24, 8);
    const start = try b.load64(try b.select(.ptr, append, dst, rdr), 8);
    const loop = try b.createBlock();
    const buffered = try b.createBlock();
    const refill = try b.createBlock();
    const slice = try b.createBlock();
    const file = try b.createBlock();
    const commit = try b.createBlock();
    const view = try b.createBlock();
    const direct = try b.createBlock();
    const ready = try b.createBlock();
    const finish = try b.createBlock();
    try b.jump(loop);
    b.switchToBlock(loop);
    try b.branch(raw, direct, buffered);
    try enter(&b, buffered);
    const pos = try b.load64(rdr, 8);
    const end = try b.load64(rdr, 16);
    try b.branch(try b.bitOr(consume, try b.cmp(.cmp_ne, pos, end)), view, refill);
    try enter(&b, refill);
    const cap = try b.load64(rdr, 24);
    const bypass = try b.bitAnd(read, try b.cmp(.cmp_ule, cap, arg));
    const target = try b.select(.ptr, bypass, dst, try b.load64(rdr, 0));
    const limit = try b.select(.u64, bypass, arg, cap);
    const inner = try b.load64(rdr, 32);
    try b.branch(try b.cmp(.cmp_eq, kind, one), slice, file);
    try enter(&b, slice);
    const left = try b.load64(rdr, 40);
    const copied = try b.select(.u64, try b.cmp(.cmp_ult, left, limit), left, limit);
    try copyReadBytes(&b, extend, scratch, target, inner, copied);
    try b.store64(rdr, try b.gep(inner, copied, 1), 32);
    try b.store64(rdr, try b.sub(left, copied), 40);
    try b.writeVar(0, slice, copied);
    try b.jump(commit);
    try enter(&b, file);
    const n = try b.syscall(DARWIN_SYS_READ, &.{ inner, target, try ioChunk(&b, limit) });
    const checked = try b.createBlock();
    const failed = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, n, try b.sub(zero, try b.constU64(4))), loop, checked);
    try enter(&b, checked);
    try b.writeVar(0, checked, n);
    try b.branch(try b.cmp(.cmp_lt, n, zero), failed, commit);
    try enter(&b, failed);
    const report = try b.createBlock();
    try b.writeVar(4, failed, try b.sub(zero, n));
    try b.branch(append, finish, report);
    try enter(&b, report);
    try ioErr(&b, out, try b.sub(zero, n));
    try enter(&b, commit);
    const count = try b.readVar(0, commit);
    const bypass_done = try b.createBlock();
    const filled = try b.createBlock();
    try b.branch(bypass, bypass_done, filled);
    try enter(&b, bypass_done);
    try b.store64(out, zero, 0);
    try b.store64(out, count, 8);
    try b.ret(null);
    try enter(&b, filled);
    try b.store64(rdr, zero, 8);
    try b.store64(rdr, count, 16);
    try b.jump(view);
    try enter(&b, view);
    const offset = try b.load64(rdr, 8);
    try b.writeVar(1, view, try b.gep(try b.load64(rdr, 0), offset, 1));
    try b.writeVar(2, view, try b.sub(try b.load64(rdr, 16), offset));
    try b.jump(ready);
    try enter(&b, direct);
    try b.writeVar(1, direct, try b.gep(try b.load64(rdr, 0), zero, 1));
    try b.writeVar(2, direct, try b.load64(rdr, 8));
    try b.jump(ready);
    try enter(&b, ready);
    const ptr = try b.readVar(1, ready);
    const len = try b.readVar(2, ready);
    const expose = try b.createBlock();
    const take = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, op, try b.constU64(@backingInt(ReadOp.fill_buf))), expose, take);
    try enter(&b, expose);
    try b.store64(out, zero, 0);
    try b.store64(out, ptr, 8);
    try b.store64(out, len, 16);
    try b.ret(null);
    try enter(&b, take);
    const bounded = try b.select(.u64, try b.cmp(.cmp_ult, len, arg), len, arg);
    const copy = try b.createBlock();
    const scan = try b.createBlock();
    const advance = try b.createBlock();
    try b.writeVar(3, take, bounded);
    try b.writeVar(5, take, zero);
    const stop = try b.cmp(.cmp_ne, zero, zero);
    try b.writeVar(6, take, stop);
    try b.branch(append, scan, copy);
    try enter(&b, copy);
    const transfer = try b.createBlock();
    try b.branch(read, transfer, advance);
    try enter(&b, transfer);
    try copyReadBytes(&b, extend, scratch, dst, ptr, bounded);
    try b.store64(out, zero, 0);
    try b.store64(out, bounded, 8);
    try b.jump(advance);
    b.switchToBlock(scan);
    const i = try b.readVar(5, scan);
    const inspect = try b.createBlock();
    const add = try b.createBlock();
    try b.writeVar(3, scan, len);
    try b.writeVar(6, scan, try b.cmp(.cmp_ne, len, zero));
    try b.branch(try b.cmp(.cmp_ult, i, len), inspect, add);
    try enter(&b, inspect);
    const byte = try b.load8(try b.gep(ptr, i, 1), 0);
    const next = try b.add(i, one);
    try b.writeVar(5, inspect, next);
    try b.writeVar(3, inspect, next);
    try b.writeVar(6, inspect, stop);
    try b.branch(try b.bitAnd(delimited, try b.cmp(.cmp_eq, byte, delim)), add, scan);
    try b.sealBlock(scan);
    try enter(&b, add);
    const chunk = try b.readVar(3, add);
    _ = try b.call(extend, .void, &.{ dst, ptr, chunk });
    try b.jump(advance);
    try enter(&b, advance);
    const used = try b.readVar(3, advance);
    const shift = try b.createBlock();
    const bump = try b.createBlock();
    const after = try b.createBlock();
    try b.branch(raw, shift, bump);
    try enter(&b, shift);
    try b.store64(rdr, try b.gep(ptr, used, 1), 0);
    try b.store64(rdr, try b.sub(len, used), 8);
    try b.jump(after);
    try enter(&b, bump);
    try b.store64(rdr, try b.add(try b.load64(rdr, 8), used), 8);
    try b.jump(after);
    try enter(&b, after);
    const more = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(append, more, done);
    try enter(&b, done);
    try b.ret(null);
    try enter(&b, more);
    try b.writeVar(4, more, zero);
    try b.branch(try b.readVar(6, more), loop, finish);
    try b.sealBlock(loop);
    try enter(&b, finish);
    const errno = try b.readVar(4, finish);
    const total = try b.sub(try b.load64(dst, 8), start);
    const check = try b.createBlock();
    const result = try b.createBlock();
    const string = try b.cmp(.cmp_eq, op, try b.constU64(@backingInt(ReadOp.read_to_string)));
    try b.branch(try b.bitOr(line, string), check, result);
    try enter(&b, check);
    const appended = try b.gep(try b.load64(dst, 0), start, 1);
    const valid = try b.call(validate, .u64, &.{ appended, total });
    const invalid = try b.createBlock();
    try b.branch(valid, result, invalid);
    try enter(&b, invalid);
    try b.store64(dst, start, 8);
    try ioErr(&b, out, try b.select(.u64, try b.cmp(.cmp_ne, errno, zero), errno, try b.constU64(92)));
    try enter(&b, result);
    const err = try b.cmp(.cmp_ne, errno, zero);
    try b.store64(out, err, 0);
    try b.store64(out, try b.select(.u64, err, errno, total), 8);
    try b.ret(null);
    return b.finish();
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
    const fd = if (owned) try openPath(&b, out, try b.constU64(0x601), try b.constU64(0o644)) else try b.param(1);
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
    const interrupted = try b.cmp(.cmp_eq, n, try b.sub(zero, try b.constU64(4)));
    try b.writeVar(1, write, try b.select(.u64, interrupted, off, try b.add(off, n)));
    try b.branch(try b.bitOr(interrupted, try b.cmp(.cmp_lt, zero, n)), loop, fail);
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
/// Zero-filled 16-byte-aligned heap allocator backed by 4 MiB anonymous mmap slabs
/// (`<= 64 KiB` bump-allocated with zero syscalls; `> 64 KiB` direct mmap).
pub fn emitBoxAlloc(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_box_alloc", &.{.u64}, .ptr);
    defer b.deinit();

    const entry = try b.createBlock();
    const small_blk = try b.createBlock();
    const refill_blk = try b.createBlock();
    const slab_ok = try b.createBlock();
    const bump_blk = try b.createBlock();
    const large_blk = try b.createBlock();
    const map_large = try b.createBlock();
    const large_ok = try b.createBlock();
    const oom = try b.createBlock();

    try enter(&b, entry);
    const req = try b.param(0);
    const zero = try b.constU64(0);
    const page = try b.constU64(4096);
    const header = try b.constU64(ALLOC_HEADER_BYTES);
    const magic = try b.constU64(ALLOC_MAGIC);
    const prot = try b.constU64(PROT_RW);
    const flags = try b.constU64(MAP_PRIVATE_ANON);
    const neg1 = try b.constU64(std.math.maxInt(u64));
    try b.branch(try b.cmp(.cmp_ule, req, try b.constU64(ALLOC_MAX_SMALL)), small_blk, large_blk);

    // Small/medium path: 16-byte aligned bump allocation out of 4 MiB zero-filled slabs.
    // Header `[base] = 0` marks a slab block (distinct from large mmap `total > 65536`).
    try enter(&b, small_blk);
    const min_sz = try b.constU64(16);
    const sz_raw = try b.select(.u64, try b.cmp(.cmp_ult, req, min_sz), min_sz, req);
    const aligned = try b.bitAnd(try b.add(sz_raw, try b.constU64(15)), try b.constU64(~@as(u64, 15)));
    const need = try b.add(aligned, header);
    const get = try b.load64(try b.globalAddr(ALLOC_TLS_GET_FN_OFF), 0);
    const single = try b.createBlock();
    const threaded = try b.createBlock();
    const check = try b.createBlock();
    const refill = try b.createBlock();
    const install = try b.createBlock();
    const bump = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, get, zero), single, threaded);

    // Each thread keeps its cursor and limit in the first two slab words.
    try enter(&b, threaded);
    const key = try b.load64(try b.globalAddr(ALLOC_TLS_KEY_OFF), 0);
    const tls = try b.callIndirect(get, .ptr, &.{key});
    try b.branch(try b.cmp(.cmp_eq, tls, zero), refill, check);
    try enter(&b, check);
    const cursor = try b.load64(tls, 0);
    const remaining = try b.sub(try b.load64(tls, 8), cursor);
    try b.branch(try b.cmp(.cmp_ule, need, remaining), bump, refill);
    try enter(&b, bump);
    try b.store64(tls, try b.add(cursor, need), 0);
    try b.writeVar(1, bump, cursor);
    const publish = try b.createBlock();
    try b.jump(publish);

    try enter(&b, refill);
    const bytes = try b.constU64(ALLOC_SLAB_BYTES);
    const fresh = try b.syscall(DARWIN_SYS_MMAP, &.{ zero, bytes, prot, flags, neg1, zero });
    try b.branch(try b.bitOr(try b.cmp(.cmp_lt, fresh, zero), try b.cmp(.cmp_ult, fresh, page)), oom, install);
    try enter(&b, install);
    const first = try b.gep(fresh, header, 1);
    try b.store64(fresh, try b.add(first, need), 0);
    try b.store64(fresh, try b.add(fresh, bytes), 8);
    const set = try b.load64(try b.globalAddr(ALLOC_TLS_SET_FN_OFF), 0);
    const rc = try b.callIndirect(set, .u64, &.{ key, fresh });
    try b.writeVar(1, install, first);
    try b.branch(try b.cmp(.cmp_eq, rc, zero), publish, oom);

    try enter(&b, single);
    const g_cur = try b.globalAddr(ALLOC_BUMP_CUR_OFF);
    const g_end = try b.globalAddr(ALLOC_BUMP_END_OFF);
    const cur = try b.load64(g_cur, 0);
    const end = try b.load64(g_end, 0);
    const avail = try b.sub(end, cur);
    try b.writeVar(1, single, cur);
    try b.branch(try b.cmp(.cmp_ule, need, avail), bump_blk, refill_blk);

    try enter(&b, refill_blk);
    const slab_bytes = try b.constU64(ALLOC_SLAB_BYTES);
    const slab = try b.syscall(DARWIN_SYS_MMAP, &.{ zero, slab_bytes, prot, flags, neg1, zero });
    const slab_fail = try b.bitOr(try b.cmp(.cmp_lt, slab, zero), try b.cmp(.cmp_ult, slab, page));
    try b.branch(slab_fail, oom, slab_ok);

    try enter(&b, slab_ok);
    try b.store64(g_end, try b.add(slab, slab_bytes), 0);
    try b.writeVar(1, slab_ok, slab);
    try b.jump(bump_blk);

    b.switchToBlock(bump_blk);
    const start = try b.readVar(1, bump_blk);
    try b.sealBlock(bump_blk);
    try b.store64(g_cur, try b.add(start, need), 0);
    try b.writeVar(1, bump_blk, start);
    try b.jump(publish);
    try enter(&b, publish);
    const base = try b.readVar(1, publish);
    try b.store64(base, zero, 0);
    try b.store64(base, magic, 8);
    try b.ret(try b.gep(base, header, 1));

    // Large allocation (> 64 KiB): direct anonymous mmap with 16-byte header.
    try enter(&b, large_blk);
    const total = try b.add(req, header);
    const overflow = try b.cmp(.cmp_ult, total, req);
    try b.branch(overflow, oom, map_large);

    try enter(&b, map_large);
    const lptr = try b.syscall(DARWIN_SYS_MMAP, &.{ zero, total, prot, flags, neg1, zero });
    const lfail = try b.bitOr(try b.cmp(.cmp_lt, lptr, zero), try b.cmp(.cmp_ult, lptr, page));
    try b.branch(lfail, oom, large_ok);

    try enter(&b, large_ok);
    try b.store64(lptr, total, 0);
    try b.store64(lptr, magic, 8);
    try b.ret(try b.gep(lptr, header, 1));

    try enter(&b, oom);
    _ = try b.syscall(DARWIN_SYS_EXIT, &.{try b.constU64(102)});
    try b.ret(zero);
    return b.finish();
}

/// `fn __blaze_box_free(ptr: *mut u8)`
/// Unmaps large (> 64 KiB) allocations after verifying header magic & page alignment;
/// slab allocations (`<= 64 KiB`) are O(1) no-ops (reclaimed on process exit).
pub fn emitBoxFree(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_box_free", &.{.ptr}, .void);
    defer b.deinit();

    const entry = try b.createBlock();
    const check_large = try b.createBlock();
    const check_magic = try b.createBlock();
    const unmap_large = try b.createBlock();
    const done = try b.createBlock();

    try enter(&b, entry);
    const ptr = try b.param(0);
    const zero = try b.constU64(0);
    const page = try b.constU64(4096);
    // Large allocations are always `mmap_base + 16`, so `(ptr & 4095) == 16`!
    // Checking this before touching `ptr - 16` guarantees we NEVER fault on
    // page-aligned pointers (like static rodata or direct mmap) or misaligned slices.
    const valid_addr = try b.cmp(.cmp_ule, page, ptr);
    try b.branch(valid_addr, check_large, done);

    try enter(&b, check_large);
    const page_off = try b.bitAnd(ptr, try b.constU64(4095));
    try b.branch(try b.cmp(.cmp_eq, page_off, try b.constU64(ALLOC_HEADER_BYTES)), check_magic, done);

    try enter(&b, check_magic);
    const hdr = try b.sub(ptr, try b.constU64(ALLOC_HEADER_BYTES));
    const stored_magic = try b.load64(hdr, 8);
    const tag = try b.load64(hdr, 0);
    const is_large = try b.bitAnd(
        try b.cmp(.cmp_eq, stored_magic, try b.constU64(ALLOC_MAGIC)),
        try b.cmp(.cmp_ult, try b.constU64(ALLOC_MAX_SMALL), tag),
    );
    try b.branch(is_large, unmap_large, done);

    try enter(&b, unmap_large);
    try b.store64(hdr, zero, 8);
    _ = try b.syscall(DARWIN_SYS_MUNMAP, &.{ hdr, tag });
    try b.jump(done);

    try enter(&b, done);
    try b.ret(null);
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

/// Byte offsets within Metadata, after mode and size.
pub const MetadataTime = enum(u32) { accessed = 16, modified = 32, created = 48 };

const MetadataField = typeck.MetadataField;
pub const MetadataSource = enum { path, link, fd };

pub fn emitFsMetadata(gpa: Allocator, comptime source: MetadataSource) !ssa.Function {
    var b = try switch (source) {
        .fd => SsaBuilder.init(gpa, "__blaze_file_metadata", &.{ .ptr, .u64 }, .void),
        .path, .link => SsaBuilder.init(gpa, if (source == .path) "__blaze_fs_metadata" else "__blaze_fs_symlink_metadata", &.{ .ptr, .ptr, .u64 }, .void),
    };
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const input = try b.param(1);
    const zero = try b.constU64(0);
    const arg = if (source == .fd) input else try copyCPath(&b, out, input, try b.param(2));
    const stat = try b.stackAlloc(144, 8);
    const rc = try b.syscall(switch (source) {
        .path => DARWIN_SYS_STAT64,
        .link => DARWIN_SYS_LSTAT64,
        .fd => DARWIN_SYS_FSTAT64,
    }, &.{ arg, stat });
    const fail = try b.createBlock();
    const ok = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, rc, zero), fail, ok);
    try enter(&b, fail);
    try ioErr(&b, out, try b.sub(zero, rc));
    try enter(&b, ok);
    const mode_links = try b.load32(stat, 4);
    const mode = try b.bitAnd(mode_links, try b.constU64(0xFFFF));
    const size = try b.load64(stat, 96);
    try b.store64(out, zero, 0);
    try b.store64(out, mode, 8);
    try b.store64(out, size, 16);
    // Darwin stat64 starts with signed dev_t, mode_t, nlink_t, then ino64_t.
    const shift = try b.constU64(32);
    const dev = try b.asr(try b.shl(try b.load32(stat, 0), shift), shift);
    try b.store64(out, dev, 8 + @backingInt(MetadataField.dev));
    try b.store64(out, try b.load64(stat, 8), 8 + @backingInt(MetadataField.ino));
    try b.store64(out, try b.lsr(mode_links, try b.constU64(16)), 8 + @backingInt(MetadataField.nlink));
    try b.store64(out, try b.load32(stat, 16), 8 + @backingInt(MetadataField.uid));
    try b.store64(out, try b.load32(stat, 20), 8 + @backingInt(MetadataField.gid));
    // Darwin dev_t and blksize_t are signed 32-bit values.
    inline for (.{ MetadataField.rdev, MetadataField.blksize }, .{ 24, 112 }) |field, src| {
        const value = try b.asr(try b.shl(try b.load32(stat, src), shift), shift);
        try b.store64(out, value, 8 + @backingInt(field));
    }
    try b.store64(out, try b.load64(stat, 64), 8 + @backingInt(MetadataField.ctime));
    try b.store64(out, try b.load64(stat, 104), 8 + @backingInt(MetadataField.blocks));
    // Darwin stat64: skip st_ctimespec (status change) before st_birthtimespec.
    inline for (.{ MetadataTime.accessed, MetadataTime.modified, MetadataTime.created }, .{ 32, 48, 80 }) |field, src| {
        const dst = 8 + @backingInt(field); // Result tag
        try b.store64(out, try b.load64(stat, src), dst);
        try b.store64(out, try b.load64(stat, src + 8), dst + 8);
    }
    try b.ret(null);
    return b.finish();
}

/// Resolve through the Darwin vnode, then copy its absolute path into an owned PathBuf.
pub fn emitFsCanonicalize(gpa: Allocator, extend: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_fs_canonicalize", &.{ .ptr, .ptr, .u64 }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const zero = try b.constU64(0);
    const cpath = try copyCPath(&b, out, try b.param(1), try b.param(2));
    // O_EVTONLY avoids opening the object for data reads.
    const fd = try b.syscall(DARWIN_SYS_OPEN, &.{ cpath, try b.constU64(0x8000), zero });
    const failed = try b.createBlock();
    const opened = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, fd, zero), failed, opened);
    try enter(&b, failed);
    try ioErr(&b, out, try b.sub(zero, fd));
    try enter(&b, opened);
    // F_GETPATH writes a NUL-terminated path of at most MAXPATHLEN bytes.
    const rc = try b.syscall(DARWIN_SYS_FCNTL, &.{ fd, try b.constU64(50), cpath });
    const closed = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
    const status = try b.select(.u64, try b.cmp(.cmp_lt, rc, zero), rc, closed);
    const err = try b.createBlock();
    const ok = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, status, zero), err, ok);
    try enter(&b, err);
    try ioErr(&b, out, try b.sub(zero, status));
    try enter(&b, ok);
    const limit = try b.constU64(1024);
    const len = try b.memchr(cpath, zero, limit);
    const copy = try b.createBlock();
    const truncated = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, len, limit), copy, truncated);
    try enter(&b, truncated);
    try ioErr(&b, out, try b.constU64(63)); // ENAMETOOLONG
    try enter(&b, copy);
    const vec = try b.gep(out, try b.constU64(8), 1);
    inline for (.{ 0, 8, 16 }) |off| try b.store64(vec, zero, off);
    _ = try b.call(extend, .void, &.{ vec, cpath, len });
    try finishIo(&b, out, null);
    return b.finish();
}

/// `fn __blaze_fs_read_dir(sret: *mut Result<ReadDir, u64>, path_ptr: *const u8, path_len: usize)`
/// Opens directory via Darwin `SYS_open(O_RDONLY | O_DIRECTORY)`, reads all entries via
/// `SYS_getdirentries64` (344), skips `.` and `..`, builds `DirEntry` records (48 bytes each:
/// `{ path_ptr @ 0, path_len @ 8, path_cap @ 16, name_off @ 24, d_type @ 32, d_ino @ 40 }`), and closes `fd`.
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
    const buf = try b.stackAlloc(16384, 8);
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
    const nread = try b.syscall(DARWIN_SYS_GETDIRENTRIES64, &.{ fd, buf, try b.constU64(16384), basep });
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
    // Reserve 1 DirEntry slot in `rd`.
    _ = try b.call(vec_reserve_elem_fn, .void, &.{ rd, try b.constU64(typeck.dir_entry_size), one });
    const rd_ptr = try b.load64(rd, 0);
    const rd_len = try b.load64(rd, 8);
    const slot = try b.gep(rd_ptr, rd_len, typeck.dir_entry_size);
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
    try b.store64(slot, try b.load64(ent, 0), 40);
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

/// Child layout: pid, three Option<fd> pairs, Option<wait status>.
pub fn emitWait(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_wait", &.{.ptr}, .u64);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const child = try b.param(0);
    const zero = try b.constU64(0);
    const cached = try b.createBlock();
    const check = try b.createBlock();
    const close = try b.createBlock();
    const wait = try b.createBlock();
    const ready = try b.createBlock();
    const failed = try b.createBlock();
    try b.branch(try b.load64(child, 56), cached, check);
    try enter(&b, cached);
    try b.ret(try b.load64(child, 64));
    try enter(&b, check);
    const pid = try b.load64(child, 0);
    const status = try b.stackAlloc(8, 8);
    try b.branch(try b.load64(child, 8), close, wait);
    try enter(&b, close);
    _ = try b.syscall(DARWIN_SYS_CLOSE, &.{try b.load64(child, 16)});
    try b.store64(child, zero, 8);
    try b.jump(wait);
    b.switchToBlock(wait);
    const rc = try b.syscall(7, &.{ pid, status, zero, zero });
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, rc, try b.sub(zero, try b.constU64(4))), wait, done);
    try b.sealBlock(wait);
    try enter(&b, done);
    try b.branch(try b.cmp(.cmp_lt, rc, zero), failed, ready);
    try enter(&b, failed);
    try b.ret(rc);
    try enter(&b, ready);
    const raw = try b.load32(status, 0);
    try b.store64(child, raw, 64);
    try b.store64(child, try b.constU64(1), 56);
    try b.ret(raw);
    return b.finish();
}

fn spawnCheck(b: *SsaBuilder, rc: ValueId, err: ValueId, failed: ssa.BlockId) !void {
    const next = try b.createBlock();
    const zero = try b.constU64(0);
    try b.store64(err, try b.sub(zero, rc), 0);
    try b.branch(try b.cmp(.cmp_lt, rc, zero), failed, next);
    try enter(b, next);
}

pub fn closeOwned(b: *SsaBuilder, slots: ValueId, offset: u32) !void {
    const fd = try b.load64(slots, offset);
    const close = try b.createBlock();
    const next = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, fd, try b.constU64(0)), next, close);
    try enter(b, close);
    _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
    try b.store64(slots, try b.constU64(std.math.maxInt(u64)), offset);
    try b.jump(next);
    try enter(b, next);
}

// Share argv's mapping and cleanup paths. Reserve one pointer per possible
// entry plus a sentinel, then room for every set, including overwritten ones.
const SpawnEnv = struct {
    inherited: ValueId,
    ops: ValueId,
    size: ValueId,
    inherited_len: ValueId,
    vector_bytes: ValueId,
};

fn planSpawnEnv(b: *SsaBuilder, cmd: ValueId, argv_bytes: ValueId) !SpawnEnv {
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const empty = try b.stackAlloc(8, 8);
    try b.store64(empty, zero, 0);
    const inherited = try processEnvp(b, empty);
    const ops = try b.load64(cmd, 64);
    const scratch = try b.stackAlloc(24, 8);
    try b.store64(scratch, zero, 0);
    try b.store64(scratch, zero, 8);
    try b.store64(scratch, argv_bytes, 16);
    const custom = try b.createBlock();
    const scan = try b.createBlock();
    const step = try b.createBlock();
    const reserve_ptrs = try b.createBlock();
    const measure = try b.createBlock();
    const add = try b.createBlock();
    const finish = try b.createBlock();
    const invalid = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, ops, zero), done, custom);
    try enter(b, custom);
    const count = try b.load64(ops, 16);
    const entries = try b.load64(ops, 8);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(ops, 0), zero), scan, reserve_ptrs);
    b.switchToBlock(scan);
    const n = try b.load64(scratch, 0);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(try b.gep(inherited, n, 8), 0), zero), reserve_ptrs, step);
    try enter(b, step);
    try b.store64(scratch, try b.add(n, one), 0);
    try b.jump(scan);
    try b.sealBlock(scan);
    try enter(b, reserve_ptrs);
    const slots = try b.add(try b.add(try b.load64(scratch, 0), count), one);
    const vector_bytes = try b.shl(slots, try b.constU64(3));
    try b.store64(scratch, vector_bytes, 8);
    try b.store64(scratch, try b.add(argv_bytes, vector_bytes), 16);
    try b.writeVar(5, reserve_ptrs, zero);
    try b.jump(measure);
    b.switchToBlock(measure);
    const i = try b.readVar(5, measure);
    try b.branch(try b.cmp(.cmp_ult, i, count), add, finish);
    try enter(b, add);
    const op = try b.gep(entries, try b.mul(i, try b.constU64(40)), 1);
    const key = try b.load64(op, 8);
    const kl = try b.load64(op, 16);
    const vl = try b.load64(op, 32);
    const bad_key = try b.bitOr(try b.cmp(.cmp_eq, kl, zero), try b.cmp(.cmp_ult, try b.memchr(key, try b.constU64('='), kl), kl));
    const nul = try b.bitOr(try b.cmp(.cmp_ult, try b.memchr(key, zero, kl), kl), try b.cmp(.cmp_ult, try b.memchr(try b.load64(op, 24), zero, vl), vl));
    const bytes = try b.add(try b.add(kl, vl), try b.constU64(2));
    try b.store64(scratch, try b.add(try b.load64(scratch, 16), bytes), 16);
    try b.writeVar(5, add, try b.add(i, one));
    try b.branch(try b.bitOr(bad_key, nul), invalid, measure);
    try b.sealBlock(measure);
    try enter(b, invalid);
    try b.ret(try b.constU64(22));
    try enter(b, finish);
    try b.jump(done);
    try enter(b, done);
    return .{ .inherited = inherited, .ops = ops, .size = try b.load64(scratch, 16), .inherited_len = try b.load64(scratch, 0), .vector_bytes = try b.load64(scratch, 8) };
}

fn spawnEnv(b: *SsaBuilder, plan: SpawnEnv, vec: ValueId) !ValueId {
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const eq = try b.constU64('=');
    const custom = try b.createBlock();
    const loop = try b.createBlock();
    const inspect = try b.createBlock();
    const scan = try b.createBlock();
    const compare = try b.createBlock();
    const byte = try b.createBlock();
    const advance = try b.createBlock();
    const remove = try b.createBlock();
    const apply = try b.createBlock();
    const append = try b.createBlock();
    const next = try b.createBlock();
    const finish = try b.createBlock();
    const done = try b.createBlock();
    const plain = try b.cmp(.cmp_eq, plan.ops, zero);
    try b.branch(plain, done, custom);
    try enter(b, custom);
    const count = try b.load64(plan.ops, 16);
    const entries = try b.load64(plan.ops, 8);
    const state = try b.stackAlloc(32, 8);
    try b.store64(state, plan.inherited_len, 0);
    try b.store64(state, try b.gep(vec, plan.vector_bytes, 1), 8);
    try emitWordCopy(b, vec, plan.inherited, try b.shl(plan.inherited_len, try b.constU64(3)), 6);
    try b.writeVar(7, b.current_block, zero);
    try b.jump(loop);
    b.switchToBlock(loop);
    const i = try b.readVar(7, loop);
    const len = try b.load64(state, 0);
    try b.branch(try b.cmp(.cmp_ult, i, count), inspect, finish);
    try enter(b, inspect);
    const op = try b.gep(entries, try b.mul(i, try b.constU64(40)), 1);
    const key = try b.load64(op, 8);
    const kl = try b.load64(op, 16);
    try b.store64(state, zero, 16);
    try b.jump(scan);
    b.switchToBlock(scan);
    const j = try b.load64(state, 16);
    try b.branch(try b.cmp(.cmp_ult, j, len), compare, apply);
    try enter(b, compare);
    const slot = try b.gep(vec, j, 8);
    const item = try b.load64(slot, 0);
    try b.store64(state, zero, 24);
    try b.jump(byte);
    b.switchToBlock(byte);
    const k = try b.load64(state, 24);
    const ch = try b.load8(try b.gep(item, k, 1), 0);
    const separator = try b.createBlock();
    const match = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, k, kl), separator, match);
    try enter(b, separator);
    try b.branch(try b.cmp(.cmp_eq, ch, eq), remove, advance);
    try enter(b, match);
    try b.store64(state, try b.add(k, one), 24);
    try b.branch(try b.cmp(.cmp_eq, ch, try b.load8(try b.gep(key, k, 1), 0)), byte, advance);
    try b.sealBlock(byte);
    try enter(b, advance);
    try b.store64(state, try b.add(j, one), 16);
    try b.jump(scan);
    try b.sealBlock(scan);
    // Swap-remove the old binding before applying each operation in order.
    try enter(b, remove);
    const last = try b.sub(len, one);
    try b.store64(slot, try b.load64(try b.gep(vec, last, 8), 0), 0);
    try b.store64(state, last, 0);
    try b.jump(apply);
    try enter(b, apply);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(op, 0), zero), append, next);
    try enter(b, append);
    const dst = try b.load64(state, 8);
    const pos = try b.load64(state, 0);
    try b.store64(try b.gep(vec, pos, 8), dst, 0);
    try b.store64(state, try b.add(pos, one), 0);
    try emitWordCopy(b, dst, key, kl, 8);
    const sep = try b.gep(dst, kl, 1);
    try b.store8(sep, eq, 0);
    const value = try b.gep(sep, one, 1);
    const vl = try b.load64(op, 32);
    try emitWordCopy(b, value, try b.load64(op, 24), vl, 9);
    const end = try b.gep(value, vl, 1);
    try b.store8(end, zero, 0);
    try b.store64(state, try b.gep(end, one, 1), 8);
    try b.jump(next);
    try enter(b, next);
    try b.writeVar(7, next, try b.add(i, one));
    try b.jump(loop);
    try b.sealBlock(loop);
    try enter(b, finish);
    try b.store64(try b.gep(vec, len, 8), zero, 0);
    try b.jump(done);
    try enter(b, done);
    return b.select(.ptr, plain, plan.inherited, vec);
}

/// The spawn copy contains argv, three fd selectors and an optional
/// NUL-terminated working directory (pointer and byte length).
/// The fourth pipe reports child setup errors and closes on successful exec.
pub fn emitSpawn(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_spawn", &.{ .ptr, .ptr }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    try enter(&b, entry);
    const cmd = try b.param(0);
    const child = try b.param(1);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const none = try b.constU64(std.math.maxInt(u64));
    const args = try b.load64(cmd, 0);
    const len = try b.load64(cmd, 8);
    const argv_bytes = try b.shl(try b.add(len, one), try b.constU64(3));
    const plan = try planSpawnEnv(&b, cmd, argv_bytes);
    const size = plan.size;
    const argv = try b.syscall(DARWIN_SYS_MMAP, &.{ zero, size, try b.constU64(PROT_RW), try b.constU64(MAP_PRIVATE_ANON), none, zero });
    const oom = try b.createBlock();
    const init = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, argv, zero), oom, init);
    try enter(&b, oom);
    try b.ret(try b.sub(zero, argv));
    try enter(&b, init);
    const slots = try b.stackAlloc(64, 8);
    const err = try b.stackAlloc(8, 8);
    inline for (0..8) |n| try b.store64(slots, none, n * 8);
    try b.store64(err, try b.constU64(22), 0);
    const failed = try b.createBlock();
    const loop = try b.createBlock();
    const body = try b.createBlock();
    const setup = try b.createBlock();
    const advance = try b.createBlock();
    try b.writeVar(0, init, zero);
    try b.branch(try b.cmp(.cmp_eq, len, zero), failed, loop);
    b.switchToBlock(loop);
    const i = try b.readVar(0, loop);
    const dst = try b.gep(argv, i, 8);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, setup);
    try enter(&b, body);
    const s = try b.gep(args, try b.mul(i, try b.constU64(24)), 1);
    const ptr = try b.load64(s, 0);
    const count = try b.load64(s, 8);
    try b.store64(dst, ptr, 0);
    try b.branch(try b.cmp(.cmp_ult, try b.memchr(ptr, zero, count), count), failed, advance);
    try enter(&b, advance);
    try b.writeVar(0, advance, try b.add(i, one));
    try b.jump(loop);
    try b.sealBlock(loop);
    try enter(&b, setup);
    try b.store64(dst, zero, 0);
    const cwd = try b.load64(cmd, 48);
    const validate_dir = try b.createBlock();
    const setup_io = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, cwd, zero), setup_io, validate_dir);
    try enter(&b, validate_dir);
    const cwd_len = try b.load64(cmd, 56);
    try b.branch(try b.cmp(.cmp_ult, try b.memchr(cwd, zero, cwd_len), cwd_len), failed, setup_io);
    try enter(&b, setup_io);
    const dev = try b.stackAlloc(16, 8);
    try b.store64(dev, try b.constU64(0x6c756e2f7665642f), 0);
    try b.store64(dev, try b.constU64('l'), 8);
    const env = try spawnEnv(&b, plan, try b.gep(argv, argv_bytes, 1));
    inline for (0..4) |n| {
        const next = try b.createBlock();
        if (n < 3) {
            const spec = try b.load64(cmd, 24 + n * 8);
            const pipe = try b.createBlock();
            const other = try b.createBlock();
            try b.branch(try b.cmp(.cmp_eq, spec, try b.sub(none, one)), pipe, other);
            try enter(&b, other);
            const null_dev = try b.createBlock();
            try b.branch(try b.cmp(.cmp_eq, spec, try b.sub(none, try b.constU64(2))), null_dev, next);
            try enter(&b, null_dev);
            const fd = try b.syscall(DARWIN_SYS_OPEN, &.{ dev, try b.constU64(2), zero });
            try spawnCheck(&b, fd, err, failed);
            try b.store64(slots, fd, n * 16);
            try b.jump(next);
            try enter(&b, pipe);
        }
        const pair = try b.syscall(42, &.{});
        try spawnCheck(&b, pair, err, failed);
        try b.store64(slots, try b.bitAnd(pair, try b.constU64(0xffffffff)), n * 16 + (if (n == 0) 0 else 8));
        try b.store64(slots, try b.lsr(pair, try b.constU64(32)), n * 16 + (if (n == 0) 8 else 0));
        try b.jump(next);
        try enter(&b, next);
    }
    // Never let a new pipe occupy a redirection target. Record ownership
    // before each fallible operation so the failure path closes every end.
    const first_free = try b.constU64(3);
    inline for (0..8) |n| {
        const fd = try b.load64(slots, n * 8);
        const move = try b.createBlock();
        const protect = try b.createBlock();
        const next = try b.createBlock();
        const check = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, fd, none), next, check);
        try enter(&b, check);
        try b.branch(try b.cmp(.cmp_ult, fd, first_free), move, protect);
        try enter(&b, move);
        const dup = try b.syscall(DARWIN_SYS_FCNTL, &.{ fd, zero, first_free }); // F_DUPFD
        try spawnCheck(&b, dup, err, failed);
        try b.store64(slots, dup, n * 8);
        _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
        try b.jump(protect);
        try enter(&b, protect);
        const owned = try b.load64(slots, n * 8);
        try spawnCheck(&b, try b.syscall(DARWIN_SYS_FCNTL, &.{ owned, try b.constU64(2), one }), err, failed);
        try b.jump(next);
        try enter(&b, next);
    }
    const report = try b.load64(slots, 48);
    const pid = try b.syscall(2, &.{});
    try spawnCheck(&b, pid, err, failed);
    const exec = try b.createBlock();
    const parent = try b.createBlock();
    const rejected = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, pid, zero), exec, parent);
    try enter(&b, exec);
    const change_dir = try b.createBlock();
    const redirect_io = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, cwd, zero), redirect_io, change_dir);
    try enter(&b, change_dir);
    try spawnCheck(&b, try b.syscall(12, &.{cwd}), err, rejected); // chdir
    try b.jump(redirect_io);
    try enter(&b, redirect_io);
    inline for (0..3) |n| {
        const owned = try b.load64(slots, n * 16);
        const spec = try b.load64(cmd, 24 + n * 8);
        const fd = try b.select(.u64, try b.cmp(.cmp_eq, owned, none), spec, owned);
        const next = try b.createBlock();
        const redirect = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, fd, none), next, redirect);
        try enter(&b, redirect);
        try spawnCheck(&b, try b.syscall(90, &.{ fd, try b.constU64(n) }), err, rejected);
        try b.jump(next);
        try enter(&b, next);
    }
    inline for (0..6) |n| try closeOwned(&b, slots, n * 8);
    try closeOwned(&b, slots, 56);
    const program = try b.load64(argv, 0);
    const plen = try b.load64(args, 8);
    const direct = try b.createBlock();
    const lookup = try b.createBlock();
    const slash = try b.memchr(program, try b.constU64('/'), plen);
    try b.branch(try b.cmp(.cmp_ult, slash, plen), direct, lookup);
    try enter(&b, lookup);
    try execSearch(&b, program, plen, argv, env, err, rejected);
    try enter(&b, direct);
    const rc = try b.syscall(59, &.{ program, argv, env });
    try b.store64(err, try b.sub(zero, rc), 0);
    try b.jump(rejected);
    try enter(&b, rejected);
    _ = try b.syscall(DARWIN_SYS_WRITE, &.{ report, err, try b.constU64(8) });
    _ = try b.syscall(DARWIN_SYS_EXIT, &.{try b.constU64(127)});
    try b.ret(one);
    try enter(&b, parent);
    inline for (0..4) |n| try closeOwned(&b, slots, n * 16);
    const read = try b.createBlock();
    try b.jump(read);
    b.switchToBlock(read);
    const got = try b.syscall(DARWIN_SYS_READ, &.{ try b.load64(slots, 56), err, try b.constU64(8) });
    const check = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, got, try b.sub(zero, try b.constU64(4))), read, check);
    try b.sealBlock(read);
    try enter(&b, check);
    try closeOwned(&b, slots, 56);
    const success = try b.createBlock();
    const reap = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, got, zero), success, reap);
    try enter(&b, reap);
    try b.store64(err, try b.select(.u64, try b.cmp(.cmp_lt, got, zero), try b.sub(zero, got), try b.load64(err, 0)), 0);
    const wait = try b.createBlock();
    try b.jump(wait);
    b.switchToBlock(wait);
    const waited = try b.syscall(7, &.{ pid, zero, zero, zero });
    try b.branch(try b.cmp(.cmp_eq, waited, try b.sub(zero, try b.constU64(4))), wait, failed);
    try b.sealBlock(wait);
    try enter(&b, success);
    try b.store64(child, pid, 0);
    inline for (0..3) |n| {
        const fd = try b.load64(slots, n * 16 + 8);
        try b.store64(child, try b.cmp(.cmp_ne, fd, none), n * 16 + 8);
        try b.store64(child, fd, n * 16 + 16);
    }
    try b.store64(child, zero, 56);
    try b.store64(child, zero, 64);
    _ = try b.syscall(DARWIN_SYS_MUNMAP, &.{ argv, size });
    try b.ret(zero);
    try enter(&b, failed);
    inline for (0..8) |n| try closeOwned(&b, slots, n * 8);
    _ = try b.syscall(DARWIN_SYS_MUNMAP, &.{ argv, size });
    try b.ret(try b.load64(err, 0));
    return b.finish();
}

/// execvp-style search. A successful execve never returns. Only missing
/// components and permission failures permit trying another directory.
fn execSearch(b: *SsaBuilder, program: ValueId, plen: ValueId, argv: ValueId, env: ValueId, err: ValueId, rejected: ssa.BlockId) !void {
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const enoent = try b.constU64(2);
    const eacces = try b.constU64(13);
    const slash = try b.constU64('/');
    const candidate = try b.stackAlloc(1024, 8);
    const cursor = try b.stackAlloc(8, 8);
    const length = try b.stackAlloc(8, 8);
    const fallback = try b.stackAlloc(24, 8);
    inline for ("/usr/bin:/bin\x00", 0..) |c, j| try b.store8(fallback, try b.constU64(c), j);
    const scan = try b.createBlock();
    const inspect = try b.createBlock();
    const defaults = try b.createBlock();
    const start = try b.createBlock();
    try b.store64(cursor, env, 0);
    try b.jump(scan);
    b.switchToBlock(scan);
    const slot = try b.load64(cursor, 0);
    const item = try b.load64(slot, 0);
    try b.branch(try b.cmp(.cmp_eq, item, zero), defaults, inspect);
    try enter(b, inspect);
    try b.store64(cursor, try b.gep(slot, one, 8), 0);
    inline for ("PATH=", 0..) |c, j| {
        const more = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, try b.load8(item, j), try b.constU64(c)), more, scan);
        try enter(b, more);
    }
    try b.sealBlock(scan);
    try b.store64(cursor, try b.gep(item, try b.constU64(5), 1), 0);
    try b.jump(start);
    try enter(b, defaults);
    try b.store64(cursor, fallback, 0);
    try b.jump(start);
    try enter(b, start);
    try b.store64(err, enoent, 0);
    const reset = try b.createBlock();
    const dir = try b.createBlock();
    const append = try b.createBlock();
    const end = try b.createBlock();
    const copy = try b.createBlock();
    const run = try b.createBlock();
    const again = try b.createBlock();
    const fatal = try b.createBlock();
    try b.jump(reset);
    b.switchToBlock(reset);
    try b.store64(length, zero, 0);
    try b.jump(dir);
    b.switchToBlock(dir);
    const src = try b.load64(cursor, 0);
    const n = try b.load64(length, 0);
    const ch = try b.load8(src, 0);
    const last = try b.cmp(.cmp_eq, ch, zero);
    try b.store64(cursor, try b.gep(src, one, 1), 0);
    try b.branch(try b.bitOr(last, try b.cmp(.cmp_eq, ch, try b.constU64(':'))), end, append);
    try enter(b, append);
    const bounded = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, n, try b.constU64(1023)), bounded, dir);
    try enter(b, bounded);
    try b.store8(try b.gep(candidate, n, 1), ch, 0);
    try b.store64(length, try b.add(n, one), 0);
    try b.jump(dir);
    try b.sealBlock(dir);
    try enter(b, end);
    try b.store8(try b.gep(candidate, n, 1), slash, 0);
    const prefix = try b.select(.u64, try b.cmp(.cmp_eq, n, zero), zero, try b.add(n, one));
    try b.store64(length, zero, 0);
    try b.branch(try b.cmp(.cmp_ult, plen, try b.sub(try b.constU64(1024), prefix)), copy, again);
    b.switchToBlock(copy);
    const j = try b.load64(length, 0);
    try b.store8(try b.gep(candidate, try b.add(prefix, j), 1), try b.load8(try b.gep(program, j, 1), 0), 0);
    try b.store64(length, try b.add(j, one), 0);
    try b.branch(try b.cmp(.cmp_eq, j, plen), run, copy);
    try b.sealBlock(copy);
    try enter(b, run);
    const errno = try b.sub(zero, try b.syscall(59, &.{ candidate, argv, env }));
    const denied = try b.cmp(.cmp_eq, errno, eacces);
    try b.store64(err, try b.select(.u64, denied, eacces, try b.load64(err, 0)), 0);
    const missing = try b.bitOr(try b.cmp(.cmp_eq, errno, enoent), try b.cmp(.cmp_eq, errno, try b.constU64(20)));
    try b.branch(try b.bitOr(denied, missing), again, fatal);
    try enter(b, fatal);
    try b.store64(err, errno, 0);
    try b.jump(rejected);
    try enter(b, again);
    try b.branch(last, rejected, reset);
    try b.sealBlock(reset);
}

/// argv[argc] is the sentinel preceding envp. Embedded callers without
/// argv supply a zero word that doubles as the empty vector.
fn processEnvp(b: *SsaBuilder, empty: ValueId) !ValueId {
    const globals = try b.globalAddr(0);
    const base = try b.load64(globals, 8);
    const start = try b.add(try b.load64(globals, 0), try b.constU64(1));
    return b.select(.u64, try b.cmp(.cmp_eq, base, try b.constU64(0)), empty, try b.gep(base, start, 8));
}

/// Copy the first exact key match into an initially empty owned buffer.
pub fn emitEnvVar(gpa: Allocator, extend: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_env_var", &.{ .ptr, .ptr, .u64 }, .u64);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const key = try b.param(1);
    const len = try b.param(2);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const eq = try b.constU64('=');
    const cursor = try b.stackAlloc(8, 8);
    const offset = try b.stackAlloc(8, 8);
    const scan = try b.createBlock();
    const inspect = try b.createBlock();
    const check = try b.createBlock();
    const compare = try b.createBlock();
    const advance = try b.createBlock();
    const found = try b.createBlock();
    const count = try b.createBlock();
    const step = try b.createBlock();
    const copy = try b.createBlock();
    const missing = try b.createBlock();
    try b.store64(cursor, try processEnvp(&b, out), 0);
    try b.branch(try b.cmp(.cmp_eq, len, zero), missing, scan);
    b.switchToBlock(scan);
    const slot = try b.load64(cursor, 0);
    const item = try b.load64(slot, 0);
    try b.branch(try b.cmp(.cmp_eq, item, zero), missing, inspect);
    try enter(&b, inspect);
    try b.store64(cursor, try b.gep(slot, one, 8), 0);
    try b.store64(offset, zero, 0);
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.load64(offset, 0);
    const byte = try b.load8(try b.gep(item, i, 1), 0);
    const separator = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, byte, eq), separator, compare);
    try enter(&b, separator);
    try b.branch(try b.cmp(.cmp_eq, i, len), found, scan);
    try enter(&b, compare);
    const match = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, byte, zero), scan, match);
    try enter(&b, match);
    try b.branch(try b.cmp(.cmp_ult, i, len), advance, scan);
    try enter(&b, advance);
    try b.store64(offset, try b.add(i, one), 0);
    try b.branch(try b.cmp(.cmp_eq, byte, try b.load8(try b.gep(key, i, 1), 0)), check, scan);
    try b.sealBlock(check);
    try b.sealBlock(scan);
    try enter(&b, missing);
    try b.ret(zero);
    try enter(&b, found);
    const value = try b.gep(item, try b.add(len, one), 1);
    try b.store64(offset, zero, 0);
    try b.jump(count);
    b.switchToBlock(count);
    const n = try b.load64(offset, 0);
    try b.branch(try b.cmp(.cmp_eq, try b.load8(try b.gep(value, n, 1), 0), zero), copy, step);
    try enter(&b, step);
    try b.store64(offset, try b.add(n, one), 0);
    try b.jump(count);
    try b.sealBlock(count);
    try enter(&b, copy);
    _ = try b.call(extend, .void, &.{ out, value, n });
    try b.ret(one);
    return b.finish();
}

/// Keep the memory operation behind an indirect call so the optimizer
/// cannot eliminate unused reads or forward a preceding write.
pub fn emitVolatileCopy(gpa: Allocator, comptime width: u32) !ssa.Function {
    var b = try SsaBuilder.init(gpa, std.fmt.comptimePrint("__blaze_volatile_copy_{d}", .{width}), &.{ .ptr, .ptr }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const dst = try b.param(0);
    const src = try b.param(1);
    switch (width) {
        1 => try b.store8(dst, try b.load8(src, 0), 0),
        4 => try b.store32(dst, try b.load32(src, 0), 0),
        8 => try b.store64(dst, try b.load64(src, 0), 0),
        else => @compileError("unsupported volatile access width"),
    }
    try b.ret(null);
    return b.finish();
}

// Apple Silicon applies JIT permissions to every MAP_JIT region on the
// thread, including the caller. Keep the requested mode logical between
// copies and enter write mode only on the native side of the call.
pub const NestedJit = struct {
    pub const supported = @import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64;
    threadlocal var writing: bool = false;
    extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;

    pub fn protect(enabled: c_int) callconv(.c) void {
        writing = enabled == 0;
    }

    pub fn copy(dst: [*]u8, src: [*]const u8, len: usize) callconv(.c) void {
        if (writing) pthread_jit_write_protect_np(0);
        @memmove(dst[0..len], src[0..len]);
        if (writing) pthread_jit_write_protect_np(1);
    }
};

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
