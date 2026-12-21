const std = @import("common.zig").std;
const Allocator = @import("common.zig").Allocator;
const ssa = @import("common.zig").ssa;
const FnId = @import("common.zig").FnId;
const SsaBuilder = @import("common.zig").SsaBuilder;
const DARWIN_SYS_MMAP = @import("common.zig").DARWIN_SYS_MMAP;
const DARWIN_SYS_MUNMAP = @import("common.zig").DARWIN_SYS_MUNMAP;
const DARWIN_SYS_EXIT = @import("common.zig").DARWIN_SYS_EXIT;
const PROT_RW = @import("common.zig").PROT_RW;
const MAP_PRIVATE_ANON = @import("common.zig").MAP_PRIVATE_ANON;
const ALLOC_BUMP_CUR_OFF = @import("common.zig").ALLOC_BUMP_CUR_OFF;
const ALLOC_BUMP_END_OFF = @import("common.zig").ALLOC_BUMP_END_OFF;
const ALLOC_TLS_GET_FN_OFF = @import("common.zig").ALLOC_TLS_GET_FN_OFF;
const ALLOC_TLS_SET_FN_OFF = @import("common.zig").ALLOC_TLS_SET_FN_OFF;
const ALLOC_TLS_KEY_OFF = @import("common.zig").ALLOC_TLS_KEY_OFF;
const ALLOC_MAX_SMALL = @import("common.zig").ALLOC_MAX_SMALL;
const ALLOC_SLAB_BYTES = @import("common.zig").ALLOC_SLAB_BYTES;
const ALLOC_HEADER_BYTES = @import("common.zig").ALLOC_HEADER_BYTES;
const ALLOC_MAGIC = @import("common.zig").ALLOC_MAGIC;
const enter = @import("common.zig").enter;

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
