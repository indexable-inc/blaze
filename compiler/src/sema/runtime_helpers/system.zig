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
const ALLOC_GLOBAL_CLASSES_OFF = @import("common.zig").ALLOC_GLOBAL_CLASSES_OFF;
const ALLOC_TLS_BYTES = @import("common.zig").ALLOC_TLS_BYTES;
const ALLOC_FREED_MAGIC = @import("common.zig").ALLOC_FREED_MAGIC;
const ALLOC_NUM_CLASSES = @import("common.zig").ALLOC_NUM_CLASSES;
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

fn lockClass(b: *SsaBuilder, slot: ssa.ValueId) !ssa.ValueId {
    const lock = try b.gep(slot, try b.constU64(8), 1);
    const spin = try b.createBlock();
    const held = try b.createBlock();
    try b.jump(spin);
    b.switchToBlock(spin);
    const prev = try b.atomicRmwXchg(.u64, lock, try b.constU64(1));
    try b.branch(try b.cmp(.cmp_eq, prev, try b.constU64(0)), held, spin);
    try b.sealBlock(spin);
    try enter(b, held);
    return lock;
}

fn localSlot(b: *SsaBuilder, tls: ssa.ValueId, class: ssa.ValueId) !ssa.ValueId {
    return b.gep(try b.gep(tls, try b.constU64(16), 1), class, 16);
}

fn mapZeroed(b: *SsaBuilder, bytes: ssa.ValueId, oom: ssa.BlockId) !ssa.ValueId {
    const ok = try b.createBlock();
    const zero = try b.constU64(0);
    const base = try b.syscall(DARWIN_SYS_MMAP, &.{
        zero,                                 bytes, try b.constU64(PROT_RW), try b.constU64(MAP_PRIVATE_ANON),
        try b.constU64(std.math.maxInt(u64)), zero,
    });
    const failed = try b.bitOr(try b.cmp(.cmp_lt, base, zero), try b.cmp(.cmp_ult, base, try b.constU64(4096)));
    try b.branch(failed, oom, ok);
    try enter(b, ok);
    return base;
}

/// Slabs start at offset zero. Only recycled slots need explicit clearing.
pub fn emitBoxAlloc(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_box_alloc", &.{.u64}, .ptr);
    defer b.deinit();

    const tls_var = 1;
    const cur_var = 2;
    const end_var = 3;
    const fresh_var = 4;
    const recycled_var = 5;
    const offset_var = 6;

    const entry = try b.createBlock();
    const small = try b.createBlock();
    const large = try b.createBlock();
    const oom = try b.createBlock();
    try enter(&b, entry);
    const req = try b.param(0);
    const zero = try b.constU64(0);
    const header = try b.constU64(ALLOC_HEADER_BYTES);
    const magic = try b.constU64(ALLOC_MAGIC);
    const total = try b.add(req, header);
    try b.branch(try b.cmp(.cmp_ule, req, try b.constU64(ALLOC_MAX_SMALL)), small, large);

    try enter(&b, small);
    const one = try b.constU64(1);
    const eight = try b.constU64(8);
    const min_slot = try b.constU64(32);
    const min_payload = try b.constU64(16);
    const p = try b.select(.u64, try b.cmp(.cmp_ult, req, min_payload), min_payload, req);
    // floor(log2(y)) maps y in 1..8191 to payload classes 0..12.
    var y = try b.lsr(try b.sub(p, one), try b.constU64(3));
    var class = zero;
    inline for (.{ 8, 4, 2, 1 }) |step| {
        const take = try b.cmp(.cmp_ule, try b.constU64(1 << step), y);
        const shift = try b.select(.u64, take, try b.constU64(step), zero);
        class = try b.add(class, shift);
        if (step != 1) y = try b.lsr(y, shift);
    }
    // Class zero fits its header in 32 bytes. Pad larger slots to keep headers 32-byte aligned.
    const padded = try b.add(try b.shl(min_payload, class), min_slot);
    const slot_bytes = try b.select(.u64, try b.cmp(.cmp_eq, class, zero), min_slot, padded);
    const payload = try b.select(.u64, try b.cmp(.cmp_ult, req, eight), eight, req);
    const zero_bytes = try b.bitAnd(try b.add(payload, try b.constU64(7)), try b.constU64(~@as(u64, 7)));
    const gslot = try b.gep(try b.globalAddr(ALLOC_GLOBAL_CLASSES_OFF), class, 64);
    const get = try b.load64(try b.globalAddr(ALLOC_TLS_GET_FN_OFF), 0);
    const single = try b.createBlock();
    const threaded = try b.createBlock();
    const carve = try b.createBlock();
    const recycle = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, get, zero), single, threaded);

    try enter(&b, single);
    const pop = try b.createBlock();
    const head = try b.load64(gslot, 0);
    try b.writeVar(cur_var, single, try b.globalAddr(ALLOC_BUMP_CUR_OFF));
    try b.writeVar(end_var, single, try b.globalAddr(ALLOC_BUMP_END_OFF));
    try b.branch(try b.cmp(.cmp_eq, head, zero), carve, pop);
    try enter(&b, pop);
    try b.store64(gslot, try b.load64(head, 16), 0);
    try b.writeVar(recycled_var, pop, head);
    try b.jump(recycle);

    try enter(&b, threaded);
    const init_tls = try b.createBlock();
    const installed = try b.createBlock();
    const local = try b.createBlock();
    const key = try b.load64(try b.globalAddr(ALLOC_TLS_KEY_OFF), 0);
    const existing = try b.callIndirect(get, .ptr, &.{key});
    try b.writeVar(tls_var, threaded, existing);
    try b.branch(try b.cmp(.cmp_eq, existing, zero), init_tls, local);

    try enter(&b, init_tls);
    const control = try mapZeroed(&b, try b.constU64(ALLOC_TLS_BYTES), oom);
    const set = try b.load64(try b.globalAddr(ALLOC_TLS_SET_FN_OFF), 0);
    const rc = try b.callIndirect(set, .u64, &.{ key, control });
    try b.branch(try b.cmp(.cmp_eq, rc, zero), installed, oom);
    try enter(&b, installed);
    try b.writeVar(tls_var, installed, control);
    try b.jump(local);

    try enter(&b, local);
    const tls = try b.readVar(tls_var, local);
    const lslot = try localSlot(&b, tls, class);
    const lhead = try b.load64(lslot, 0);
    const pop_local = try b.createBlock();
    const probe = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, lhead, zero), probe, pop_local);
    try enter(&b, pop_local);
    try b.store64(lslot, try b.load64(lhead, 16), 0);
    try b.store64(lslot, try b.sub(try b.load64(lslot, 8), one), 8);
    try b.writeVar(recycled_var, pop_local, lhead);
    try b.jump(recycle);

    try enter(&b, probe);
    const acquire = try b.createBlock();
    const miss = try b.createBlock();
    const unlink = try b.createBlock();
    const release = try b.createBlock();
    const hit = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, try b.atomicLoad(.u64, gslot), zero), miss, acquire);
    try enter(&b, acquire);
    const lock = try lockClass(&b, gslot);
    const shared = try b.load64(gslot, 0);
    try b.branch(try b.cmp(.cmp_eq, shared, zero), release, unlink);
    try enter(&b, unlink);
    try b.store64(gslot, try b.load64(shared, 16), 0);
    try b.jump(release);
    try enter(&b, release);
    try b.atomicStore(.u64, lock, zero);
    try b.branch(try b.cmp(.cmp_eq, shared, zero), miss, hit);
    try enter(&b, hit);
    try b.writeVar(recycled_var, hit, shared);
    try b.jump(recycle);

    try enter(&b, miss);
    try b.writeVar(cur_var, miss, tls);
    try b.writeVar(end_var, miss, try b.gep(tls, eight, 1));
    try b.jump(carve);

    // Both modes use the same carve/refill logic. The TLS page stays installed.
    try enter(&b, carve);
    const cur = try b.readVar(cur_var, carve);
    const end = try b.readVar(end_var, carve);
    const cursor = try b.load64(cur, 0);
    const remaining = try b.sub(try b.load64(end, 0), cursor);
    const refill = try b.createBlock();
    const install = try b.createBlock();
    const bump = try b.createBlock();
    try b.writeVar(fresh_var, carve, cursor);
    try b.branch(try b.cmp(.cmp_ule, slot_bytes, remaining), bump, refill);
    try enter(&b, refill);
    const bytes = try b.constU64(ALLOC_SLAB_BYTES);
    const slab = try mapZeroed(&b, bytes, oom);
    try b.jump(install);
    try enter(&b, install);
    try b.store64(end, try b.add(slab, bytes), 0);
    try b.writeVar(fresh_var, install, slab);
    try b.jump(bump);
    try enter(&b, bump);
    const fresh = try b.readVar(fresh_var, bump);
    try b.store64(cur, try b.add(fresh, slot_bytes), 0);
    try b.store64(fresh, class, 0);
    try b.store64(fresh, magic, 8);
    try b.ret(try b.gep(fresh, header, 1));

    try enter(&b, recycle);
    const hdr = try b.readVar(recycled_var, recycle);
    try b.store64(hdr, class, 0);
    try b.store64(hdr, magic, 8);
    const ptr = try b.gep(hdr, header, 1);
    const clear = try b.createBlock();
    const cleared = try b.createBlock();
    try b.writeVar(offset_var, recycle, zero);
    try b.jump(clear);
    b.switchToBlock(clear);
    const offset = try b.readVar(offset_var, clear);
    try b.store64(try b.gep(ptr, offset, 1), zero, 0);
    const next = try b.add(offset, eight);
    try b.writeVar(offset_var, clear, next);
    try b.branch(try b.cmp(.cmp_ult, next, zero_bytes), clear, cleared);
    try b.sealBlock(clear);
    try enter(&b, cleared);
    try b.ret(ptr);

    try enter(&b, large);
    const map_large = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, total, req), oom, map_large);
    try enter(&b, map_large);
    const lptr = try mapZeroed(&b, total, oom);
    try b.store64(lptr, total, 0);
    try b.store64(lptr, magic, 8);
    try b.ret(try b.gep(lptr, header, 1));

    try enter(&b, oom);
    _ = try b.syscall(DARWIN_SYS_EXIT, &.{try b.constU64(102)});
    try b.ret(zero);
    return b.finish();
}

/// Check the pointer residue before reading the header on the same page.
pub fn emitBoxFree(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_box_free", &.{.ptr}, .void);
    defer b.deinit();

    const entry = try b.createBlock();
    const check = try b.createBlock();
    const claim = try b.createBlock();
    const classify = try b.createBlock();
    const large = try b.createBlock();
    const unmap = try b.createBlock();
    const validate = try b.createBlock();
    const small = try b.createBlock();
    const done = try b.createBlock();

    try enter(&b, entry);
    const ptr = try b.param(0);
    const zero = try b.constU64(0);
    const eight = try b.constU64(8);
    const header = try b.constU64(ALLOC_HEADER_BYTES);
    const magic = try b.constU64(ALLOC_MAGIC);
    const valid = try b.cmp(.cmp_ule, try b.constU64(4096), ptr);
    const aligned = try b.cmp(.cmp_eq, try b.bitAnd(ptr, try b.constU64(31)), header);
    try b.branch(try b.bitAnd(valid, aligned), check, done);

    try enter(&b, check);
    const hdr = try b.sub(ptr, header);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(hdr, 8), magic), claim, done);
    try enter(&b, claim);
    const prev = try b.atomicRmwXchg(.u64, try b.gep(hdr, eight, 1), try b.constU64(ALLOC_FREED_MAGIC));
    try b.branch(try b.cmp(.cmp_eq, prev, magic), classify, done);

    try enter(&b, classify);
    const tag = try b.load64(hdr, 0);
    try b.branch(try b.cmp(.cmp_ult, try b.constU64(ALLOC_MAX_SMALL), tag), large, validate);
    try enter(&b, large);
    const page_off = try b.bitAnd(ptr, try b.constU64(4095));
    try b.branch(try b.cmp(.cmp_eq, page_off, header), unmap, done);
    try enter(&b, unmap);
    _ = try b.syscall(DARWIN_SYS_MUNMAP, &.{ hdr, tag });
    try b.jump(done);

    try enter(&b, validate);
    try b.branch(try b.cmp(.cmp_ult, tag, try b.constU64(ALLOC_NUM_CLASSES)), small, done);
    try enter(&b, small);
    const gslot = try b.gep(try b.globalAddr(ALLOC_GLOBAL_CLASSES_OFF), tag, 64);
    const get = try b.load64(try b.globalAddr(ALLOC_TLS_GET_FN_OFF), 0);
    const single = try b.createBlock();
    const threaded = try b.createBlock();
    const local = try b.createBlock();
    const push = try b.createBlock();
    const shared = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, get, zero), single, threaded);

    try enter(&b, single);
    try b.store64(hdr, try b.load64(gslot, 0), 16);
    try b.store64(gslot, hdr, 0);
    try b.jump(done);

    try enter(&b, threaded);
    const key = try b.load64(try b.globalAddr(ALLOC_TLS_KEY_OFF), 0);
    const tls = try b.callIndirect(get, .ptr, &.{key});
    try b.branch(try b.cmp(.cmp_eq, tls, zero), shared, local);
    try enter(&b, local);
    const lslot = try localSlot(&b, tls, tag);
    const count = try b.load64(lslot, 8);
    const cap = try b.select(.u64, try b.cmp(.cmp_ult, tag, eight), try b.constU64(32), try b.constU64(4));
    try b.branch(try b.cmp(.cmp_ult, count, cap), push, shared);
    try enter(&b, push);
    try b.store64(hdr, try b.load64(lslot, 0), 16);
    try b.store64(lslot, hdr, 0);
    try b.store64(lslot, try b.add(count, try b.constU64(1)), 8);
    try b.jump(done);

    try enter(&b, shared);
    const lock = try lockClass(&b, gslot);
    try b.store64(hdr, try b.load64(gslot, 0), 16);
    try b.store64(gslot, hdr, 0);
    try b.atomicStore(.u64, lock, zero);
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
    const pthread_jit_write_protect_np = @import("../../store/os_fast.zig").pthread_jit_write_protect_np;

    pub fn protect(enabled: c_int) callconv(.c) void {
        writing = enabled == 0;
    }

    pub fn copy(dst: [*]u8, src: [*]const u8, len: usize) callconv(.c) void {
        if (writing) pthread_jit_write_protect_np(0);
        @memmove(dst[0..len], src[0..len]);
        if (writing) pthread_jit_write_protect_np(1);
    }
};
