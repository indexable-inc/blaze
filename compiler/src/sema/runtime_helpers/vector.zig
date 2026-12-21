const std = @import("common.zig").std;
const Allocator = @import("common.zig").Allocator;
const ssa = @import("common.zig").ssa;
const FnId = @import("common.zig").FnId;
const SsaBuilder = @import("common.zig").SsaBuilder;
const DARWIN_SYS_EXIT = @import("common.zig").DARWIN_SYS_EXIT;
const ValueId = @import("common.zig").ValueId;
const enter = @import("common.zig").enter;

/// `fn __blaze_vec_reserve(vec_ptr: *mut Vec<u8>, extra: usize)`
/// `Vec<u8>` layout: `{ ptr: u64 @ 0, len: u64 @ 8, cap: u64 @ 16 }`.
pub fn emitVecReserve(gpa: Allocator, alloc_fn: FnId, free_fn: FnId) !ssa.Function {
    return reserve(gpa, false, alloc_fn, free_fn);
}

pub fn emitVecReserveElem(gpa: Allocator, alloc_fn: FnId, free_fn: FnId) !ssa.Function {
    return reserve(gpa, true, alloc_fn, free_fn);
}

pub fn emitWordCopy(b: *SsaBuilder, dst: ValueId, src: ValueId, len: ValueId, var_id: u32) !void {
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

// Formatter is erased to String. A byte allocation cannot have this capacity.
// The descriptor then holds a borrowed callback frame and the last error tag
// instead of a data pointer and length. Copies share only the callback frame.
pub const TextWriter = struct {
    pub const marker = std.math.maxInt(u64);
    pub const receiver = 0;
    pub const method = 8;
    pub const result = 16;
    pub const size = 32;
};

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
    const dispatch = try b.createBlock();
    const stream = try b.createBlock();
    try b.branch(is_empty, done_blk, dispatch);
    try enter(&b, dispatch);
    const capacity = try b.load64(vec_ptr, 16);
    try b.branch(try b.cmp(.cmp_eq, capacity, try b.constU64(TextWriter.marker)), stream, copy_init);

    try enter(&b, stream);
    const write = try b.createBlock();
    try b.branch(try b.load64(vec_ptr, 8), done_blk, write);
    try enter(&b, write);
    const frame = try b.load64(vec_ptr, 0);
    const result = try b.gep(frame, try b.constU64(TextWriter.result), 1);
    const callback = try b.load64(frame, TextWriter.method);
    const receiver = try b.load64(frame, TextWriter.receiver);
    _ = try b.callIndirect(callback, .void, &.{ result, receiver, src_ptr, src_len });
    try b.store64(vec_ptr, try b.load64(result, 0), 8);
    try b.jump(done_blk);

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
