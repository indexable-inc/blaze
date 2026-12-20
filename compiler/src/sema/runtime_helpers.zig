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

/// `fn __blaze_parse_u32(sret_ptr: *mut Result<u32, u64>, ptr: *const u8, len: usize)`
/// Writes `tag = 0` (`Ok`) + `val` on valid non-empty ASCII decimal `u32`, or `tag = 1` (`Err`) otherwise.
pub fn emitParseU32(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_parse_u32", &.{ .ptr, .ptr, .u64 }, .void);
    defer b.deinit();

    const entry = try b.createBlock();
    const hdr = try b.createBlock();
    const body = try b.createBlock();
    const digit_ok = try b.createBlock();
    const ok_blk = try b.createBlock();
    const err_blk = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const sret = try b.param(0);
    const ptr = try b.param(1);
    const len = try b.param(2);
    const z = try b.constU64(0);
    const empty = try b.cmp(.cmp_eq, len, z);
    try b.writeVar(0, entry, z); // i = 0
    try b.writeVar(1, entry, z); // acc = 0
    try b.branch(empty, err_blk, hdr);

    b.switchToBlock(hdr);
    const cur_i = try b.readVar(0, hdr);
    const cur_acc = try b.readVar(1, hdr);
    const more = try b.cmp(.cmp_ult, cur_i, len);
    try b.branch(more, body, ok_blk);

    b.switchToBlock(body);
    try b.sealBlock(body);
    const bp = try b.gep(ptr, cur_i, 1);
    const ch = try b.load8(bp, 0);
    const c0 = try b.constU64('0');
    const c9 = try b.constU64('9');
    const ge0 = try b.cmp(.cmp_ule, c0, ch);
    const le9 = try b.cmp(.cmp_ule, ch, c9);
    const is_digit = try b.bitAnd(ge0, le9);
    try b.branch(is_digit, digit_ok, err_blk);

    b.switchToBlock(digit_ok);
    try b.sealBlock(digit_ok);
    const digit = try b.sub(ch, c0);
    const ten = try b.constU64(10);
    const next_acc = try b.add(try b.mul(cur_acc, ten), digit);
    const max_u32 = try b.constU64(std.math.maxInt(u32));
    const in_range = try b.cmp(.cmp_ule, next_acc, max_u32);
    const one = try b.constU64(1);
    try b.writeVar(0, digit_ok, try b.add(cur_i, one));
    try b.writeVar(1, digit_ok, next_acc);
    try b.branch(in_range, hdr, err_blk);
    try b.sealBlock(hdr);

    b.switchToBlock(ok_blk);
    try b.sealBlock(ok_blk);
    try b.store64(sret, z, 0); // tag = 0 (Ok)
    try b.store64(sret, cur_acc, 8);
    try b.ret(null);

    b.switchToBlock(err_blk);
    try b.sealBlock(err_blk);
    const one_err = try b.constU64(1);
    try b.store64(sret, one_err, 0); // tag = 1 (Err)
    try b.store64(sret, one_err, 8);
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
    var b = try SsaBuilder.init(gpa, "__blaze_validate_utf8", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();

    const entry = try b.createBlock();
    const hdr = try b.createBlock();
    const body = try b.createBlock();
    const non_ascii = try b.createBlock();
    const check_2 = try b.createBlock();
    const check_3 = try b.createBlock();
    const check_3_b = try b.createBlock();
    const check_4 = try b.createBlock();
    const check_4_b = try b.createBlock();
    const ok_blk = try b.createBlock();
    const err_blk = try b.createBlock();

    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const ptr = try b.param(0);
    const len = try b.param(1);
    const z = try b.constU64(0);
    const one = try b.constU64(1);
    const mask_c0 = try b.constU64(0xC0);
    const cont_80 = try b.constU64(0x80);
    try b.writeVar(0, entry, z);
    try b.jump(hdr);

    b.switchToBlock(hdr);
    const i = try b.readVar(0, hdr);
    const more = try b.cmp(.cmp_ult, i, len);
    try b.branch(more, body, ok_blk);

    b.switchToBlock(body);
    try b.sealBlock(body);
    const b0 = try b.load8(try b.gep(ptr, i, 1), 0);
    const is_ascii = try b.cmp(.cmp_ult, b0, try b.constU64(0x80));
    try b.writeVar(0, body, try b.add(i, one));
    try b.branch(is_ascii, hdr, non_ascii);

    // 2-byte lead: 0xC2..=0xDF
    b.switchToBlock(non_ascii);
    try b.sealBlock(non_ascii);
    const ge_c2 = try b.cmp(.cmp_ule, try b.constU64(0xC2), b0);
    const le_df = try b.cmp(.cmp_ule, b0, try b.constU64(0xDF));
    const is_2 = try b.bitAnd(ge_c2, le_df);
    const check_3_cond = try b.createBlock();
    try b.branch(is_2, check_2, check_3_cond);

    b.switchToBlock(check_2);
    try b.sealBlock(check_2);
    const i_p2 = try b.add(i, try b.constU64(2));
    const has_2 = try b.cmp(.cmp_ule, i_p2, len);
    const c2_body = try b.createBlock();
    try b.branch(has_2, c2_body, err_blk);
    b.switchToBlock(c2_body);
    try b.sealBlock(c2_body);
    const b1_2 = try b.load8(try b.gep(ptr, try b.add(i, one), 1), 0);
    const ok_2 = try b.cmp(.cmp_eq, try b.bitAnd(b1_2, mask_c0), cont_80);
    try b.writeVar(0, c2_body, i_p2);
    try b.branch(ok_2, hdr, err_blk);

    // 3-byte lead: 0xE0..=0xEF
    b.switchToBlock(check_3_cond);
    try b.sealBlock(check_3_cond);
    const ge_e0 = try b.cmp(.cmp_ule, try b.constU64(0xE0), b0);
    const le_ef = try b.cmp(.cmp_ule, b0, try b.constU64(0xEF));
    const is_3 = try b.bitAnd(ge_e0, le_ef);
    const check_4_cond = try b.createBlock();
    try b.branch(is_3, check_3, check_4_cond);

    b.switchToBlock(check_3);
    try b.sealBlock(check_3);
    const i_p3 = try b.add(i, try b.constU64(3));
    const has_3 = try b.cmp(.cmp_ule, i_p3, len);
    try b.branch(has_3, check_3_b, err_blk);

    b.switchToBlock(check_3_b);
    try b.sealBlock(check_3_b);
    const b1_3 = try b.load8(try b.gep(ptr, try b.add(i, one), 1), 0);
    const b2_3 = try b.load8(try b.gep(ptr, try b.add(i, try b.constU64(2)), 1), 0);
    const c1_ok3 = try b.cmp(.cmp_eq, try b.bitAnd(b1_3, mask_c0), cont_80);
    const c2_ok3 = try b.cmp(.cmp_eq, try b.bitAnd(b2_3, mask_c0), cont_80);
    // Reject E0 overlong (b1 < 0xA0) and ED surrogates (b1 >= 0xA0)
    const is_e0 = try b.cmp(.cmp_eq, b0, try b.constU64(0xE0));
    const lt_a0 = try b.cmp(.cmp_ult, b1_3, try b.constU64(0xA0));
    const bad_e0 = try b.bitAnd(is_e0, lt_a0);
    const is_ed = try b.cmp(.cmp_eq, b0, try b.constU64(0xED));
    const ge_a0 = try b.cmp(.cmp_ule, try b.constU64(0xA0), b1_3);
    const bad_ed = try b.bitAnd(is_ed, ge_a0);
    const bad_3 = try b.bitOr(bad_e0, bad_ed);
    const ok_3 = try b.bitAnd(try b.bitAnd(c1_ok3, c2_ok3), try b.cmp(.cmp_eq, bad_3, z));
    try b.writeVar(0, check_3_b, i_p3);
    try b.branch(ok_3, hdr, err_blk);

    // 4-byte lead: 0xF0..=0xF4
    b.switchToBlock(check_4_cond);
    try b.sealBlock(check_4_cond);
    const ge_f0 = try b.cmp(.cmp_ule, try b.constU64(0xF0), b0);
    const le_f4 = try b.cmp(.cmp_ule, b0, try b.constU64(0xF4));
    const is_4 = try b.bitAnd(ge_f0, le_f4);
    try b.branch(is_4, check_4, err_blk);

    b.switchToBlock(check_4);
    try b.sealBlock(check_4);
    const i_p4 = try b.add(i, try b.constU64(4));
    const has_4 = try b.cmp(.cmp_ule, i_p4, len);
    try b.branch(has_4, check_4_b, err_blk);

    b.switchToBlock(check_4_b);
    try b.sealBlock(check_4_b);
    const b1_4 = try b.load8(try b.gep(ptr, try b.add(i, one), 1), 0);
    const b2_4 = try b.load8(try b.gep(ptr, try b.add(i, try b.constU64(2)), 1), 0);
    const b3_4 = try b.load8(try b.gep(ptr, try b.add(i, try b.constU64(3)), 1), 0);
    const c1_ok4 = try b.cmp(.cmp_eq, try b.bitAnd(b1_4, mask_c0), cont_80);
    const c2_ok4 = try b.cmp(.cmp_eq, try b.bitAnd(b2_4, mask_c0), cont_80);
    const c3_ok4 = try b.cmp(.cmp_eq, try b.bitAnd(b3_4, mask_c0), cont_80);
    // Reject F0 overlong (b1 < 0x90) and F4 > U+10FFFF (b1 >= 0x90)
    const is_f0 = try b.cmp(.cmp_eq, b0, try b.constU64(0xF0));
    const lt_90 = try b.cmp(.cmp_ult, b1_4, try b.constU64(0x90));
    const bad_f0 = try b.bitAnd(is_f0, lt_90);
    const is_f4 = try b.cmp(.cmp_eq, b0, try b.constU64(0xF4));
    const ge_90 = try b.cmp(.cmp_ule, try b.constU64(0x90), b1_4);
    const bad_f4 = try b.bitAnd(is_f4, ge_90);
    const bad_4 = try b.bitOr(bad_f0, bad_f4);
    const ok_4 = try b.bitAnd(try b.bitAnd(c1_ok4, try b.bitAnd(c2_ok4, c3_ok4)), try b.cmp(.cmp_eq, bad_4, z));
    try b.writeVar(0, check_4_b, i_p4);
    try b.branch(ok_4, hdr, err_blk);
    try b.sealBlock(hdr);

    b.switchToBlock(ok_blk);
    try b.sealBlock(ok_blk);
    try b.ret(one);

    b.switchToBlock(err_blk);
    try b.sealBlock(err_blk);
    try b.ret(z);

    return b.finish();
}

pub const DARWIN_SYS_READ = 3;
pub const DARWIN_SYS_WRITE = 4;
pub const DARWIN_SYS_OPEN = 5;
pub const DARWIN_SYS_CLOSE = 6;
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
