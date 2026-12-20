//! Reusable Native Zero-Libc SSA Runtime Helpers (`Vec<u8>`, `parse_u32`, `bytes_eq`).
//!
//! Emitted lazily on demand only when a lowered program actually uses `Vec<u8>`,
//! `str::parse::<u32>()`, or slice/Vec byte equality — zero overhead for `#![no_core]`
//! / `#![no_std]` programs and zero libc dependency (uses Darwin ARM64 `SYS_mmap`).

const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa.zig");

const FnId = ssa.FnId;
const SsaBuilder = ssa.SsaBuilder;

/// Darwin ARM64 `SYS_mmap` = 197 (`PROT_READ|PROT_WRITE = 3`, `MAP_PRIVATE|MAP_ANON = 0x1002`).
const DARWIN_SYS_MMAP: u32 = 197;
const DARWIN_SYS_EXIT: u32 = 1;
const PROT_RW: u64 = 3;
const MAP_PRIVATE_ANON: u64 = 0x1002;

/// `fn __zblaze_vec_reserve(vec_ptr: *mut Vec<u8>, extra: usize)`
/// `Vec<u8>` layout: `{ ptr: u64 @ 0, len: u64 @ 8, cap: u64 @ 16 }`.
pub fn emitVecReserve(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__zblaze_vec_reserve", &.{ .ptr, .u64 }, .void);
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
    const extra = try b.param(1);
    const old_ptr = try b.load64(vec_ptr, 0);
    const old_len = try b.load64(vec_ptr, 8);
    const old_cap = try b.load64(vec_ptr, 16);
    const needed = try b.add(old_len, extra);
    const fits = try b.cmp(.cmp_ule, needed, old_cap);
    try b.branch(fits, done_blk, grow_blk);

    b.switchToBlock(grow_blk);
    try b.sealBlock(grow_blk);
    const doubled = try b.add(old_cap, old_cap);
    const need_gt_dbl = try b.cmp(.cmp_ult, doubled, needed);
    const c1 = try b.select(.u64, need_gt_dbl, needed, doubled);
    const min_cap = try b.constU64(4096);
    const c1_lt_min = try b.cmp(.cmp_ult, c1, min_cap);
    const c2 = try b.select(.u64, c1_lt_min, min_cap, c1);
    const mask_add = try b.constU64(4095);
    const mask_inv = try b.constU64(~@as(u64, 4095));
    const new_cap = try b.bitAnd(try b.add(c2, mask_add), mask_inv);

    const z = try b.constU64(0);
    const prot = try b.constU64(PROT_RW);
    const flags = try b.constU64(MAP_PRIVATE_ANON);
    const neg1 = try b.constU64(std.math.maxInt(u64));
    const new_ptr = try b.syscall(DARWIN_SYS_MMAP, &.{ z, new_cap, prot, flags, neg1, z });
    // Darwin `mmap` returns `MAP_FAILED` (`-1`) or a small positive errno (`< 4096`) on error;
    // valid user-space page mappings are always page-aligned and `>= 4096`.
    const min_valid_ptr = try b.constU64(4096);
    const too_low = try b.cmp(.cmp_ult, new_ptr, min_valid_ptr);
    const is_neg1 = try b.cmp(.cmp_eq, new_ptr, neg1);
    const failed = try b.bitOr(too_low, is_neg1);
    try b.writeVar(0, grow_blk, z); // i = 0
    try b.branch(failed, oom_blk, copy_hdr);

    b.switchToBlock(oom_blk);
    try b.sealBlock(oom_blk);
    const oom_code = try b.constU64(102);
    _ = try b.syscall(DARWIN_SYS_EXIT, &.{oom_code});
    try b.ret(null);

    b.switchToBlock(copy_hdr);
    const cur_i = try b.readVar(0, copy_hdr);
    const has_more = try b.cmp(.cmp_ult, cur_i, old_len);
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
    try b.jump(done_blk);

    b.switchToBlock(done_blk);
    try b.sealBlock(done_blk);
    try b.ret(null);

    return b.finish();
}

/// `fn __zblaze_vec_push(vec_ptr: *mut Vec<u8>, byte: u8)`
pub fn emitVecPush(gpa: Allocator, reserve_fn_id: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__zblaze_vec_push", &.{ .ptr, .u64 }, .void);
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

/// `fn __zblaze_vec_extend(vec_ptr: *mut Vec<u8>, src_ptr: *const u8, src_len: usize)`
pub fn emitVecExtend(gpa: Allocator, reserve_fn_id: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__zblaze_vec_extend", &.{ .ptr, .ptr, .u64 }, .void);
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

/// `fn __zblaze_parse_u32(sret_ptr: *mut Result<u32, u64>, ptr: *const u8, len: usize)`
/// Writes `tag = 0` (`Ok`) + `val` on valid non-empty ASCII decimal `u32`, or `tag = 1` (`Err`) otherwise.
pub fn emitParseU32(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__zblaze_parse_u32", &.{ .ptr, .ptr, .u64 }, .void);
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

/// `fn __zblaze_bytes_eq(p1: *const u8, l1: usize, p2: *const u8, l2: usize) -> bool`
pub fn emitBytesEq(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__zblaze_bytes_eq", &.{ .ptr, .u64, .ptr, .u64 }, .u64);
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

/// `fn __zblaze_validate_utf8(ptr: *const u8, len: usize) -> bool`
/// Validates RFC 3629 UTF-8 (ASCII, 2/3/4-byte sequences, rejects overlongs & UTF-16 surrogates).
pub fn emitValidateUtf8(gpa: Allocator) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__zblaze_validate_utf8", &.{ .ptr, .u64 }, .u64);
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
