const Allocator = @import("common.zig").Allocator;
const ssa = @import("common.zig").ssa;
const FnId = @import("common.zig").FnId;
const SsaBuilder = @import("common.zig").SsaBuilder;
const ValueId = @import("common.zig").ValueId;
const enter = @import("common.zig").enter;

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
