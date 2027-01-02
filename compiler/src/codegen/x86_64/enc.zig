const std = @import("std");
const Allocator = std.mem.Allocator;
const assert = std.debug.assert;
pub const Reg = enum(u4) {
    rax = 0,
    rcx = 1,
    rdx = 2,
    rbx = 3,
    rsp = 4,
    rbp = 5,
    rsi = 6,
    rdi = 7,
    r8 = 8,
    r9 = 9,
    r10 = 10,
    r11 = 11,
    r12 = 12,
    r13 = 13,
    r14 = 14,
    r15 = 15,
};
pub const Cond = enum(u4) {
    o = 0x0,
    no = 0x1,
    b = 0x2,
    ae = 0x3,
    e = 0x4,
    ne = 0x5,
    be = 0x6,
    a = 0x7,
    s = 0x8,
    ns = 0x9,
    p = 0xA,
    np = 0xB,
    l = 0xC,
    ge = 0xD,
    le = 0xE,
    g = 0xF,
};
pub const Scale = enum(u2) { x1 = 0, x2 = 1, x4 = 2, x8 = 3 };
const Buf = *std.ArrayListUnmanaged(u8);

fn num(r: Reg) u8 {
    return @backingInt(r);
}

fn low(r: Reg) u8 {
    return num(r) & 7;
}

fn rex(b: Buf, a: Allocator, w: bool, r: u8, x: u8, m: u8, force: bool) !void {
    const p: u8 = 0x40 | (if (w) @as(u8, 8) else 0) | ((r >> 3) << 2) | ((x >> 3) << 1) | (m >> 3);
    if (force or p != 0x40) try b.append(a, p);
}

fn imm(b: Buf, a: Allocator, v: anytype) !void {
    var bytes: [@sizeOf(@TypeOf(v))]u8 = undefined;
    std.mem.writeInt(@TypeOf(v), &bytes, v, .little);
    try b.appendSlice(a, &bytes);
}

fn rr(b: Buf, a: Allocator, w: bool, op: u8, r: u8, m: Reg) !void {
    try rex(b, a, w, r, 0, num(m), false);
    if (op == 0xaf) try b.append(a, 0x0f);
    try b.appendSlice(a, &.{ op, 0xc0 | ((r & 7) << 3) | low(m) });
}

fn fits8(d: i32) bool {
    return d >= -128 and d <= 127;
}

fn alu(b: Buf, a: Allocator, ext: u8, dst: Reg, v: i32) !void {
    if (fits8(v)) {
        try rr(b, a, true, 0x83, ext, dst);
        try imm(b, a, @as(i8, @intCast(v)));
    } else {
        try rr(b, a, true, 0x81, ext, dst);
        try imm(b, a, v);
    }
}

fn alu32(b: Buf, a: Allocator, ext: u8, dst: Reg, v: i32) !void {
    assert(dst != .rsp);
    if (fits8(v)) {
        try rr(b, a, false, 0x83, ext, dst);
        try imm(b, a, @as(i8, @intCast(v)));
    } else {
        try rr(b, a, false, 0x81, ext, dst);
        try imm(b, a, v);
    }
}

fn shift(b: Buf, a: Allocator, ext: u8, dst: Reg, count: u8) !void {
    assert(count >= 1 and count <= 63);
    try rr(b, a, true, 0xc1, ext, dst);
    try b.append(a, count);
}

fn shift32(b: Buf, a: Allocator, ext: u8, dst: Reg, count: u8) !void {
    assert(dst != .rsp);
    assert(count >= 1 and count <= 31);
    try rr(b, a, false, 0xc1, ext, dst);
    try b.append(a, count);
}

// mod=00 with base 5 would be RIP-relative. Force a zero disp8 there.
fn mem(b: Buf, a: Allocator, width: u8, op: u8, r: Reg, base: Reg, d: i32) !void {
    const mode: u8 = if (d == 0 and low(base) != 5) 0 else if (fits8(d)) 1 else 2;
    if (width == 16) try b.append(a, 0x66);
    try rex(b, a, width == 64, num(r), 0, num(base), width == 8 and num(r) >= 4);
    if (op == 0xb6 or op == 0xb7 or op == 0xbe or op == 0xbf) try b.append(a, 0x0f);
    try b.appendSlice(a, &.{ op, (mode << 6) | (low(r) << 3) | low(base) });
    if (low(base) == 4) try b.append(a, 0x24);
    if (mode == 1) try imm(b, a, @as(i8, @intCast(d)));
    if (mode == 2) try imm(b, a, d);
}

// `rsp` encodes "no index" in SIB; `rbp`/`r13` with mod=00 has no base.
fn memIndexed(b: Buf, a: Allocator, width: u8, op: u8, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    assert(index != .rsp);
    const mode: u8 = if (d == 0 and low(base) != 5) 0 else if (fits8(d)) 1 else 2;
    if (width == 16) try b.append(a, 0x66);
    try rex(b, a, width == 64, num(r), num(index), num(base), width == 8 and num(r) >= 4);
    if (op == 0xb6 or op == 0xb7 or op == 0xbe or op == 0xbf) try b.append(a, 0x0f);
    const sib: u8 = (@as(u8, @backingInt(scale)) << 6) | (low(index) << 3) | low(base);
    try b.appendSlice(a, &.{ op, (mode << 6) | (low(r) << 3) | 4, sib });
    if (mode == 1) try imm(b, a, @as(i8, @intCast(d)));
    if (mode == 2) try imm(b, a, d);
}

fn gp(r: Reg) bool {
    return num(r) <= 3 or (num(r) >= 6 and num(r) <= 12);
}

fn indexed(b: Buf, a: Allocator, w: bool, op: u8, r: Reg, idx: Reg) !void {
    assert(gp(r) and gp(idx));
    try movReg32(b, a, idx, idx);
    try rex(b, a, w, num(r), num(idx), 15, false);
    try b.appendSlice(a, &.{ op, (low(r) << 3) | 4, (low(idx) << 3) | 7 });
}

pub fn nop(b: Buf, a: Allocator) !void {
    try b.appendSlice(a, &.{0x90});
}

pub fn ret(b: Buf, a: Allocator) !void {
    try b.appendSlice(a, &.{0xc3});
}

pub fn syscall(b: Buf, a: Allocator) !void {
    try b.appendSlice(a, &.{ 0xf, 0x05 });
}

pub fn cqo(b: Buf, a: Allocator) !void {
    try b.appendSlice(a, &.{ 0x48, 0x99 });
}

pub fn pushReg(b: Buf, a: Allocator, r: Reg) !void {
    try rex(b, a, false, 0, 0, num(r), false);
    try b.append(a, 0x50 | low(r));
}

pub fn popReg(b: Buf, a: Allocator, r: Reg) !void {
    try rex(b, a, false, 0, 0, num(r), false);
    try b.append(a, 0x58 | low(r));
}

pub fn movReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, true, 0x89, num(src), dst);
}

pub fn movReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, false, 0x89, num(src), dst);
}

pub fn movsx8(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try rex(b, a, true, num(dst), 0, num(src), false);
    try b.appendSlice(a, &.{ 0x0f, 0xbe, 0xc0 | (low(dst) << 3) | low(src) });
}

pub fn movsx16(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try rex(b, a, true, num(dst), 0, num(src), false);
    try b.appendSlice(a, &.{ 0x0f, 0xbf, 0xc0 | (low(dst) << 3) | low(src) });
}

pub fn movsxd(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try rr(b, a, true, 0x63, num(dst), src);
}

pub fn movzx8(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try rex(b, a, false, num(dst), 0, num(src), num(src) >= 4);
    try b.appendSlice(a, &.{ 0x0f, 0xb6, 0xc0 | (low(dst) << 3) | low(src) });
}

pub fn movzx16(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try rex(b, a, false, num(dst), 0, num(src), false);
    try b.appendSlice(a, &.{ 0x0f, 0xb7, 0xc0 | (low(dst) << 3) | low(src) });
}

pub fn addReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, true, 0x01, num(src), dst);
}

pub fn adcReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try rr(b, a, true, 0x11, num(src), dst);
}

pub fn subReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, true, 0x29, num(src), dst);
}

pub fn subReg8(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    assert(src != .rsp);
    try rex(b, a, false, num(src), 0, num(dst), num(src) >= 4 or num(dst) >= 4);
    try b.appendSlice(a, &.{ 0x28, 0xc0 | (low(src) << 3) | low(dst) });
}

pub fn sbbReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try rr(b, a, true, 0x19, num(src), dst);
}

pub fn andReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, true, 0x21, num(src), dst);
}

pub fn orReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, true, 0x09, num(src), dst);
}

pub fn xorReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, true, 0x31, num(src), dst);
}

pub fn xorReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, false, 0x31, num(src), dst);
}

pub fn addReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try rr(b, a, false, 0x01, num(src), dst);
}

pub fn subReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try rr(b, a, false, 0x29, num(src), dst);
}

pub fn andReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try rr(b, a, false, 0x21, num(src), dst);
}

pub fn orReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try rr(b, a, false, 0x09, num(src), dst);
}

pub fn addBase64(b: Buf, a: Allocator, dst: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 64, 0x03, dst, base, d);
}

pub fn subBase64(b: Buf, a: Allocator, dst: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 64, 0x2b, dst, base, d);
}

pub fn andBase64(b: Buf, a: Allocator, dst: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 64, 0x23, dst, base, d);
}

pub fn orBase64(b: Buf, a: Allocator, dst: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 64, 0x0b, dst, base, d);
}

pub fn xorBase64(b: Buf, a: Allocator, dst: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 64, 0x33, dst, base, d);
}

pub fn addIndexed64(b: Buf, a: Allocator, dst: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 64, 0x03, dst, base, index, scale, d);
}

pub fn subIndexed64(b: Buf, a: Allocator, dst: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 64, 0x2b, dst, base, index, scale, d);
}

pub fn andIndexed64(b: Buf, a: Allocator, dst: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 64, 0x23, dst, base, index, scale, d);
}

pub fn orIndexed64(b: Buf, a: Allocator, dst: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 64, 0x0b, dst, base, index, scale, d);
}

pub fn xorIndexed64(b: Buf, a: Allocator, dst: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 64, 0x33, dst, base, index, scale, d);
}

pub fn addBase32(b: Buf, a: Allocator, dst: Reg, base: Reg, d: i32) !void {
    assert(dst != .rsp);
    try mem(b, a, 32, 0x03, dst, base, d);
}

pub fn subBase32(b: Buf, a: Allocator, dst: Reg, base: Reg, d: i32) !void {
    assert(dst != .rsp);
    try mem(b, a, 32, 0x2b, dst, base, d);
}

pub fn andBase32(b: Buf, a: Allocator, dst: Reg, base: Reg, d: i32) !void {
    assert(dst != .rsp);
    try mem(b, a, 32, 0x23, dst, base, d);
}

pub fn orBase32(b: Buf, a: Allocator, dst: Reg, base: Reg, d: i32) !void {
    assert(dst != .rsp);
    try mem(b, a, 32, 0x0b, dst, base, d);
}

pub fn xorBase32(b: Buf, a: Allocator, dst: Reg, base: Reg, d: i32) !void {
    assert(dst != .rsp);
    try mem(b, a, 32, 0x33, dst, base, d);
}

pub fn addIndexed32(b: Buf, a: Allocator, dst: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    assert(dst != .rsp);
    try memIndexed(b, a, 32, 0x03, dst, base, index, scale, d);
}

pub fn subIndexed32(b: Buf, a: Allocator, dst: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    assert(dst != .rsp);
    try memIndexed(b, a, 32, 0x2b, dst, base, index, scale, d);
}

pub fn andIndexed32(b: Buf, a: Allocator, dst: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    assert(dst != .rsp);
    try memIndexed(b, a, 32, 0x23, dst, base, index, scale, d);
}

pub fn orIndexed32(b: Buf, a: Allocator, dst: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    assert(dst != .rsp);
    try memIndexed(b, a, 32, 0x0b, dst, base, index, scale, d);
}

pub fn xorIndexed32(b: Buf, a: Allocator, dst: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    assert(dst != .rsp);
    try memIndexed(b, a, 32, 0x33, dst, base, index, scale, d);
}

pub fn cmpReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, true, 0x39, num(src), dst);
}

pub fn cmpReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, false, 0x39, num(src), dst);
}

pub fn cmpBase64(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 64, 0x3b, r, base, d);
}

pub fn cmpIndexed64(b: Buf, a: Allocator, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 64, 0x3b, r, base, index, scale, d);
}

pub fn cmpMemBase64(b: Buf, a: Allocator, base: Reg, d: i32, r: Reg) !void {
    try mem(b, a, 64, 0x39, r, base, d);
}

pub fn cmpMemIndexed64(b: Buf, a: Allocator, base: Reg, index: Reg, scale: Scale, d: i32, r: Reg) !void {
    try memIndexed(b, a, 64, 0x39, r, base, index, scale, d);
}

pub fn testReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, true, 0x85, num(src), dst);
}

pub fn testReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, false, 0x85, num(src), dst);
}

pub fn testImm32(b: Buf, a: Allocator, dst: Reg, v: u32) !void {
    try rr(b, a, false, 0xf7, 0, dst);
    try imm(b, a, v);
}

pub fn testImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try rr(b, a, true, 0xf7, 0, dst);
    try imm(b, a, v);
}

pub fn btImm64(b: Buf, a: Allocator, r: Reg, bit: u6) !void {
    assert(r != .rsp);
    try rex(b, a, true, 0, 0, num(r), false);
    try b.appendSlice(a, &.{ 0x0f, 0xba, 0xe0 | low(r), bit });
}

fn bitCountOp(b: Buf, a: Allocator, f3: bool, w: bool, op: u8, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    if (f3) try b.append(a, 0xf3);
    try rex(b, a, w, num(dst), 0, num(src), false);
    try b.appendSlice(a, &.{ 0x0f, op, 0xc0 | (low(dst) << 3) | low(src) });
}

pub fn popcntReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try bitCountOp(b, a, true, true, 0xb8, dst, src);
}

pub fn popcntReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try bitCountOp(b, a, true, false, 0xb8, dst, src);
}

pub fn tzcntReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try bitCountOp(b, a, true, true, 0xbc, dst, src);
}

pub fn tzcntReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try bitCountOp(b, a, true, false, 0xbc, dst, src);
}

pub fn lzcntReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try bitCountOp(b, a, true, true, 0xbd, dst, src);
}

pub fn lzcntReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try bitCountOp(b, a, true, false, 0xbd, dst, src);
}

pub fn bsfReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try bitCountOp(b, a, false, true, 0xbc, dst, src);
}

pub fn bsfReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try bitCountOp(b, a, false, false, 0xbc, dst, src);
}

pub fn bsrReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try bitCountOp(b, a, false, true, 0xbd, dst, src);
}

pub fn bsrReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try bitCountOp(b, a, false, false, 0xbd, dst, src);
}

pub fn bswapReg64(b: Buf, a: Allocator, r: Reg) !void {
    assert(r != .rsp);
    try rex(b, a, true, 0, 0, num(r), false);
    try b.appendSlice(a, &.{ 0x0f, 0xc8 | low(r) });
}

pub fn bswapReg32(b: Buf, a: Allocator, r: Reg) !void {
    assert(r != .rsp);
    try rex(b, a, false, 0, 0, num(r), false);
    try b.appendSlice(a, &.{ 0x0f, 0xc8 | low(r) });
}

pub fn imulReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try rr(b, a, true, 0xaf, num(dst), src);
}

pub fn imulReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try rr(b, a, false, 0xaf, num(dst), src);
}

pub fn imulImm64(b: Buf, a: Allocator, dst: Reg, src: Reg, v: i32) !void {
    if (fits8(v)) {
        try rr(b, a, true, 0x6b, num(dst), src);
        try imm(b, a, @as(i8, @intCast(v)));
    } else {
        try rr(b, a, true, 0x69, num(dst), src);
        try imm(b, a, v);
    }
}

pub fn imulImm32(b: Buf, a: Allocator, dst: Reg, src: Reg, v: i32) !void {
    assert(dst != .rsp);
    if (fits8(v)) {
        try rr(b, a, false, 0x6b, num(dst), src);
        try imm(b, a, @as(i8, @intCast(v)));
    } else {
        try rr(b, a, false, 0x69, num(dst), src);
        try imm(b, a, v);
    }
}

pub fn cmovReg64(b: Buf, a: Allocator, cc: Cond, dst: Reg, src: Reg) !void {
    try rex(b, a, true, num(dst), 0, num(src), false);
    try b.appendSlice(a, &.{ 0x0f, 0x40 | @as(u8, @backingInt(cc)), 0xc0 | (low(dst) << 3) | low(src) });
}

pub fn movImm32(b: Buf, a: Allocator, dst: Reg, v: u32) !void {
    try rex(b, a, false, 0, 0, num(dst), false);
    try b.append(a, 0xb8 | low(dst));
    try imm(b, a, v);
}

pub fn movImmSignExt32(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try rex(b, a, true, 0, 0, num(dst), false);
    try b.appendSlice(a, &.{ 0xc7, 0xc0 | low(dst) });
    try imm(b, a, v);
}

pub fn movImm64(b: Buf, a: Allocator, dst: Reg, v: u64) !void {
    try rex(b, a, true, 0, 0, num(dst), false);
    try b.append(a, 0xb8 | low(dst));
    try imm(b, a, v);
}

pub fn movImmAuto(b: Buf, a: Allocator, dst: Reg, v: u64) !void {
    if (v <= 0xffff_ffff) {
        try movImm32(b, a, dst, @intCast(v));
    } else if (v >= 0xffff_ffff_8000_0000) {
        try movImmSignExt32(b, a, dst, @truncate(@as(i64, @bitCast(v))));
    } else {
        try movImm64(b, a, dst, v);
    }
}

pub fn addImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try alu(b, a, 0, dst, v);
}

pub fn adcImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    assert(dst != .rsp);
    try alu(b, a, 2, dst, v);
}

pub fn subImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try alu(b, a, 5, dst, v);
}

pub fn sbbImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    assert(dst != .rsp);
    try alu(b, a, 3, dst, v);
}

pub fn sbbImm8(b: Buf, a: Allocator, dst: Reg, v: i8) !void {
    assert(dst != .rsp);
    try rex(b, a, false, 0, 0, num(dst), num(dst) >= 4);
    try b.appendSlice(a, &.{ 0x80, 0xd8 | low(dst), @bitCast(v) });
}

pub fn andImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try alu(b, a, 4, dst, v);
}

pub fn orImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try alu(b, a, 1, dst, v);
}

pub fn xorImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try alu(b, a, 6, dst, v);
}

pub fn cmpImm64(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try alu(b, a, 7, dst, v);
}

pub fn addImm32(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try alu32(b, a, 0, dst, v);
}

pub fn subImm32(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try alu32(b, a, 5, dst, v);
}

pub fn andImm32(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try alu32(b, a, 4, dst, v);
}

pub fn orImm32(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try alu32(b, a, 1, dst, v);
}

pub fn xorImm32(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try alu32(b, a, 6, dst, v);
}

pub fn cmpImm32(b: Buf, a: Allocator, dst: Reg, v: i32) !void {
    try alu32(b, a, 7, dst, v);
}

pub fn shlImm64(b: Buf, a: Allocator, dst: Reg, count: u8) !void {
    try shift(b, a, 4, dst, count);
}

pub fn shlImm32(b: Buf, a: Allocator, dst: Reg, count: u8) !void {
    try shift32(b, a, 4, dst, count);
}

pub fn shlCl64(b: Buf, a: Allocator, dst: Reg) !void {
    try rr(b, a, true, 0xd3, 4, dst);
}

pub fn shlCl32(b: Buf, a: Allocator, dst: Reg) !void {
    assert(dst != .rsp);
    try rr(b, a, false, 0xd3, 4, dst);
}

pub fn shrImm64(b: Buf, a: Allocator, dst: Reg, count: u8) !void {
    try shift(b, a, 5, dst, count);
}

pub fn shrImm32(b: Buf, a: Allocator, dst: Reg, count: u8) !void {
    try shift32(b, a, 5, dst, count);
}

pub fn shrCl64(b: Buf, a: Allocator, dst: Reg) !void {
    try rr(b, a, true, 0xd3, 5, dst);
}

pub fn shrCl32(b: Buf, a: Allocator, dst: Reg) !void {
    assert(dst != .rsp);
    try rr(b, a, false, 0xd3, 5, dst);
}

pub fn rorImm64(b: Buf, a: Allocator, dst: Reg, count: u8) !void {
    try shift(b, a, 1, dst, count);
}

pub fn rorCl64(b: Buf, a: Allocator, dst: Reg) !void {
    try rr(b, a, true, 0xd3, 1, dst);
}

/// The high half of `dst` becomes zero.
pub fn rorImm32(b: Buf, a: Allocator, dst: Reg, count: u8) !void {
    try rr(b, a, false, 0xc1, 1, dst);
    try b.append(a, count % 32);
}

/// Rotates the low 16 bits of `dst` right by `count`, leaving the upper 48 bits unchanged.
pub fn rorImm16(b: Buf, a: Allocator, dst: Reg, count: u8) !void {
    assert(dst != .rsp);
    try b.append(a, 0x66);
    try rr(b, a, false, 0xc1, 1, dst);
    try b.append(a, count % 16);
}

pub fn rorCl32(b: Buf, a: Allocator, dst: Reg) !void {
    try rr(b, a, false, 0xd3, 1, dst);
}

pub fn sarImm64(b: Buf, a: Allocator, dst: Reg, count: u8) !void {
    try shift(b, a, 7, dst, count);
}

pub fn sarImm32(b: Buf, a: Allocator, dst: Reg, count: u8) !void {
    try shift32(b, a, 7, dst, count);
}

pub fn sarCl64(b: Buf, a: Allocator, dst: Reg) !void {
    try rr(b, a, true, 0xd3, 7, dst);
}

pub fn sarCl32(b: Buf, a: Allocator, dst: Reg) !void {
    assert(dst != .rsp);
    try rr(b, a, false, 0xd3, 7, dst);
}

/// 3-byte VEX GPR register-register encoding (`0xC4`, L=0, X'=1).
fn vexGpr(b: Buf, a: Allocator, map: u5, pp: u2, w: bool, op: u8, reg_d: Reg, vvvv: u4, rm: Reg) !void {
    assert(map == 2 or map == 3);
    const r = num(reg_d);
    const m = num(rm);
    const b1: u8 = ((~(r >> 3) & 1) << 7) | 0x40 | ((~(m >> 3) & 1) << 5) | map;
    const b2: u8 = (@as(u8, @intFromBool(w)) << 7) | ((~@as(u8, vvvv) & 0xf) << 3) | pp;
    try b.appendSlice(a, &.{ 0xc4, b1, b2, op, 0xc0 | ((r & 7) << 3) | (m & 7) });
}

/// BMI2 `shlx dst, src, count` (`dst = src << (count & 63)`, preserves flags).
pub fn shlxReg64(b: Buf, a: Allocator, dst: Reg, src: Reg, count: Reg) !void {
    try vexGpr(b, a, 2, 1, true, 0xf7, dst, @backingInt(count), src);
}

/// BMI2 `shlx dst32, src32, count32` (`dst = (src << (count & 31)) & 0xffffffff`, preserves flags).
pub fn shlxReg32(b: Buf, a: Allocator, dst: Reg, src: Reg, count: Reg) !void {
    assert(dst != .rsp);
    try vexGpr(b, a, 2, 1, false, 0xf7, dst, @backingInt(count), src);
}

/// BMI2 `sarx dst, src, count` (`dst = src >>a (count & 63)`, preserves flags).
pub fn sarxReg64(b: Buf, a: Allocator, dst: Reg, src: Reg, count: Reg) !void {
    try vexGpr(b, a, 2, 2, true, 0xf7, dst, @backingInt(count), src);
}

/// BMI2 `sarx dst32, src32, count32` (zero-extends 32-bit result to 64 bits, preserves flags).
pub fn sarxReg32(b: Buf, a: Allocator, dst: Reg, src: Reg, count: Reg) !void {
    assert(dst != .rsp);
    try vexGpr(b, a, 2, 2, false, 0xf7, dst, @backingInt(count), src);
}

/// BMI2 `shrx dst, src, count` (`dst = src >>u (count & 63)`, preserves flags).
pub fn shrxReg64(b: Buf, a: Allocator, dst: Reg, src: Reg, count: Reg) !void {
    try vexGpr(b, a, 2, 3, true, 0xf7, dst, @backingInt(count), src);
}

/// BMI2 `shrx dst32, src32, count32` (`dst = (src & 0xffffffff) >> (count & 31)`, preserves flags).
pub fn shrxReg32(b: Buf, a: Allocator, dst: Reg, src: Reg, count: Reg) !void {
    assert(dst != .rsp);
    try vexGpr(b, a, 2, 3, false, 0xf7, dst, @backingInt(count), src);
}

/// BMI2 `rorx dst, src, count` (64-bit, preserves flags).
pub fn rorxImm64(b: Buf, a: Allocator, dst: Reg, src: Reg, count: u8) !void {
    assert(count <= 63);
    try vexGpr(b, a, 3, 3, true, 0xf0, dst, 0, src);
    try b.append(a, count);
}

/// BMI2 `rorx dst32, src32, count` (the high half of `dst` becomes zero, preserves flags).
pub fn rorxImm32(b: Buf, a: Allocator, dst: Reg, src: Reg, count: u8) !void {
    try vexGpr(b, a, 3, 3, false, 0xf0, dst, 0, src);
    try b.append(a, count & 31);
}

/// BMI1 `andn dst, inv, src` (`dst = (~inv) & src`, updates flags).
pub fn andnReg64(b: Buf, a: Allocator, dst: Reg, inv: Reg, src: Reg) !void {
    try vexGpr(b, a, 2, 0, true, 0xf2, dst, @backingInt(inv), src);
}

/// BMI1 `andn dst32, inv32, src32` (`dst = ((~inv) & src) & 0xffffffff`, updates flags).
pub fn andnReg32(b: Buf, a: Allocator, dst: Reg, inv: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try vexGpr(b, a, 2, 0, false, 0xf2, dst, @backingInt(inv), src);
}

/// BMI1 `blsr dst, src` (`dst = src & (src - 1)`, sets ZF/SF/CF, clears OF).
pub fn blsrReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try vexGpr(b, a, 2, 0, true, 0xf3, @fromBackingInt(1), @backingInt(dst), src);
}

/// BMI1 `blsr dst32, src32` (`dst = (src & (src - 1)) & 0xffffffff`, sets ZF/SF/CF, clears OF).
pub fn blsrReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try vexGpr(b, a, 2, 0, false, 0xf3, @fromBackingInt(1), @backingInt(dst), src);
}

/// BMI1 `blsmsk dst, src` (`dst = src ^ (src - 1)`, sets ZF/SF/CF, clears OF).
pub fn blsmskReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try vexGpr(b, a, 2, 0, true, 0xf3, @fromBackingInt(2), @backingInt(dst), src);
}

/// BMI1 `blsmsk dst32, src32` (`dst = (src ^ (src - 1)) & 0xffffffff`, sets ZF/SF/CF, clears OF).
pub fn blsmskReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try vexGpr(b, a, 2, 0, false, 0xf3, @fromBackingInt(2), @backingInt(dst), src);
}

/// BMI1 `blsi dst, src` (`dst = src & (-src)`, sets ZF/SF/CF, clears OF).
pub fn blsiReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try vexGpr(b, a, 2, 0, true, 0xf3, @fromBackingInt(3), @backingInt(dst), src);
}

/// BMI1 `blsi dst32, src32` (`dst = (src & (-src)) & 0xffffffff`, sets ZF/SF/CF, clears OF).
pub fn blsiReg32(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    assert(dst != .rsp);
    try vexGpr(b, a, 2, 0, false, 0xf3, @fromBackingInt(3), @backingInt(dst), src);
}

/// BMI2 `bzhi dst, src, index` (`dst = src & ((1 << (index & 0xff)) - 1)`, saturates to `src` for index >= 64).
pub fn bzhiReg64(b: Buf, a: Allocator, dst: Reg, src: Reg, index: Reg) !void {
    assert(dst != .rsp);
    try vexGpr(b, a, 2, 0, true, 0xf5, dst, @backingInt(index), src);
}

/// BMI2 `bzhi dst32, src32, index32` (zero-extends 32-bit result to 64 bits, saturates for index >= 32).
pub fn bzhiReg32(b: Buf, a: Allocator, dst: Reg, src: Reg, index: Reg) !void {
    assert(dst != .rsp);
    try vexGpr(b, a, 2, 0, false, 0xf5, dst, @backingInt(index), src);
}

pub fn neg64(b: Buf, a: Allocator, r: Reg) !void {
    try rr(b, a, true, 0xf7, 3, r);
}

pub fn neg32(b: Buf, a: Allocator, r: Reg) !void {
    assert(r != .rsp);
    try rr(b, a, false, 0xf7, 3, r);
}

pub fn mulReg64(b: Buf, a: Allocator, r: Reg) !void {
    try rr(b, a, true, 0xf7, 4, r);
}

pub fn imulWideReg64(b: Buf, a: Allocator, r: Reg) !void {
    try rr(b, a, true, 0xf7, 5, r);
}

pub fn divReg64(b: Buf, a: Allocator, r: Reg) !void {
    try rr(b, a, true, 0xf7, 6, r);
}

pub fn idivReg64(b: Buf, a: Allocator, r: Reg) !void {
    try rr(b, a, true, 0xf7, 7, r);
}

pub fn callReg64(b: Buf, a: Allocator, r: Reg) !void {
    try rr(b, a, false, 0xff, 2, r);
}

pub fn callRipRel32(b: Buf, a: Allocator, rel: i32) !void {
    try b.appendSlice(a, &.{ 0xff, 0x15 });
    try imm(b, a, rel);
}

pub fn jmpReg64(b: Buf, a: Allocator, r: Reg) !void {
    try rr(b, a, false, 0xff, 4, r);
}

pub fn jmpRipRel32(b: Buf, a: Allocator, rel: i32) !void {
    try b.appendSlice(a, &.{ 0xff, 0x25 });
    try imm(b, a, rel);
}

pub fn jmpRel8(b: Buf, a: Allocator, rel: i8) !void {
    try b.appendSlice(a, &.{0xeb});
    try imm(b, a, rel);
}

pub fn jmpRel32(b: Buf, a: Allocator, rel: i32) !void {
    try b.appendSlice(a, &.{0xe9});
    try imm(b, a, rel);
}

pub fn callRel32(b: Buf, a: Allocator, rel: i32) !void {
    try b.appendSlice(a, &.{0xe8});
    try imm(b, a, rel);
}

pub fn jccRel8(b: Buf, a: Allocator, cc: Cond, rel: i8) !void {
    try b.appendSlice(a, &.{0x70 | @as(u8, @backingInt(cc))});
    try imm(b, a, rel);
}

pub fn jccRel32(b: Buf, a: Allocator, cc: Cond, rel: i32) !void {
    try b.appendSlice(a, &.{ 0x0f, 0x80 | @as(u8, @backingInt(cc)) });
    try imm(b, a, rel);
}

pub fn leaRipRel32(b: Buf, a: Allocator, dst: Reg, rel: i32) !void {
    try rex(b, a, true, num(dst), 0, 0, false);
    try b.appendSlice(a, &.{ 0x8d, (low(dst) << 3) | 5 });
    try imm(b, a, rel);
}

/// mov dst, [rip + rel]
pub fn loadRipRel32(b: Buf, a: Allocator, dst: Reg, rel: i32) !void {
    try rex(b, a, true, num(dst), 0, 0, false);
    try b.appendSlice(a, &.{ 0x8b, (low(dst) << 3) | 5 });
    try imm(b, a, rel);
}

pub fn leaBase64(b: Buf, a: Allocator, dst: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 64, 0x8d, dst, base, d);
}

pub fn leaBase32(b: Buf, a: Allocator, dst: Reg, base: Reg, d: i32) !void {
    assert(dst != .rsp);
    try mem(b, a, 32, 0x8d, dst, base, d);
}

pub fn leaIndexed64(b: Buf, a: Allocator, dst: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 64, 0x8d, dst, base, index, scale, d);
}

pub fn leaIndexed32(b: Buf, a: Allocator, dst: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    assert(dst != .rsp);
    try memIndexed(b, a, 32, 0x8d, dst, base, index, scale, d);
}

pub fn loadBase64(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 64, 0x8b, r, base, d);
}

pub fn loadIndexed64(b: Buf, a: Allocator, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 64, 0x8b, r, base, index, scale, d);
}

pub fn loadIndexed32(b: Buf, a: Allocator, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 32, 0x8b, r, base, index, scale, d);
}

pub fn loadIndexed16(b: Buf, a: Allocator, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 32, 0xb7, r, base, index, scale, d);
}

pub fn loadIndexed8Z(b: Buf, a: Allocator, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 32, 0xb6, r, base, index, scale, d);
}

pub fn loadSextBase8(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    assert(r != .rsp);
    try mem(b, a, 64, 0xbe, r, base, d);
}

pub fn loadSextBase16(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    assert(r != .rsp);
    try mem(b, a, 64, 0xbf, r, base, d);
}

pub fn loadSextBase32(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    assert(r != .rsp);
    try mem(b, a, 64, 0x63, r, base, d);
}

pub fn loadSextIndexed8(b: Buf, a: Allocator, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    assert(r != .rsp);
    try memIndexed(b, a, 64, 0xbe, r, base, index, scale, d);
}

pub fn loadSextIndexed16(b: Buf, a: Allocator, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    assert(r != .rsp);
    try memIndexed(b, a, 64, 0xbf, r, base, index, scale, d);
}

pub fn loadSextIndexed32(b: Buf, a: Allocator, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    assert(r != .rsp);
    try memIndexed(b, a, 64, 0x63, r, base, index, scale, d);
}

pub fn loadRsp64(b: Buf, a: Allocator, r: Reg, d: i32) !void {
    try mem(b, a, 64, 0x8b, r, .rsp, d);
}

pub fn sfiLoad64(b: Buf, a: Allocator, r: Reg, idx: Reg) !void {
    try indexed(b, a, true, 0x8b, r, idx);
}

pub fn loadBase32(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 32, 0x8b, r, base, d);
}

pub fn loadBase16(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 32, 0xb7, r, base, d);
}

pub fn storeBase16(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 16, 0x89, r, base, d);
}

pub fn loadBase8(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 8, 0x8a, r, base, d);
}

pub fn loadBase8Z(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 32, 0xb6, r, base, d);
}

pub fn loadRsp8(b: Buf, a: Allocator, r: Reg, d: i32) !void {
    try mem(b, a, 8, 0x8a, r, .rsp, d);
}

pub fn sfiLoad8(b: Buf, a: Allocator, r: Reg, idx: Reg) !void {
    assert(r != idx);
    try xorReg32(b, a, r, r);
    try indexed(b, a, false, 0x8a, r, idx);
}

pub fn storeBase64(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 64, 0x89, r, base, d);
}

pub fn storeIndexed64(b: Buf, a: Allocator, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 64, 0x89, r, base, index, scale, d);
}

pub fn storeIndexed32(b: Buf, a: Allocator, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 32, 0x89, r, base, index, scale, d);
}

pub fn storeIndexed16(b: Buf, a: Allocator, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 16, 0x89, r, base, index, scale, d);
}

pub fn storeIndexed8(b: Buf, a: Allocator, r: Reg, base: Reg, index: Reg, scale: Scale, d: i32) !void {
    try memIndexed(b, a, 8, 0x88, r, base, index, scale, d);
}

pub fn storeRsp64(b: Buf, a: Allocator, r: Reg, d: i32) !void {
    try mem(b, a, 64, 0x89, r, .rsp, d);
}

pub fn storeRspXmm(b: Buf, a: Allocator, index: u4, d: i32) !void {
    try rspXmm(b, a, index, 0x11, d);
}

pub fn loadRspXmm(b: Buf, a: Allocator, index: u4, d: i32) !void {
    try rspXmm(b, a, index, 0x10, d);
}

/// MOVUPS
fn rspXmm(b: Buf, a: Allocator, index: u4, op: u8, d: i32) !void {
    if (index >= 8) try b.append(a, 0x44);
    try b.appendSlice(a, &.{ 0x0f, op, 0x84 | @as(u8, index & 7) << 3, 0x24 });
    try imm(b, a, d);
}

pub fn sfiStore64(b: Buf, a: Allocator, idx: Reg, r: Reg) !void {
    try indexed(b, a, true, 0x89, r, idx);
}

pub fn storeBase32(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 32, 0x89, r, base, d);
}

pub fn storeBase8(b: Buf, a: Allocator, r: Reg, base: Reg, d: i32) !void {
    try mem(b, a, 8, 0x88, r, base, d);
}

pub fn storeImmBase8(b: Buf, a: Allocator, base: Reg, d: i32, v: u8) !void {
    try mem(b, a, 8, 0xc6, .rax, base, d);
    try imm(b, a, v);
}

pub fn storeImmBase16(b: Buf, a: Allocator, base: Reg, d: i32, v: u16) !void {
    try mem(b, a, 16, 0xc7, .rax, base, d);
    try imm(b, a, v);
}

pub fn storeImmBase32(b: Buf, a: Allocator, base: Reg, d: i32, v: u32) !void {
    try mem(b, a, 32, 0xc7, .rax, base, d);
    try imm(b, a, v);
}

pub fn storeImmBase64(b: Buf, a: Allocator, base: Reg, d: i32, v: i32) !void {
    try mem(b, a, 64, 0xc7, .rax, base, d);
    try imm(b, a, v);
}

pub fn storeImmIndexed8(b: Buf, a: Allocator, base: Reg, index: Reg, scale: Scale, d: i32, v: u8) !void {
    try memIndexed(b, a, 8, 0xc6, .rax, base, index, scale, d);
    try imm(b, a, v);
}

pub fn storeImmIndexed16(b: Buf, a: Allocator, base: Reg, index: Reg, scale: Scale, d: i32, v: u16) !void {
    try memIndexed(b, a, 16, 0xc7, .rax, base, index, scale, d);
    try imm(b, a, v);
}

pub fn storeImmIndexed32(b: Buf, a: Allocator, base: Reg, index: Reg, scale: Scale, d: i32, v: u32) !void {
    try memIndexed(b, a, 32, 0xc7, .rax, base, index, scale, d);
    try imm(b, a, v);
}

pub fn storeImmIndexed64(b: Buf, a: Allocator, base: Reg, index: Reg, scale: Scale, d: i32, v: i32) !void {
    try memIndexed(b, a, 64, 0xc7, .rax, base, index, scale, d);
    try imm(b, a, v);
}

pub fn sfiStore8(b: Buf, a: Allocator, idx: Reg, r: Reg) !void {
    try indexed(b, a, false, 0x88, r, idx);
}

pub fn sfiSubFuel(b: Buf, a: Allocator, units: u16) !void {
    assert(units != 0);
    try subImm64(b, a, .r14, units);
}

pub fn sfiHostcall(b: Buf, a: Allocator, slot: u8) !void {
    assert(slot == 0 or slot == 8 or slot == 16);
    try b.appendSlice(a, &.{ 0x41, 0xff, 0x55, slot });
}

pub fn setccReg(b: Buf, a: Allocator, cc: Cond, dst: Reg) !void {
    assert(dst != .rsp);
    try rex(b, a, false, 0, 0, num(dst), num(dst) >= 4);
    try b.appendSlice(a, &.{ 0x0f, 0x90 | @as(u8, @backingInt(cc)), 0xc0 | low(dst) });
}

pub fn forward(c: anytype, cc: Cond) !usize {
    try jccRel8(c.b, c.a, cc, 0);
    return c.b.items.len;
}

pub fn bind(c: anytype, end: usize) void {
    assert(c.b.items.len - end <= 127);
    c.b.items[end - 1] = @intCast(c.b.items.len - end);
}
