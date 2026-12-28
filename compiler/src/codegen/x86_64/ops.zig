const std = @import("std");
const enc = @import("enc.zig");
const evex = @import("enc_evex.zig");
const ssa = @import("../../ir/ssa/mod.zig");

pub fn emit(c: anytype, x: ssa.Inst) !void {
    const b = c.b;
    const a = c.a;
    switch (x.op) {
        .memchr => return memchr(c, x),
        .adds_c, .subs_b => {
            try c.read(x.lhs, .rax);
            try c.read(x.rhs, .r10);
            if (c.f.insts.items(.ty)[x.lhs] == .u16) {
                try b.appendSlice(a, &.{ 0x66, 0x44, if (x.op == .adds_c) 0x01 else 0x29, 0xd0 });
            } else if (x.op == .adds_c) try enc.addReg64(b, a, .rax, .r10) else try enc.subReg64(b, a, .rax, .r10);
            // Both unsigned overflow and borrow are CF on x86.
            return b.appendSlice(a, &.{ 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0 }); // setc al; movzx eax,al
        },
        .atomic_fence => {
            const fence = ssa.Barrier.decode(x.aux) orelse return error.UnsupportedOp;
            return switch (fence.kind) {
                .compiler => {},
                .full => b.appendSlice(a, (ssa.Barrier{ .kind = .mfence }).x86_64().?),
                .dmb, .dsb, .isb, .hint, .pause, .lfence, .mfence, .sfence, .breakpoint => b.appendSlice(
                    a,
                    fence.x86_64() orelse return error.UnsupportedOp,
                ),
            };
        },
        else => {},
    }
    try c.read(x.lhs, .r10);
    const width = x.ty.atomicWidth() orelse return error.UnsupportedOp;
    const wide = width == .double;
    const word = width == .half;
    const byte = width == .byte;
    const rex: u8 = if (wide) 0x49 else 0x41;
    // TSO provides acquire/release on naturally aligned loads/stores.
    if (x.op == .atomic_load or x.op == .atomic_rmw_and or x.op == .atomic_rmw_or or x.op == .atomic_rmw_xor) {
        if (byte or word) {
            try b.appendSlice(a, &.{ rex, 0x0f, if (word) 0xb7 else 0xb6, 0x02 });
        } else {
            try b.appendSlice(a, &.{ rex, 0x8b, 0x02 });
        }
        if (x.op == .atomic_load) return;
        try c.read(x.rhs, .r11);
        // Failed cmpxchg refreshes the expected value in RAX.
        const retry = b.items.len;
        try enc.movReg64(b, a, .rcx, .rax);
        switch (x.op) {
            .atomic_rmw_and => try enc.andReg64(b, a, .rcx, .r11),
            .atomic_rmw_or => try enc.orReg64(b, a, .rcx, .r11),
            .atomic_rmw_xor => try enc.xorReg64(b, a, .rcx, .r11),
            else => unreachable,
        }
        try cmpxchg(c, rex, byte, word);
        return enc.jccRel8(b, a, .ne, back(c, retry));
    }
    try c.read(x.rhs, .rax);
    if (x.op == .atomic_rmw_sub) try enc.neg64(b, a, .rax);
    if (word and x.op != .atomic_cas) try b.append(a, 0x66);
    switch (x.op) {
        .atomic_store => return b.appendSlice(a, &.{ rex, if (byte) 0x88 else 0x89, 0x02 }),
        .atomic_rmw_add, .atomic_rmw_sub => {
            try b.appendSlice(a, &.{ 0xf0, rex, 0x0f, if (byte) 0xc0 else 0xc1, 0x02 });
        },
        .atomic_rmw_xchg => try b.appendSlice(a, &.{ rex, if (byte) 0x86 else 0x87, 0x02 }),
        .atomic_cas => {
            try c.read(x.aux, .rcx);
            try cmpxchg(c, rex, byte, word);
            // On success even EAX can retain high bits from expected.
            if (x.ty == .u32) try b.appendSlice(a, &.{ 0x89, 0xc0 });
        },
        else => unreachable,
    }
    if (byte) try b.appendSlice(a, &.{ 0x0f, 0xb6, 0xc0 });
    if (word) try b.appendSlice(a, &.{ 0x0f, 0xb7, 0xc0 });
}

fn cmpxchg(c: anytype, rex: u8, byte: bool, word: bool) !void {
    if (word) try c.b.append(c.a, 0x66);
    // lock cmpxchg [r10],cl/ecx/rcx
    try c.b.appendSlice(c.a, &.{ 0xf0, rex, 0x0f, if (byte) 0xb0 else 0xb1, 0x0a });
}

// Local short jumps within fixed instruction sequences only.
fn back(c: anytype, start: usize) i8 {
    return -@as(i8, @intCast(c.b.items.len + 2 - start));
}

const forward = enc.forward;
const bind = enc.bind;

/// Whether `.memchr` at instruction `i` emits 256/512-bit YMM/ZMM instructions requiring `vzeroupper`.
pub fn memchrUsesUpper(f: *const ssa.Function, i: usize, strict: bool, cpu: anytype) bool {
    if (strict) return false;
    const len_id = f.insts.items(.aux)[i];
    const const_len: ?u64 = if (f.insts.items(.op)[len_id] == .const_u64) f.constValueAt(len_id) else null;
    const use_512 = cpu.avx512f and cpu.avx512bw and (const_len == null or const_len.? >= 64);
    const use_256 = cpu.avx and cpu.avx2 and (const_len == null or const_len.? >= 32);
    return use_512 or use_256;
}

fn memchr(c: anytype, x: ssa.Inst) !void {
    const b = c.b;
    const a = c.a;
    const const_len: ?u64 = if (c.f.insts.items(.op)[x.aux] == .const_u64) c.f.constValueAt(x.aux) else null;
    try c.read(x.lhs, .rcx);
    try c.read(x.rhs, .r10);
    try c.read(x.aux, .r11);
    if (const_len) |n| {
        if (n == 0) {
            try enc.movReg64(b, a, .rax, .r11);
            try enc.subImm64(b, a, .rax, 1);
            return;
        }
        if (n < 16) {
            try enc.xorReg32(b, a, .rax, .rax);
            const scalar = b.items.len;
            try b.appendSlice(a, &.{ 0x44, 0x38, 0x14, 0x01 }); // cmp [rcx+rax], r10b
            const done = try forward(c, .e);
            try enc.addImm64(b, a, .rax, 1);
            try enc.subImm64(b, a, .r11, 1);
            try enc.jccRel8(b, a, .ne, back(c, scalar));
            try enc.movImmAuto(b, a, .rax, 0xffffffffffffffff);
            bind(c, done);
            return;
        }
    }
    const use_512 = !c.strict and c.cpu.avx512f and c.cpu.avx512bw and (const_len == null or const_len.? >= 64);
    const use_256 = !c.strict and c.cpu.avx and c.cpu.avx2 and (const_len == null or const_len.? >= 32);
    try enc.xorReg32(b, a, .rax, .rax);
    if (use_512) {
        std.debug.assert(c.has_ymm);
        try evex.vpbroadcastbGpr(b, a, .v512, 0, .r10);
        const scan64 = b.items.len;
        try enc.cmpImm64(b, a, .r11, 64);
        const tail64 = try forward(c, .b);
        try evex.vmovdqu8LoadIndexed(b, a, .v512, 1, .rcx, .rax, .x1, 0);
        try evex.vpcmpeqb(b, a, .v512, 1, 1, 0);
        try evex.kmovqGpr(b, a, .rdx, 1);
        try enc.testReg64(b, a, .rdx, .rdx);
        const hit64 = try forward(c, .ne);
        try enc.addImm64(b, a, .rax, 64);
        try enc.subImm64(b, a, .r11, 64);
        try enc.jmpRel8(b, a, back(c, scan64));

        bind(c, tail64);
        var hit32: ?usize = null;
        if (use_256) {
            try enc.cmpImm64(b, a, .r11, 32);
            const skip32 = try forward(c, .b);
            try b.appendSlice(a, &.{
                0xc5, 0xfe, 0x6f, 0x0c, 0x01, // vmovdqu ymm1, [rcx+rax]
                0xc5, 0xf5, 0x74, 0xc8, // vpcmpeqb ymm1, ymm1, ymm0
                0xc5, 0xfd, 0xd7, 0xd1, // vpmovmskb edx, ymm1
                0x85, 0xd2, // test edx, edx
            });
            hit32 = try forward(c, .ne);
            try enc.addImm64(b, a, .rax, 32);
            try enc.subImm64(b, a, .r11, 32);
            bind(c, skip32);
        }
        try enc.cmpImm64(b, a, .r11, 16);
        const skip16 = try forward(c, .b);
        if (c.cpu.avx) {
            try b.appendSlice(a, &.{
                0xc5, 0xfa, 0x6f, 0x0c, 0x01, // vmovdqu xmm1, [rcx+rax]
                0xc5, 0xf1, 0x74, 0xc8, // vpcmpeqb xmm1, xmm1, xmm0
                0xc5, 0xf9, 0xd7, 0xd1, // vpmovmskb edx, xmm1
                0x85, 0xd2, // test edx, edx
            });
        } else {
            try b.appendSlice(a, &.{
                0xf3, 0x0f, 0x6f, 0x0c, 0x01, // movdqu xmm1, [rcx+rax]
                0x66, 0x0f, 0x74, 0xc8, // pcmpeqb xmm1, xmm0
                0x66, 0x0f, 0xd7, 0xd1, // pmovmskb edx, xmm1
                0x85, 0xd2, // test edx, edx
            });
        }
        const hit16 = try forward(c, .ne);
        try enc.addImm64(b, a, .rax, 16);
        try enc.subImm64(b, a, .r11, 16);
        bind(c, skip16);

        try enc.testReg64(b, a, .r11, .r11);
        const empty = try forward(c, .e);
        const scalar = b.items.len;
        try b.appendSlice(a, &.{ 0x44, 0x38, 0x14, 0x01 }); // cmp [rcx+rax], r10b
        const done = try forward(c, .e);
        try enc.addImm64(b, a, .rax, 1);
        try enc.subImm64(b, a, .r11, 1);
        try enc.jccRel8(b, a, .ne, back(c, scalar));
        bind(c, empty);
        try enc.movImmAuto(b, a, .rax, 0xffffffffffffffff);
        try enc.jmpRel8(b, a, 0);
        const miss = b.items.len;
        bind(c, hit64);
        if (hit32) |h| bind(c, h);
        bind(c, hit16);
        if (c.cpu.bmi1) {
            try enc.tzcntReg64(b, a, .rdx, .rdx);
        } else {
            try enc.bsfReg64(b, a, .rdx, .rdx);
        }
        try enc.addReg64(b, a, .rax, .rdx);
        bind(c, done);
        bind(c, miss);
        return;
    }
    const step: i32 = if (use_256) 32 else 16;
    if (use_256) {
        std.debug.assert(c.has_ymm);
        try b.appendSlice(a, &.{
            0xc4, 0xc1, 0x79, 0x6e, 0xc2, // vmovd xmm0, r10d
            0xc4, 0xe2, 0x7d, 0x78, 0xc0, // vpbroadcastb ymm0, xmm0
        });
    } else if (!c.strict and c.cpu.avx and c.cpu.avx2) {
        try b.appendSlice(a, &.{
            0xc4, 0xc1, 0x79, 0x6e, 0xc2, // vmovd xmm0, r10d
            0xc4, 0xe2, 0x79, 0x78, 0xc0, // vpbroadcastb xmm0, xmm0
        });
    } else {
        try b.appendSlice(a, &.{
            0x66, 0x41, 0x0f, 0x6e, 0xc2, // movd xmm0,r10d
            0x66, 0x0f, 0x60, 0xc0, // punpcklbw xmm0,xmm0
            0x66, 0x0f, 0x61, 0xc0, // punpcklwd xmm0,xmm0
            0x66, 0x0f, 0x70, 0xc0, 0, // pshufd xmm0,xmm0,0
        });
    }
    const scan = b.items.len;
    try enc.cmpImm64(b, a, .r11, step);
    const tail = try forward(c, .b);
    if (use_256) {
        try b.appendSlice(a, &.{
            0xc5, 0xfe, 0x6f, 0x0c, 0x01, // vmovdqu ymm1,[rcx+rax]
            0xc5, 0xf5, 0x74, 0xc8, // vpcmpeqb ymm1,ymm1,ymm0
            0xc5, 0xfd, 0xd7, 0xd1, // vpmovmskb edx,ymm1
            0x85, 0xd2, // test edx,edx
        });
    } else if (!c.strict and c.cpu.avx) {
        try b.appendSlice(a, &.{
            0xc5, 0xfa, 0x6f, 0x0c, 0x01, // vmovdqu xmm1,[rcx+rax]
            0xc5, 0xf1, 0x74, 0xc8, // vpcmpeqb xmm1,xmm1,xmm0
            0xc5, 0xf9, 0xd7, 0xd1, // vpmovmskb edx,xmm1
            0x85, 0xd2, // test edx,edx
        });
    } else {
        try b.appendSlice(a, &.{
            0xf3, 0x0f, 0x6f, 0x0c, 0x01, // movdqu xmm1,[rcx+rax]
            0x66, 0x0f, 0x74, 0xc8, // pcmpeqb xmm1,xmm0
            0x66, 0x0f, 0xd7, 0xd1, // pmovmskb edx,xmm1
            0x85, 0xd2, // test edx,edx
        });
    }
    const hit = try forward(c, .ne);
    try enc.addImm64(b, a, .rax, step);
    try enc.subImm64(b, a, .r11, step);
    try enc.jmpRel8(b, a, back(c, scan));

    bind(c, tail);
    try enc.testReg64(b, a, .r11, .r11);
    const empty = try forward(c, .e);
    const scalar = b.items.len;
    try b.appendSlice(a, &.{ 0x44, 0x38, 0x14, 0x01 }); // cmp [rcx+rax],r10b
    const done = try forward(c, .e);
    try enc.addImm64(b, a, .rax, 1);
    try enc.subImm64(b, a, .r11, 1);
    try enc.jccRel8(b, a, .ne, back(c, scalar));
    bind(c, empty);
    try enc.movImmAuto(b, a, .rax, 0xffffffffffffffff);
    try enc.jmpRel8(b, a, 0);
    const miss = b.items.len;
    bind(c, hit);
    if (c.cpu.bmi1) {
        try enc.tzcntReg32(b, a, .rdx, .rdx);
    } else {
        try enc.bsfReg32(b, a, .rdx, .rdx);
    }
    try enc.addReg64(b, a, .rax, .rdx);
    bind(c, done);
    bind(c, miss);
}
