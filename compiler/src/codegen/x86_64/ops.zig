const enc = @import("enc.zig");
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
                .dmb, .dsb, .isb, .hint, .pause, .lfence, .mfence, .sfence, .breakpoint => b.appendSlice(a, fence.x86_64() orelse return error.UnsupportedOp),
            };
        },
        else => {},
    }
    try c.read(x.lhs, .r10);
    const wide = switch (x.ty) {
        .u64 => true,
        .u32, .u16, .u8 => false,
        .void, .i1, .ptr, .f32, .f64, .u8x8, .u8x16, .u16x4, .u16x8, .u32x2, .u32x4, .u64x1, .u64x2, .f32x2, .f32x4, .f64x1, .f64x2, .pair64, .pair_ff, .pair_if, .pair_fi, .pair_quad, .floats3, .floats4, .quad_lo, .quad_hi, .arm_result, .variadic_ptr, .sysv_ptr, .win64_ptr => return error.UnsupportedOp,
    };
    const word = x.ty == .u16;
    const byte = x.ty == .u8;
    const rex: u8 = if (wide) 0x49 else 0x41;
    // TSO provides acquire/release on naturally aligned loads/stores.
    if (x.op == .atomic_load or x.op == .atomic_rmw_and or x.op == .atomic_rmw_or or x.op == .atomic_rmw_xor) {
        if (byte or word) try b.appendSlice(a, &.{ rex, 0x0f, if (word) 0xb7 else 0xb6, 0x02 }) else try b.appendSlice(a, &.{ rex, 0x8b, 0x02 });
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

fn memchr(c: anytype, x: ssa.Inst) !void {
    const b = c.b;
    const a = c.a;
    try c.read(x.lhs, .rcx);
    try c.read(x.rhs, .r10);
    try c.read(x.aux, .r11);
    try enc.xorReg32(b, a, .rax, .rax);
    try b.appendSlice(a, &.{
        0x66, 0x41, 0x0f, 0x6e, 0xc2, // movd xmm0,r10d
        0x66, 0x0f, 0x60, 0xc0, // punpcklbw xmm0,xmm0
        0x66, 0x0f, 0x61, 0xc0, // punpcklwd xmm0,xmm0
        0x66, 0x0f, 0x70, 0xc0, 0, // pshufd xmm0,xmm0,0
    });
    const scan = b.items.len;
    try enc.cmpImm64(b, a, .r11, 16);
    const tail = try forward(c, .b);
    try b.appendSlice(a, &.{
        0xf3, 0x0f, 0x6f, 0x0c, 0x01, // movdqu xmm1,[rcx+rax]
        0x66, 0x0f, 0x74, 0xc8, // pcmpeqb xmm1,xmm0
        0x66, 0x0f, 0xd7, 0xd1, // pmovmskb edx,xmm1
        0x85, 0xd2, // test edx,edx
    });
    const hit = try forward(c, .ne);
    try enc.addImm64(b, a, .rax, 16);
    try enc.subImm64(b, a, .r11, 16);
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
    try b.appendSlice(a, &.{ 0x0f, 0xbc, 0xd2 }); // bsf edx,edx
    try enc.addReg64(b, a, .rax, .rdx);
    bind(c, done);
    bind(c, miss);
}
