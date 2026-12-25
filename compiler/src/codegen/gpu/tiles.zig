//! Whole tiles, 1D groups of 256 threads. Bind separate row-major buffers,
//! inputs first. Sum broadcasts to each lane, transpose handles 1024 words
//! per group. GEMM uses FP32 accumulators, FP16 inputs on PTX, FP32 on Metal.
const std = @import("std");
const gpu = @import("mod.zig");
const testing = std.testing;

pub const Primitive = enum { sum32, transpose32, gemm512 };

pub fn emit(primitive: Primitive, target: gpu.GpuTarget) ![:0]const u8 {
    return switch (target) {
        .metal_msl => switch (primitive) {
            .sum32 => msl ++ sum,
            .transpose32 => msl ++ transpose,
            .gemm512 => msl ++ gemm,
        },
        .nvidia_ptx => switch (primitive) {
            .sum32 => ptx ++ shuffle,
            .transpose32 => ptx ++ shared,
            .gemm512 => ptx ++ mma,
        },
        .spirv, .wgsl => error.UnsupportedGpuOp,
    };
}

const msl =
    \\#include <metal_stdlib>
    \\#include <metal_simdgroup_matrix>
    \\using namespace metal;
    \\
;
const sum =
    \\kernel void sum32(device const uint *src [[buffer(0)]], device uint *dst [[buffer(1)]],
    \\                  uint i [[thread_position_in_grid]]) {
    \\    dst[i] = simd_sum(src[i]);
    \\}
;

// XOR permutes 32 word banks for either fixed coordinate.
const transpose =
    \\kernel void transpose32(device const uint *src [[buffer(0)]], device uint *dst [[buffer(1)]],
    \\                        uint tid [[thread_index_in_threadgroup]], uint tile [[threadgroup_position_in_grid]]) {
    \\    threadgroup uint scratch[32][32];
    \\    uint x = tid % 32, start = tid / 32, base = tile * 1024;
    \\    for (uint y = start; y < 32; y += 8)
    \\        scratch[y][x ^ y] = src[base + y * 32 + x];
    \\    threadgroup_barrier(mem_flags::mem_threadgroup);
    \\    for (uint y = start; y < 32; y += 8)
    \\        dst[base + y * 32 + x] = scratch[x][x ^ y];
    \\}
;

// 32768 threads. Each SIMD group owns a 16x16 output tile, reusing
// each loaded fragment twice without barriers on the K loop.
const gemm =
    \\kernel void gemm512(device const float *a [[buffer(0)]], device const float *b [[buffer(1)]],
    \\                    device float *c [[buffer(2)]], uint tid [[thread_position_in_grid]]) {
    \\    uint tile = tid / 32, row = (tile / 32) * 16, col = (tile % 32) * 16;
    \\    simdgroup_float8x8 acc[2][2];
    \\    #pragma unroll
    \\    for (int i = 0; i < 2; ++i) {
    \\        #pragma unroll
    \\        for (int j = 0; j < 2; ++j)
    \\            acc[i][j] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);
    \\    }
    \\    for (uint k = 0; k < 512; k += 8) {
    \\        simdgroup_float8x8 l[2], r[2];
    \\        #pragma unroll
    \\        for (int i = 0; i < 2; ++i) {
    \\            simdgroup_load(l[i], a + (row + i*8)*512 + k, 512ul);
    \\            simdgroup_load(r[i], b + k*512 + col + i*8, 512ul);
    \\        }
    \\        #pragma unroll
    \\        for (int i = 0; i < 2; ++i) {
    \\            #pragma unroll
    \\            for (int j = 0; j < 2; ++j)
    \\                simdgroup_multiply_accumulate(acc[i][j], l[i], r[j], acc[i][j]);
    \\        }
    \\    }
    \\    #pragma unroll
    \\    for (int i = 0; i < 2; ++i) {
    \\        #pragma unroll
    \\        for (int j = 0; j < 2; ++j)
    \\            simdgroup_store(acc[i][j], c + (row + i*8)*512 + col + j*8, 512ul);
    \\    }
    \\}
;

const ptx =
    \\.version 8.4
    \\.target sm_80
    \\.address_size 64
    \\
;

const shuffle =
    \\.visible .entry sum32(.param .u64 src, .param .u64 dst) .reqntid 256,1,1 {
    \\    .reg .u64 a,b,off;
    \\    .reg .u32 i,j,x,y,d;
    \\    .reg .pred p;
    \\    ld.param.u64 a,[src]; ld.param.u64 b,[dst];
    \\    mov.u32 i,%ctaid.x; mov.u32 j,%tid.x;
    \\    mad.lo.u32 i,i,256,j;
    \\    mul.wide.u32 off,i,4;
    \\    add.u64 a,a,off; add.u64 b,b,off;
    \\    ld.global.u32 x,[a];
    \\    mov.u32 d,16;
    \\again:
    \\    shfl.sync.bfly.b32 y,x,d,31,0xffffffff;
    \\    add.u32 x,x,y;
    \\    shr.u32 d,d,1;
    \\    setp.ne.u32 p,d,0;
    \\    @p bra again;
    \\    st.global.u32 [b],x;
    \\    ret;
    \\}
;

const shared =
    \\.visible .entry transpose32(.param .u64 src, .param .u64 dst) .reqntid 256,1,1 {
    \\    .shared .align 128 .b32 tile[1024];
    \\    .reg .u64 a,b,off;
    \\    .reg .u32 i,j,x,y,swz,v,idx,base;
    \\    .reg .pred p;
    \\    ld.param.u64 a,[src]; ld.param.u64 b,[dst];
    \\    mov.u32 base,tile;
    \\    mov.u32 i,%ctaid.x; mov.u32 j,%tid.x;
    \\    mad.lo.u32 i,i,1024,j;
    \\    mul.wide.u32 off,i,4;
    \\    add.u64 a,a,off; add.u64 b,b,off;
    \\    and.b32 x,j,31;
    \\    shr.u32 y,j,5;
    \\stage:
    \\    ld.global.u32 v,[a];
    \\    xor.b32 swz,x,y;
    \\    mad.lo.u32 idx,y,32,swz;
    \\    mad.lo.u32 idx,idx,4,base;
    \\    st.shared.u32 [idx],v;
    \\    add.u64 a,a,1024;
    \\    add.u32 y,y,8;
    \\    setp.lt.u32 p,y,32;
    \\    @p bra stage;
    \\    bar.sync 0;
    \\    shr.u32 y,j,5;
    \\drain:
    \\    xor.b32 swz,x,y;
    \\    mad.lo.u32 idx,x,32,swz;
    \\    mad.lo.u32 idx,idx,4,base;
    \\    ld.shared.u32 v,[idx];
    \\    st.global.u32 [b],v;
    \\    add.u64 b,b,1024;
    \\    add.u32 y,y,8;
    \\    setp.lt.u32 p,y,32;
    \\    @p bra drain;
    \\    ret;
    \\}
;

// 65536 threads. Each warp computes one 16x8 tile. Lane 4g+t owns
// rows g and g+8 of C and columns 2t,2t+1. Pack B pairs down columns.
const mma =
    \\.visible .entry gemm512(.param .u64 lhs, .param .u64 rhs, .param .u64 outptr) .reqntid 256,1,1 {
    \\    .reg .u64 a,b,c,offset;
    \\    .reg .u32 i,j,g,t,w,row,col,idx,k;
    \\    .reg .b32 ra<4>,rb<2>;
    \\    .reg .b16 h<4>;
    \\    .reg .f32 d<4>;
    \\    .reg .pred p;
    \\    ld.param.u64 a,[lhs]; ld.param.u64 b,[rhs]; ld.param.u64 c,[outptr];
    \\    mov.u32 i,%ctaid.x; mov.u32 j,%tid.x;
    \\    mad.lo.u32 i,i,256,j;
    \\    shr.u32 w,i,5;
    \\    and.b32 g,i,31; shr.u32 g,g,2;
    \\    and.b32 t,i,3; shl.b32 t,t,1;
    \\    shr.u32 row,w,6; mad.lo.u32 row,row,16,g;
    \\    and.b32 col,w,63; shl.b32 col,col,3;
    \\    mad.lo.u32 idx,row,512,t;
    \\    mul.wide.u32 offset,idx,2; add.u64 a,a,offset;
    \\    add.u32 idx,idx,col;
    \\    mul.wide.u32 offset,idx,4; add.u64 c,c,offset;
    \\    mad.lo.u32 idx,t,512,col; add.u32 idx,idx,g;
    \\    mul.wide.u32 offset,idx,2; add.u64 b,b,offset;
    \\    mov.f32 d0,0f00000000; mov.f32 d1,d0; mov.f32 d2,d0; mov.f32 d3,d0;
    \\    mov.u32 k,0;
    \\step:
    \\    ld.global.b32 ra0,[a]; ld.global.b32 ra1,[a+8192];
    \\    ld.global.b32 ra2,[a+16]; ld.global.b32 ra3,[a+8208];
    \\    ld.global.b16 h0,[b]; ld.global.b16 h1,[b+1024];
    \\    ld.global.b16 h2,[b+8192]; ld.global.b16 h3,[b+9216];
    \\    mov.b32 rb0,{h0,h1}; mov.b32 rb1,{h2,h3};
    \\    mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32
    \\        {d0,d1,d2,d3}, {ra0,ra1,ra2,ra3}, {rb0,rb1}, {d0,d1,d2,d3};
    \\    add.u64 a,a,32; add.u64 b,b,16384;
    \\    add.u32 k,k,16; setp.lt.u32 p,k,512;
    \\    @p bra step;
    \\    st.global.v2.f32 [c],{d0,d1};
    \\    st.global.v2.f32 [c+16384],{d2,d3};
    \\    ret;
    \\}
;

pub fn checkTargets() !void {
    inline for (comptime std.meta.tags(Primitive)) |kind| {
        const metal = try emit(kind, .metal_msl);
        const nvidia = try emit(kind, .nvidia_ptx);
        try testing.expect(std.mem.find(u8, metal, "kernel void " ++ @tagName(kind) ++ "(") != null);
        try testing.expect(std.mem.find(u8, nvidia, ".entry " ++ @tagName(kind) ++ "(") != null);
        try testing.expect(std.mem.find(u8, nvidia, switch (kind) {
            .sum32 => "shfl.sync.bfly.b32",
            .transpose32 => "bar.sync 0",
            .gemm512 => "mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32",
        }) != null);
    }
}

pub fn benchmark() !void {
    if (!gpu.msl.supported) return error.SkipZigTest;
    const Pool = @import("ring_pool.zig").Pool;
    const n = 512;
    const bytes = n * n * 4;
    var pool = try Pool.init(testing.allocator, testing.io, &.{ bytes, bytes, bytes });
    defer pool.deinit();
    const a = pool.words(0);
    const b = pool.words(1);
    const c = pool.words(2);
    const reduce = try pool.pipeline(try emit(.sum32, .metal_msl), "sum32");
    const swap = try pool.pipeline(try emit(.transpose32, .metal_msl), "transpose32");
    for (a, 0..) |*v, i| v.* = @intCast(i);
    try pool.begin();
    try pool.dispatch(reduce, &.{ 0, 1 }, a.len, 256);
    try pool.dispatch(swap, &.{ 0, 2 }, a.len / 4, 256);
    _ = try pool.finish();
    for (b, c, 0..) |s, v, i| {
        try testing.expectEqual(@as(u32, @intCast(i / 32 * 1024 + 496)), s);
        try testing.expectEqual(a[i / 1024 * 1024 + i % 32 * 32 + i % 1024 / 32], v);
    }

    // Dense dyadic inputs keep every intermediate sum exact in FP32.
    var random: u32 = 17;
    for (a, b) |*x, *y| {
        x.* = @bitCast(sample(&random));
        y.* = @bitCast(sample(&random));
    }
    const multiply = try pool.pipeline(try emit(.gemm512, .metal_msl), "gemm512");
    const runs = 12;
    try pool.begin();
    for (0..runs) |_| try pool.dispatch(multiply, &.{ 0, 1, 2 }, 32768, 64);
    const us = try pool.finish() / runs;
    const Vec = @Vector(16, f32);
    for (0..n) |row| {
        for (0..n / 16) |block| {
            const col = block * 16;
            var ref: Vec = @splat(0);
            for (0..n) |k| {
                const left: Vec = @splat(@as(f32, @bitCast(a[row * n + k])));
                const right: [16]f32 = @bitCast(b[k * n + col ..][0..16].*);
                ref += left * @as(Vec, right);
            }
            try testing.expectEqual(@as([16]f32, ref), @as([16]f32, @bitCast(c[row * n + col ..][0..16].*)));
        }
    }
    std.debug.print("Metal simd_sum, transpose and FP32 GEMM 512² exact, {d:.4} ms/GEMM, {d:.3} TFLOP/s\n", .{
        us / 1000,
        2 * n * n * n / (us * 1e6),
    });
}

fn sample(state: *u32) f32 {
    state.* = state.* *% 1664525 +% 1013904223;
    return @as(f32, @floatFromInt(state.* >> 27)) / 16 - 1;
}
