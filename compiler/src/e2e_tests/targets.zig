const std = @import("std");
const testing = std.testing;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const opt = @import("../ir/opt.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const verify_packet = @import("../ir/verify_packet.zig");
const compileRunAndVerifyMachO = @import("../e2e_tests.zig").compileRunAndVerifyMachO;

test "e2e 23: IXTV1 emission from compiled Rust SSA passes strict verifyPacket" {
    const gpa = testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "sum",
        \\#![no_core]
        \\pub fn sum_to(n: u64) -> u64 {
        \\    let mut i: u64 = 0;
        \\    let mut sum: u64 = 0;
        \\    while i != n { i += 1; sum += i; }
        \\    sum
        \\}
    );
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi });
    defer lowered.deinit(gpa);
    try opt.validateModule(gpa, &lowered.module);
    const module = &lowered.module;
    try testing.expectEqual(1, module.functions.items.len);
    var pre_fn = try verify_packet.cloneFunction(gpa, &module.functions.items[0]);
    defer pre_fn.deinit(gpa);
    _ = try opt.optimizeModule(gpa, module);
    try opt.validateModule(gpa, module);
    var compiled = try aarch64.compileModule(gpa, module, .sc_sfi_guard4g);
    defer compiled.deinit(gpa);
    const fn_words = compiled.words.items[compiled.fn_byte_offsets.items[0] / 4 .. compiled.code_words];
    const verified = try @import("sandbox.zig").verifyScSfiGuard4gWords(fn_words);
    try testing.expect(verified.backedges >= 1);
    const packet = try verify_packet.emitFromSsa(gpa, &pre_fn, &module.functions.items[0], fn_words, 16);
    defer gpa.free(packet);
    const summary = try verify_packet.verifyPacket(packet);
    try testing.expect(std.mem.eql(u8, packet[0..5], "IXTV1"));
    try testing.expectEqual(1, summary.version);
    try testing.expectEqual(1, summary.isa);
    try testing.expectEqual(1, summary.flags);
    try testing.expect(summary.pre_blocks >= 1);
    try testing.expect(summary.post_blocks >= 1);
    try testing.expectEqual(fn_words.len * 4, summary.code_len);
}

const x86_64 = @import("../codegen/x86_64.zig");
const elf64 = @import("../codegen/elf64.zig");

test "e2e 30: --target x86_64-sfi compiles real Rust to SfiX86_64_v1_Strict and IXTV1 isa=2" {
    const gpa = testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "sum",
        \\#![no_core]
        \\pub fn sum_to(n: u64) -> u64 {
        \\    let mut i: u64 = 0; let mut sum: u64 = 0;
        \\    while i != n { i += 1; sum += i; }
        \\    sum + 7
        \\}
    );
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try testing.expectEqual(0, res.error_count);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    try testing.expectEqual(0, tctx.error_count);
    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi, .emit_macho_entry = false });
    defer lowered.deinit(gpa);
    const module = &lowered.module;
    try testing.expectEqual(1, module.functions.items.len);
    var pre = try verify_packet.cloneFunction(gpa, &module.functions.items[0]);
    defer pre.deinit(gpa);
    _ = try opt.optimizeModule(gpa, module);
    try opt.validateModule(gpa, module);
    var compiled = try x86_64.compileModule(gpa, module, .sfi_x86_64_v1_strict);
    defer compiled.deinit(gpa);
    const code = compiled.functionBytes(0);
    try testing.expectEqualSlices(u8, code, compiled.asBytes());
    const packet = try x86_64.emitIxtv1Packet(gpa, &pre, &module.functions.items[0], code, compiled.fn_frame_sizes.items[0]);
    defer gpa.free(packet);
    const summary = try x86_64.verifyIxtv1Packet(packet);
    try testing.expectEqual(2, summary.isa);
    try testing.expectEqual(1, summary.flags);
    try testing.expect(summary.code_len > 0);
    try testing.expectEqual(code.len, summary.code_len);
    try testing.expect(std.mem.endsWith(u8, packet, code));
}

fn buildLinuxMain(gpa: std.mem.Allocator) ![]u8 {
    var ws = try workspace.Workspace.loadFromSource(gpa, "linux_main",
        \\#![no_core]
        \\fn main() -> i32 { 6 * 7 }
    );
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try testing.expectEqual(0, res.error_count);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    try testing.expectEqual(0, tctx.error_count);
    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = false });
    defer lowered.deinit(gpa);
    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);
    var compiled = try x86_64.compileModule(gpa, &lowered.module, .native);
    defer compiled.deinit(gpa);
    return elf64.emitExecutable(gpa, &compiled, lowered.main_fn orelse return error.MissingMain);
}

test "e2e 31: --target x86_64-linux compiles real Rust fn main to deterministic W^X ELF64" {
    const gpa = testing.allocator;
    const first = try buildLinuxMain(gpa);
    defer gpa.free(first);
    const info = try elf64.validateElf64(first);
    try testing.expect(info.wx_clean);
    try testing.expectEqual(1, info.phnum);
    try testing.expectEqual(elf64.ENTRY_VADDR, info.entry);
    const second = try buildLinuxMain(gpa);
    defer gpa.free(second);
    try testing.expectEqualSlices(u8, first, second);
}

test "e2e: NEON Vector trait packs comparisons into a nibble movemask" {
    const src =
        \\use core::arch::aarch64::*;
        \\trait Vector: Sized {
        \\    const BYTES: usize;
        \\    type Mask;
        \\    unsafe fn load_unaligned(p: *const u8) -> Self;
        \\    unsafe fn splat(b: u8) -> Self;
        \\    unsafe fn cmpeq(self, rhs: Self) -> Self;
        \\    unsafe fn movemask(self) -> Self::Mask;
        \\}
        \\impl Vector for uint8x16_t {
        \\    const BYTES: usize = 16;
        \\    type Mask = u64;
        \\    unsafe fn load_unaligned(p: *const u8) -> Self { vld1q_u8(p) }
        \\    unsafe fn splat(b: u8) -> Self { vdupq_n_u8(b) }
        \\    unsafe fn cmpeq(self, rhs: Self) -> Self { vceqq_u8(self, rhs) }
        \\    unsafe fn movemask(self) -> Self::Mask {
        \\        let bytes = vshrn_n_u16(vreinterpretq_u16_u8(self), 4);
        \\        let packed = vreinterpret_u64_u8(bytes);
        \\        vget_lane_u64(vreinterpret_u64_u8(vreinterpret_u8_u64(packed)), 0)
        \\    }
        \\}
        \\pub fn main() -> u64 {
        \\    let hay = [7u8, 1, 7, 3, 4, 5, 6, 0, 7, 9, 10, 11, 12, 13, 14, 7];
        \\    if uint8x16_t::BYTES != hay.len() { return 1; }
        \\    unsafe {
        \\        let v = uint8x16_t::load_unaligned(hay.as_ptr());
        \\        let mask = v.cmpeq(uint8x16_t::splat(7)).movemask();
        \\        if mask != 0xf000000f00000f0fu64 { return 2; }
        \\    }
        \\    42
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "neon_mask", src, "/tmp/blaze_e2e_neon_mask", 42);
}

test "e2e: NEON unsigned maxima, shifts, bitwise operations and table bounds" {
    const src =
        \\use core::arch::aarch64::*;
        \\use core::arch::aarch64::uint8x16_t;
        \\unsafe fn shift<const BITS: i32>(v: uint8x16_t) -> uint8x16_t {
        \\    vshrq_n_u8(v, BITS)
        \\}
        \\unsafe fn lane(v: uint64x2_t, i: i32) -> u64 { vgetq_lane_u64(v, i) }
        \\pub fn main() -> u64 {
        \\    let data = [0u8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 255];
        \\    let idx = [15u8, 16, 255, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0];
        \\    let mut dst = [0u8; 16];
        \\    unsafe {
        \\        let v = vld1q_u8(data.as_ptr());
        \\        let table = vqtbl1q_u8(v, vld1q_u8(idx.as_ptr()));
        \\        if lane(vreinterpretq_u64_u8(table), 0) != 0x07060504030000ffu64 { return 1; }
        \\        let pairs = vreinterpretq_u64_u8(vpmaxq_u8(v, table));
        \\        if lane(pairs, 0) != 0xff0d0b0907050301u64 { return 2; }
        \\        if lane(pairs, 1) != 0x0e0d0b09070503ffu64 { return 3; }
        \\        if vmaxvq_u8(v) != 255 { return 4; }
        \\        let a = vandq_u8(v, vdupq_n_u8(15));
        \\        let b = veorq_u8(vorrq_u8(a, vdupq_n_u8(128)), vdupq_n_u8(2));
        \\        let shifted = shift::<2>(b);
        \\        let ext = vextq_u8(vreinterpretq_u8_u64(pairs), shifted, 15);
        \\        vst1q_u8(dst.as_mut_ptr(), ext);
        \\        if dst[0] != 14 || dst[1] != 32 || dst[15] != 35 { return 5; }
        \\        if lane(vreinterpretq_u64_u8(b), 1) != 0x8d8c8f8e89888b8au64 { return 6; }
        \\    }
        \\    42
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "neon_shuffle", src, "/tmp/blaze_e2e_neon_shuffle", 42);
}

test "e2e: transmute preserves static and runtime NEON lanes" {
    const src =
        \\use core::arch::aarch64::*;
        \\use core::mem;
        \\struct Data { multipliers: int32x4_t }
        \\static DATA: Data = Data {
        \\    multipliers: unsafe { mem::transmute::<[i32; 4], int32x4_t>([i32::MIN, -3, 5, 1]) },
        \\};
        \\pub fn main() -> u64 {
        \\    unsafe {
        \\        let bytes: [u8; 4] = mem::transmute(0x12345678u32);
        \\        if bytes[0] != 120 || bytes[3] != 18 { return 1; }
        \\        if core::mem::transmute::<[u8; 4], u32>(bytes) != 0x12345678u32 { return 2; }
        \\        let hi = vqdmulhq_n_s32(DATA.multipliers, i32::MIN);
        \\        let sum = vmlaq_n_s32(hi, vdupq_n_s32(1), 2);
        \\        let lanes: [i32; 4] = mem::transmute(sum);
        \\        if lanes[0] != -2147483647 || lanes[1] != 5 || lanes[2] != -3 || lanes[3] != 1 { return 3; }
        \\        let raw = [0u8, 128, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 255];
        \\        let v = mem::transmute::<[u8; 16], uint8x16_t>(raw);
        \\        let rev: [u8; 16] = mem::transmute(vrev64q_u8(v));
        \\        if rev[0] != 7 || rev[7] != 0 || rev[8] != 255 || rev[15] != 8 { return 4; }
        \\        let mask: [u8; 16] = mem::transmute(vcgtzq_s8(vreinterpretq_s8_u8(v)));
        \\        if mask[0] != 0 || mask[1] != 0 || mask[2] != 255 || mask[15] != 0 { return 5; }
        \\        let words = vreinterpret_u16_u8(vget_low_u8(v));
        \\        let wide: [u32; 4] = mem::transmute(vshll_n_u16(words, 4));
        \\        if wide[0] != 0x80000 || wide[3] != 0x7060 { return 6; }
        \\    }
        \\    42
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "neon_transmute", src, "/tmp/blaze_e2e_neon_transmute", 42);
}
