//! Append flags in reserved space without renumbering persisted mask bits.
const std = @import("std");
const builtin = @import("builtin");
const testing = std.testing;

pub const CpuFeatures = packed struct(u64) {
    crc32: bool = false,
    cssc: bool = false,
    hbc: bool = false,
    sha3: bool = false,
    sme2: bool = false,
    sme2p1: bool = false,
    mte4: bool = false,
    mte: bool = false,
    mte_canonical_tags: bool = false,
    ssse3: bool = false,
    sse4_1: bool = false,
    popcnt: bool = false,
    bmi1: bool = false,
    lzcnt: bool = false,
    avx: bool = false,
    avx2: bool = false,
    fma: bool = false,
    bmi2: bool = false,
    avx512f: bool = false,
    avx512bw: bool = false,
    avx512dq: bool = false,
    avx512vl: bool = false,
    avx512vpopcntdq: bool = false,
    avx512bitalg: bool = false,
    adx: bool = false,
    reserved: u7 = 0,
    perflevel0_cpus: u8 = 0,
    l1d_bytes: u24 = 0,

    pub fn mask(self: CpuFeatures) u64 {
        // Scheduling facts do not affect code compatibility.
        return @as(u64, @bitCast(self)) & 0xffffffff;
    }

    pub fn native() CpuFeatures {
        if (comptime builtin.cpu.arch != .aarch64 and builtin.cpu.arch != .x86_64) return .{};
        return (snapshot.get(probe) catch unreachable).*;
    }
};
pub const native = CpuFeatures.native;

var snapshot: @import("fast/sync.zig").Once(CpuFeatures) = .{};

fn probe() error{}!CpuFeatures {
    if (comptime builtin.cpu.arch == .x86_64) return probeX86();
    return switch (builtin.os.tag) {
        .macos => probeDarwin(),
        .linux => probeLinux(),
        else => .{},
    };
}

// Also permit first-use initialization in embedders without constructors.
fn startup() callconv(.c) void {
    _ = native();
}

const constructor: *const fn () callconv(.c) void = &startup;
comptime {
    if (builtin.cpu.arch == .aarch64) switch (builtin.os.tag) {
        .macos => @export(&constructor, .{ .name = "blaze_cpu_init", .section = "__DATA,__mod_init_func" }),
        .linux => @export(&constructor, .{ .name = "blaze_cpu_init", .section = ".init_array" }),
        else => {},
    };
}

// Apple Silicon is little endian. Zero-extend 32-bit counts and flags.
fn sysctl(name: [:0]const u8) u64 {
    var value: u64 = 0;
    var len: usize = 8;
    if (std.c.sysctlbyname(name, &value, &len, null, 0) != 0) return 0;
    return if (len == 4 or len == 8) value else 0;
}

fn feature(comptime name: []const u8) bool {
    return sysctl("hw.optional.arm.FEAT_" ++ name) == 1;
}

fn probeDarwin() CpuFeatures {
    return .{
        .crc32 = feature("CRC32"),
        .cssc = feature("CSSC"),
        .hbc = feature("HBC"),
        .sha3 = feature("SHA3"),
        .sme2 = feature("SME2"),
        .sme2p1 = feature("SME2p1"),
        .mte4 = feature("MTE4"),
        .mte = feature("MTE"),
        .mte_canonical_tags = feature("MTE_CANONICAL_TAGS"),
        .perflevel0_cpus = std.math.cast(u8, sysctl("hw.perflevel0.physicalcpu")) orelse 0,
        .l1d_bytes = std.math.cast(u24, sysctl("hw.l1dcachesize")) orelse 0,
    };
}

fn probeLinux() CpuFeatures {
    const aux = if (builtin.link_libc) std.c.getauxval else std.os.linux.getauxval;
    return decodeLinux(aux(std.elf.AT.HWCAP), aux(std.elf.AT.HWCAP2));
}

// Linux arm64 asm/hwcap.h. MTE3 does not establish MTE4.
fn decodeLinux(hw: u64, hw2: u64) CpuFeatures {
    return .{
        .crc32 = hw & (1 << 7) != 0,
        .sha3 = hw & (1 << 17) != 0,
        .mte = hw2 & (1 << 18) != 0,
        .cssc = hw2 & (1 << 34) != 0,
        .sme2 = hw2 & (1 << 37) != 0,
        .sme2p1 = hw2 & (1 << 38) != 0,
        .hbc = hw2 & (1 << 44) != 0,
    };
}

const CpuidRegs = struct { eax: u32, ebx: u32, ecx: u32, edx: u32 };

fn cpuid(leaf: u32, subleaf: u32) CpuidRegs {
    var eax: u32 = undefined;
    var ebx: u32 = undefined;
    var ecx: u32 = undefined;
    var edx: u32 = undefined;
    asm volatile ("cpuid"
        : [eax] "={eax}" (eax),
          [ebx] "={ebx}" (ebx),
          [ecx] "={ecx}" (ecx),
          [edx] "={edx}" (edx),
        : [leaf] "{eax}" (leaf),
          [subleaf] "{ecx}" (subleaf),
    );
    return .{ .eax = eax, .ebx = ebx, .ecx = ecx, .edx = edx };
}

fn xgetbv0() u64 {
    var lo: u32 = undefined;
    var hi: u32 = undefined;
    asm volatile ("xgetbv"
        : [lo] "={eax}" (lo),
          [hi] "={edx}" (hi),
        : [idx] "{ecx}" (@as(u32, 0)),
    );
    return (@as(u64, hi) << 32) | lo;
}

fn probeX86() CpuFeatures {
    if (comptime builtin.cpu.arch != .x86_64) return .{};
    const max_leaf = cpuid(0, 0).eax;
    const leaf1_ecx = if (max_leaf >= 1) cpuid(1, 0).ecx else 0;
    const xcr0: u64 = if (leaf1_ecx & (1 << 27) != 0) xgetbv0() else 0;
    const leaf7: CpuidRegs = if (max_leaf >= 7) cpuid(7, 0) else .{ .eax = 0, .ebx = 0, .ecx = 0, .edx = 0 };
    const max_ext = cpuid(0x8000_0000, 0).eax;
    const ext1_ecx = if (max_ext >= 0x8000_0001) cpuid(0x8000_0001, 0).ecx else 0;
    return decodeX86(leaf1_ecx, leaf7.ebx, leaf7.ecx, ext1_ecx, xcr0);
}

fn decodeX86(leaf1_ecx: u32, leaf7_ebx: u32, leaf7_ecx: u32, ext1_ecx: u32, xcr0: u64) CpuFeatures {
    const has_osxsave = leaf1_ecx & (1 << 27) != 0;
    const os_avx = has_osxsave and (xcr0 & 0x6 == 0x6);
    const os_avx512 = has_osxsave and (xcr0 & 0xe6 == 0xe6);
    const avx = os_avx and (leaf1_ecx & (1 << 28) != 0);
    const avx512f = avx and os_avx512 and (leaf7_ebx & (1 << 16) != 0);
    return .{
        .ssse3 = leaf1_ecx & (1 << 9) != 0,
        .sse4_1 = leaf1_ecx & (1 << 19) != 0,
        .popcnt = leaf1_ecx & (1 << 23) != 0,
        .bmi1 = leaf7_ebx & (1 << 3) != 0,
        .lzcnt = ext1_ecx & (1 << 5) != 0,
        .avx = avx,
        .avx2 = avx and (leaf7_ebx & (1 << 5) != 0),
        .fma = avx and (leaf1_ecx & (1 << 12) != 0),
        .bmi2 = leaf7_ebx & (1 << 8) != 0,
        .avx512f = avx512f,
        .avx512bw = avx512f and (leaf7_ebx & (1 << 30) != 0),
        .avx512dq = avx512f and (leaf7_ebx & (1 << 17) != 0),
        .avx512vl = avx512f and (leaf7_ebx & (1 << 31) != 0),
        .avx512vpopcntdq = avx512f and (leaf7_ecx & (1 << 14) != 0),
        .avx512bitalg = avx512f and (leaf7_ecx & (1 << 12) != 0),
        .adx = leaf7_ebx & (1 << 19) != 0,
    };
}

test "main.cpu_features CpuFeatures mask excludes scheduling facts" {
    const topology: CpuFeatures = .{ .perflevel0_cpus = 6, .l1d_bytes = 65536 };
    try testing.expectEqual((CpuFeatures{}).mask(), topology.mask());
    if (builtin.cpu.arch != .aarch64 and builtin.cpu.arch != .x86_64) {
        try testing.expectEqual((CpuFeatures{}).mask(), native().mask());
    }
}

test "main.cpu_features CpuFeatures x86 decode gates AVX, AVX2 and FMA on OSXSAVE and XCR0" {
    const all_ecx: u32 = (1 << 9) | (1 << 12) | (1 << 19) | (1 << 23) | (1 << 27) | (1 << 28);
    const all_ebx: u32 = (1 << 3) | (1 << 5) | (1 << 8);
    const all_ext: u32 = 1 << 5;
    const enabled = decodeX86(all_ecx, all_ebx, 0, all_ext, 0x6);
    try testing.expect(enabled.ssse3 and enabled.sse4_1 and enabled.popcnt and enabled.bmi1 and enabled.lzcnt);
    try testing.expect(enabled.bmi2);
    try testing.expect(enabled.avx and enabled.avx2 and enabled.fma);
    try testing.expect(enabled.mask() != 0);
    // Without OS YMM state (XCR0 bit 2), AVX/AVX2/FMA must stay off while GPR/SSE flags stay on.
    const no_os_avx = decodeX86(all_ecx, all_ebx, 0, all_ext, 0x2);
    try testing.expect(no_os_avx.ssse3 and
        no_os_avx.sse4_1 and
        no_os_avx.popcnt and
        no_os_avx.bmi1 and
        no_os_avx.bmi2 and
        no_os_avx.lzcnt);
    try testing.expect(!no_os_avx.avx and !no_os_avx.avx2 and !no_os_avx.fma);
    // Without OSXSAVE (leaf1 ECX bit 27), XCR0 is ignored while BMI2 remains enabled.
    const no_osxsave = decodeX86(all_ecx & ~@as(u32, 1 << 27), all_ebx, 0, all_ext, 0x6);
    try testing.expect(no_osxsave.bmi2);
    try testing.expect(!no_osxsave.avx and !no_osxsave.avx2 and !no_osxsave.fma);
    // Missing XMM OS state (XCR0 bit 1) or missing CPUID AVX bit also disables AVX/AVX2/FMA.
    const no_xmm_os = decodeX86(all_ecx, all_ebx, 0, all_ext, 0x4);
    try testing.expect(!no_xmm_os.avx and !no_xmm_os.avx2 and !no_xmm_os.fma);
    const no_avx_cpuid = decodeX86(all_ecx & ~@as(u32, 1 << 28), all_ebx, 0, all_ext, 0x6);
    try testing.expect(!no_avx_cpuid.avx and !no_avx_cpuid.avx2 and !no_avx_cpuid.fma);
    // Persisted mask bit positions for x86 flags start at bit 9 (after the 9 ARM64 flags).
    try testing.expectEqual(@as(u64, 1 << 9), (CpuFeatures{ .ssse3 = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 10), (CpuFeatures{ .sse4_1 = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 11), (CpuFeatures{ .popcnt = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 12), (CpuFeatures{ .bmi1 = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 13), (CpuFeatures{ .lzcnt = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 14), (CpuFeatures{ .avx = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 15), (CpuFeatures{ .avx2 = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 16), (CpuFeatures{ .fma = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 17), (CpuFeatures{ .bmi2 = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 18), (CpuFeatures{ .avx512f = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 19), (CpuFeatures{ .avx512bw = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 20), (CpuFeatures{ .avx512dq = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 21), (CpuFeatures{ .avx512vl = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 22), (CpuFeatures{ .avx512vpopcntdq = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 23), (CpuFeatures{ .avx512bitalg = true }).mask());
    try testing.expectEqual(@as(u64, 1 << 24), (CpuFeatures{ .adx = true }).mask());
    // Isolated CPUID leaf 7 subleaf 0 EBX bit 8 enables BMI2 alone.
    const bmi2_only = decodeX86(0, 1 << 8, 0, 0, 0);
    try testing.expect(bmi2_only.bmi2);
    try testing.expectEqual((CpuFeatures{ .bmi2 = true }).mask(), bmi2_only.mask());
}

test "main.cpu_features CpuFeatures x86 decode gates AVX-512 on OSXSAVE, XCR0 0xe6, and AVX512F" {
    const osxsave_avx: u32 = (1 << 27) | (1 << 28);
    const leaf7_ebx: u32 = (1 << 16) | (1 << 17) | (1 << 19) | (1 << 30) | (1 << 31);
    const leaf7_ecx: u32 = (1 << 12) | (1 << 14);
    // Full XCR0 (0xe6: XMM + YMM + opmask + ZMM_Hi256 + Hi16_ZMM) enables all AVX-512 flags and ADX.
    const full = decodeX86(osxsave_avx, leaf7_ebx, leaf7_ecx, 0, 0xe6);
    try testing.expect(full.avx and full.avx512f and full.avx512bw and full.avx512dq and full.avx512vl);
    try testing.expect(full.avx512vpopcntdq and full.avx512bitalg and full.adx);
    // XCR0 0x06 enables AVX only; all AVX-512 flags stay off while ADX stays on.
    const avx_only = decodeX86(osxsave_avx, leaf7_ebx, leaf7_ecx, 0, 0x06);
    try testing.expect(avx_only.avx and avx_only.adx);
    try testing.expect(!avx_only.avx512f and !avx_only.avx512bw and !avx_only.avx512dq);
    try testing.expect(!avx_only.avx512vl and !avx_only.avx512vpopcntdq and !avx_only.avx512bitalg);
    // Missing any single XCR0 AVX-512 state bit (opmask 0x20, ZMM_Hi256 0x40, Hi16_ZMM 0x80) disables AVX-512.
    for ([_]u64{ 0xc6, 0xa6, 0x66, 0xe4, 0xe2 }) |partial_xcr0| {
        const partial = decodeX86(osxsave_avx, leaf7_ebx, leaf7_ecx, 0, partial_xcr0);
        try testing.expect(!partial.avx512f and !partial.avx512bw and !partial.avx512dq);
        try testing.expect(!partial.avx512vl and !partial.avx512vpopcntdq and !partial.avx512bitalg);
        try testing.expect(partial.adx);
    }
    // Missing OSXSAVE disables AVX and AVX-512 even when XCR0 is 0xe6; ADX remains enabled.
    const no_osx = decodeX86(1 << 28, leaf7_ebx, leaf7_ecx, 0, 0xe6);
    try testing.expect(!no_osx.avx and !no_osx.avx512f and !no_osx.avx512vl and no_osx.adx);
    // Missing CPUID AVX (leaf1 ECX bit 28) disables AVX and AVX-512 even when OSXSAVE and XCR0 0xe6 are set.
    const no_avx = decodeX86(1 << 27, leaf7_ebx, leaf7_ecx, 0, 0xe6);
    try testing.expect(!no_avx.avx and !no_avx.avx512f and !no_avx.avx512bw and !no_avx.avx512dq);
    try testing.expect(!no_avx.avx512vl and !no_avx.avx512vpopcntdq and !no_avx.avx512bitalg and no_avx.adx);
    // Sub-features (BW/DQ/VL/VPOPCNTDQ/BITALG) stay off without AVX512F.
    const no_f = decodeX86(osxsave_avx, leaf7_ebx & ~@as(u32, 1 << 16), leaf7_ecx, 0, 0xe6);
    try testing.expect(!no_f.avx512f and !no_f.avx512bw and !no_f.avx512dq);
    try testing.expect(!no_f.avx512vl and !no_f.avx512vpopcntdq and !no_f.avx512bitalg);
    try testing.expect(no_f.adx);
    // Isolated ADX works with zero OSXSAVE/XCR0.
    const adx_only = decodeX86(0, 1 << 19, 0, 0, 0);
    try testing.expect(adx_only.adx);
    try testing.expectEqual((CpuFeatures{ .adx = true }).mask(), adx_only.mask());
    // Isolated AVX512F alone without sub-features.
    const f_only = decodeX86(osxsave_avx, 1 << 16, 0, 0, 0xe6);
    try testing.expect(f_only.avx512f and !f_only.avx512bw and !f_only.avx512dq and !f_only.avx512vl);
    try testing.expect(!f_only.avx512vpopcntdq and !f_only.avx512bitalg and !f_only.adx);
}

test "main.cpu_features CpuFeatures Linux high bits and MTE generations" {
    const cpu = decodeLinux(1 << 7, (1 << 18) | (1 << 22) | (1 << 34) | (1 << 38) | (1 << 44));
    try testing.expect(cpu.crc32 and cpu.cssc and cpu.hbc and cpu.sme2p1);
    try testing.expect(cpu.mte and !cpu.mte4 and !cpu.sha3 and !cpu.sme2);
}
