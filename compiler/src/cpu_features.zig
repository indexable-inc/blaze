//! Append flags in reserved space without renumbering persisted mask bits.
const std = @import("std");
const builtin = @import("builtin");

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
    reserved: u23 = 0,
    perflevel0_cpus: u8 = 0,
    l1d_bytes: u24 = 0,

    pub fn mask(self: CpuFeatures) u64 {
        // Scheduling facts do not affect code compatibility.
        return @as(u64, @bitCast(self)) & 0xffffffff;
    }
    pub fn native() CpuFeatures {
        if (comptime builtin.cpu.arch != .aarch64) return .{};
        if (state.load(.acquire) != .ready) initialize();
        return snapshot;
    }
};
pub const native = CpuFeatures.native;
pub fn nativeMask() u64 {
    return native().mask();
}
pub fn portableMask() u64 {
    return (CpuFeatures{}).mask();
}

const State = enum(u8) { cold, probing, ready };
var state = std.atomic.Value(State).init(.cold);
var snapshot: CpuFeatures = undefined;

fn initialize() void {
    if (state.cmpxchgStrong(.cold, .probing, .acquire, .acquire) == null) {
        snapshot = switch (builtin.os.tag) {
            .macos => probeDarwin(),
            .linux => probeLinux(),
            else => .{},
        };
        state.store(.ready, .release);
    } else {
        while (state.load(.acquire) != .ready) std.atomic.spinLoopHint();
    }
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

test "main.cpu_features CpuFeatures mask excludes scheduling facts" {
    const topology: CpuFeatures = .{ .perflevel0_cpus = 6, .l1d_bytes = 65536 };
    try std.testing.expectEqual(portableMask(), topology.mask());
    try std.testing.expectEqual(native().mask(), nativeMask());
    if (builtin.cpu.arch != .aarch64 or builtin.os.tag == .windows) try std.testing.expectEqual(portableMask(), nativeMask());
}
test "main.cpu_features CpuFeatures Linux high bits and MTE generations" {
    const cpu = decodeLinux(1 << 7, (1 << 18) | (1 << 22) | (1 << 34) | (1 << 38) | (1 << 44));
    try std.testing.expect(cpu.crc32 and cpu.cssc and cpu.hbc and cpu.sme2p1);
    try std.testing.expect(cpu.mte and !cpu.mte4 and !cpu.sha3 and !cpu.sme2);
}
