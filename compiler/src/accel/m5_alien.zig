//! Optional kernels. Never persist PAC values or use them for replay.
const std = @import("std");
const builtin = @import("builtin");
const cpu_features = @import("../cpu_features.zig");
const Io = std.Io;
const Random = std.Random;
const debug = std.debug;
const mem = std.mem;
const arm = builtin.cpu.arch == .aarch64;
const apple = arm and builtin.os.tag == .macos;
const V = @Vector(16, u8);
const Sip = std.crypto.auth.siphash.SipHash64(2, 4);
const t = std.testing;

// Extend the native probe without changing persisted CpuFeatures bits.
// Publish the entire immutable extension atomically on first use.
const Features = packed struct(u8) {
    pmull: bool = false,
    aes: bool = false,
    generic: bool = false,
    address: bool = false,
    reserved: u3 = 0,
    ready: bool = true,
};
var cached = std.atomic.Value(u8).init(0);

fn darwin(comptime name: []const u8) bool {
    var value: u32 = 0;
    var len: usize = 4;
    return std.c.sysctlbyname("hw.optional.arm.FEAT_" ++ name, &value, &len, null, 0) == 0 and value == 1;
}

fn features() Features {
    if (!arm) return .{};
    const bits = cached.load(.monotonic);
    if (bits != 0) return @bitCast(bits);
    _ = cpu_features.native();
    const result: Features = switch (builtin.os.tag) {
        .macos => .{
            .pmull = darwin("PMULL"),
            .aes = darwin("AES"),
            .generic = darwin("PACIMP"),
            .address = darwin("PAuth"),
        },
        .linux => blk: {
            const aux = if (builtin.link_libc) std.c.getauxval else std.os.linux.getauxval;
            const hw = aux(std.elf.AT.HWCAP);
            break :blk .{ .aes = hw & 8 != 0, .pmull = hw & 16 != 0 };
        },
        else => .{},
    };
    cached.store(@bitCast(result), .monotonic);
    return result;
}

fn scalarPrefix(mask: u64) u64 {
    var p = mask;
    inline for (.{ 1, 2, 4, 8, 16, 32 }) |shift| p ^= p << shift;
    return p;
}

/// Coefficient i of mask * (1 + x + ... + x^63) over GF(2)
/// is the XOR of input bits 0 through i in the low half.
pub fn pmullPrefixXor64(mask: u64) u64 {
    if (arm and features().pmull) return @import("pmull_lexer.zig").prefixXor(mask);
    return scalarPrefix(mask);
}

inline fn round(state: V, key: V, hardware: bool) V {
    if ((comptime builtin.cpu.has(.aarch64, .aes)) and hardware) return asm (
        \\ aese %[out].16b, %[key].16b
        \\ aesmc %[out].16b, %[out].16b
        : [out] "=x" (-> V),
        : [state] "0" (state),
          [key] "x" (key),
    );
    // Zig's AES round adds the key last. AESE adds it first.
    const Block = std.crypto.core.aes.Block;
    const input: [16]u8 = state ^ key;
    const zero: [16]u8 = @splat(0);
    return Block.fromBytes(&input).encrypt(Block.fromBytes(&zero)).toBytes();
}

/// One round diffuses a byte into one column. This is not a MAC.
pub fn aeseMix128(value: u128, key: u128) u128 {
    return @bitCast(round(@bitCast(value), @bitCast(key), features().aes));
}

/// Four independent simulation lanes. No cryptographic security guarantee.
pub const AesPrng = struct {
    lanes: [4]V,
    key: V,
    hardware: bool,

    pub fn init(seed: u64) AesPrng {
        var sm = Random.SplitMix64.init(seed);
        var self: AesPrng = .{
            .lanes = undefined,
            .key = @bitCast([2]u64{ sm.next(), sm.next() }),
            .hardware = features().aes,
        };
        for (&self.lanes) |*lane| lane.* = @bitCast([2]u64{ sm.next(), sm.next() });
        return self;
    }

    pub inline fn next(self: *AesPrng) [4]V {
        inline for (&self.lanes) |*lane| lane.* = round(lane.*, self.key, self.hardware);
        return self.lanes;
    }
};

inline fn pacga(value: u64, modifier: u64) u64 {
    return asm ("pacga %[out], %[value], %[modifier]"
        : [out] "=r" (-> u64),
        : [value] "r" (value),
          [modifier] "r" (modifier),
    );
}

fn sip(value: u64, seed: u64) u64 {
    const key: [16]u8 = @bitCast([2]u64{ seed, ~seed });
    return Sip.toInt(mem.asBytes(&value), &key);
}

/// PACGA uses the OS generic key and a caller-supplied modifier.
/// Concatenate two 32-bit tags. Use SipHash directly where a specified
/// keyed hash security contract is required.
pub fn pacgaHash64(value: u64, seed: u64) u64 {
    if (apple and features().generic) return pacga(value, seed) | (pacga(value, ~seed) >> 32);
    return sip(value, seed);
}

pub const SignedCodePtr = enum(usize) { _ };

/// General-register IA zero-modifier forms. PACIAZ/AUTIAZ target LR.
pub fn signCodePtr(address: usize) error{Unsupported}!SignedCodePtr {
    if (apple and features().address) return @fromBackingInt(@intCast(asm ("paciza %[out]"
        : [out] "=r" (-> usize),
        : [in] "0" (address),
    )));
    return error.Unsupported;
}

/// On FPAC hardware authentication failure can fault synchronously.
pub fn authCodePtr(signed: SignedCodePtr) error{Unsupported}!usize {
    if (apple and features().address) return asm ("autiza %[out]"
        : [out] "=r" (-> usize),
        : [in] "0" (@backingInt(signed)),
    );
    return error.Unsupported;
}

test "fast.m5_alien prefix parity" {
    var rng = Random.SplitMix64.init(42);
    for (0..10000) |_| {
        const mask = rng.next();
        try t.expectEqual(scalarPrefix(mask), pmullPrefixXor64(mask));
    }
}

test "fast.m5_alien pointer authentication and hash distribution" {
    const ptr = @intFromPtr(&scalarPrefix);
    if (features().address) {
        try t.expectEqual(ptr, try authCodePtr(try signCodePtr(ptr)));
    } else try t.expectError(error.Unsupported, signCodePtr(ptr));
    var seen = std.AutoHashMapUnmanaged(u64, void).empty;
    defer seen.deinit(t.allocator);
    try seen.ensureTotalCapacity(t.allocator, 100000);
    for (0..100000) |i| try t.expect(!seen.getOrPutAssumeCapacity(pacgaHash64(i, 123)).found_existing);
}

test "fast.m5_alien AES parity" {
    // FIPS 197 AES-128, first MixColumns output (bytes in memory order).
    const input = [_]u8{
        0x00,
        0x11,
        0x22,
        0x33,
        0x44,
        0x55,
        0x66,
        0x77,
        0x88,
        0x99,
        0xaa,
        0xbb,
        0xcc,
        0xdd,
        0xee,
        0xff,
    };
    const key = [_]u8{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
    const expected = [_]u8{
        0x5f,
        0x72,
        0x64,
        0x15,
        0x57,
        0xf5,
        0xbc,
        0x92,
        0xf7,
        0xbe,
        0x3b,
        0x29,
        0x1d,
        0xb9,
        0xf9,
        0x1a,
    };
    try t.expectEqual(expected, @as([16]u8, @bitCast(aeseMix128(@bitCast(input), @bitCast(key)))));
    var rng = AesPrng.init(87);
    var reference = rng;
    reference.hardware = false;
    for (0..100) |_| try t.expectEqualDeep(reference.next(), rng.next());
}

test "fast.m5_alien avalanche by round" {
    var rng = Random.SplitMix64.init(1);
    var flips: [3]usize = @splat(0);
    var counts: [128]usize = @splat(0);
    const samples = 4096;
    for (0..samples) |i| {
        var a: u128 = @bitCast([2]u64{ rng.next(), rng.next() });
        var b = a ^ (@as(u128, 1) << @as(u7, @truncate(i)));
        for (&flips) |*total| {
            const key: u128 = @bitCast([2]u64{ rng.next(), rng.next() });
            a = aeseMix128(a, key);
            b = aeseMix128(b, key);
            total.* += @popCount(a ^ b);
        }
        for (&counts, 0..) |*count, bit| count.* += @as(u1, @truncate((a ^ b) >> @intCast(bit)));
    }
    for (counts) |count| try t.expect(count > samples * 45 / 100 and count < samples * 55 / 100);
    debug.print("[M5] mean changed bits after 1/2/3 rounds = {d:.2}/{d:.2}/{d:.2} of 128\n", .{
        @as(f64, @floatFromInt(flips[0])) / samples,
        @as(f64, @floatFromInt(flips[1])) / samples,
        @as(f64, @floatFromInt(flips[2])) / samples,
    });
}

fn elapsed(start: Io.Timestamp) f64 {
    return @floatFromInt(start.durationTo(Io.Clock.awake.now(t.io)).nanoseconds);
}

test "fast.m5_alien single-thread throughput" {
    const f = features();
    debug.print("[M5 {s}] PMULL={} AES={} PACGA={} IA={}\n", .{
        @tagName(builtin.mode), f.pmull, f.aes, f.generic,
        f.address,
    });
    const n = if (builtin.mode == .debug) 8192 else 262144;
    inline for (.{ true, false }) |consume| {
        var rng = AesPrng.init(42);
        var sum: V = @splat(0);
        const begin = Io.Clock.awake.now(t.io);
        for (0..n) |_| {
            const batch = rng.next();
            if (consume) {
                inline for (batch) |v| sum ^= v;
            }
        }
        if (!consume) {
            inline for (rng.lanes) |v| sum ^= v;
        }
        mem.doNotOptimizeAway(sum);
        debug.print("[M5] AES {s} {d:.2} GB/s/core\n", .{
            if (consume) "checksum" else "rounds only",
            n * 64 / elapsed(begin),
        });
    }
    const Method = enum { SplitMix64, Wyhash, SipHash24, PACGA32, pacgaHash64 };
    inline for (std.meta.tags(Method)) |method| {
        if (method != .PACGA32 or (apple and f.generic)) {
            var sm = Random.SplitMix64.init(42);
            var checksum: u64 = 0;
            const start = Io.Clock.awake.now(t.io);
            for (0..n * 8) |i| {
                const value: u64 = i;
                checksum ^= switch (method) {
                    .SplitMix64 => sm.next(),
                    .Wyhash => std.hash.Wyhash.hash(42, mem.asBytes(&value)),
                    .SipHash24 => sip(value, 42),
                    .PACGA32 => if (apple) pacga(value, 42) else unreachable,
                    .pacgaHash64 => pacgaHash64(value, 42),
                };
            }
            mem.doNotOptimizeAway(checksum);
            const ns = elapsed(start) / (n * 8);
            debug.print("[M5] {s} {d:.3} ns/value {d:.2} GB/s/core\n", .{ @tagName(method), ns, 8 / ns });
        }
    }
}
