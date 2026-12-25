//! Puts the code of a module into this process and calls it as C does, so that a test can compare answers.
const std = @import("std");
const host = @import("builtin");
const ssa = @import("../../ir/ssa/mod.zig");
const jit = @import("../jit.zig");
const Target = ssa.convention.Target;
const A = std.mem.Allocator;

pub const host_abi: Target = ssa.convention.host orelse .sysv;

/// As the code generator that `publish` asks can take it.
pub fn optimize(a: A, module: *ssa.Module) !void {
    _ = try @import("../../ir/opt.zig").optimizeModuleWithOptions(a, module, .{
        .vectors = @import("../executable.zig").host_vectors,
    });
}

pub fn publish(a: A, module: *const ssa.Module) !jit.JitArena {
    return publishAbi(a, module, host_abi);
}

/// The targets whose code a test on this host can run and call. Zig has Apple's convention only on Apple systems.
pub const callable: []const Target = switch (host.cpu.arch) {
    .aarch64 => if (host.os.tag.isDarwin()) &.{ .apple_arm64, .aapcs64 } else &.{.aapcs64},
    .x86_64 => &.{ .sysv, .win64 },
    else => &.{},
};

/// Zig on ARM Darwin passes an f128 as two integers. LLVM, and so rustc, uses a vector register there too. Zig's own
/// x86-64 generator does not pass an f16 as C does. An f32 takes the same register, and its low bits are the f16.
pub fn Passed(comptime T: type) type {
    if (T == f16 and host.zig_backend == .stage2_x86_64) return f32;
    return if (T == f128 and jit.arm_host and host.os.tag.isDarwin()) @Vector(2, u64) else T;
}

/// Zig returns an f128 in xmm0 on Win64. LLVM, and so rustc, writes it where a hidden first argument points,
/// as both do for a record of its size.
pub fn Returned(comptime T: type, comptime target: Target) type {
    return if (T == f128 and target == .win64) extern struct { value: f128 } else Passed(T);
}

pub fn pass(x: anytype) Passed(@TypeOf(x)) {
    return as(Passed(@TypeOf(x)), x);
}

pub fn as(comptime T: type, x: anytype) T {
    const X = @TypeOf(x);
    comptime std.debug.assert(@sizeOf(T) == @sizeOf(X) or T == Passed(X) or X == Passed(T));
    var bytes: [@max(@sizeOf(T), @sizeOf(X))]u8 = @splat(0);
    bytes[0..@sizeOf(X)].* = std.mem.toBytes(x);
    return std.mem.bytesToValue(T, bytes[0..@sizeOf(T)]);
}

// `.c` is the host's convention, so it calls code built for any other target wrongly.
pub fn callerConvention(comptime target: Target) std.lang.CallingConvention {
    return switch (target) {
        .sysv => .{ .x86_64_sysv = .{} },
        .win64 => .{ .x86_64_win = .{} },
        .apple_arm64 => .{ .aarch64_aapcs_darwin = .{} },
        // Zig has no AAPCS call on Darwin. The two agree while every stack argument is 8 bytes wide.
        .wasm32 => @compileError("no machine calls WebAssembly"),
        .aapcs64 => if (host.os.tag.isDarwin()) .c else .{ .aarch64_aapcs = .{} },
    };
}

pub fn publishAbi(a: A, module: *const ssa.Module, comptime abi: Target) !jit.JitArena {
    if (comptime jit.arm_host) {
        var image = try @import("../aarch64.zig").compileForTest(a, module);
        defer image.deinit(a);
        return jit.JitArena.load(a, &image);
    }
    if (comptime host.cpu.arch == .x86_64) {
        var image = try @import("../x86_64.zig").compileModule(
            a,
            module,
            if (abi == .win64) .native_windows else .native,
        );
        defer image.deinit(a);
        return jit.JitArena.load(a, &image);
    }
    return error.SkipZigTest;
}
