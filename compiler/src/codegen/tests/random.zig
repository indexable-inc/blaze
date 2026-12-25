//! Random programs do as machine code what the interpreter says they do.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const random = ssa.testing.random;
const aarch64 = @import("../aarch64.zig");
const jit = @import("../jit.zig");
const x86_64 = @import("../x86_64.zig");
const regalloc = @import("../regalloc.zig");
const splits = @import("../splits.zig");
const fixture = @import("fixture.zig");
const testing = std.testing;

/// Runs what `m` is compiled to on each input that ends with a result. A trap would end the test.
fn compare(a: Allocator, m: *const ssa.Module, run: *const random.Run) !usize {
    var code = try aarch64.compileModule(a, m, .native, .native());
    defer code.deinit(a);
    // It cannot run here. The checks of the allocation and of its splits still look at it.
    var other = try x86_64.compileModule(a, m, .native);
    defer other.deinit(a);
    var compared: usize = 0;
    for (run.input, run.outcome) |input, o| {
        const want = o orelse continue;
        // It counts: that the interpreter came to an end is what the generator is asked for.
        compared += 1;
        if (want.end != .returned) continue;
        errdefer std.debug.print("with {any}, without registers {x}\n", .{ input, regalloc.withheld });
        // Globals are new for each run.
        var image = try jit.JitArena.load(a, &code);
        defer image.deinit();
        var array: [random.array_bytes]u8 align(16) = undefined;
        var object: [random.array_bytes]u8 align(16) = undefined;
        for (&array, 0..) |*byte, k| byte.* = @truncate(k *% 37 +% input[0]);
        for (&object, 0..) |*byte, k| byte.* = @truncate(k *% 53 +% input[1]);
        const entry = try image.getFn(
            *const fn (*anyopaque, u64, u64, u64, *anyopaque, *anyopaque) callconv(.c) u64,
            random.main,
        );
        try testing.expectEqual(
            want.end.returned,
            entry(&array, input[0], input[1], input[2], &object, &object[random.borrowed_bytes]),
        );
        try testing.expectEqualSlices(u8, &want.array, &array);
        try testing.expectEqualSlices(u8, &want.object, &object);
    }
    return compared;
}

fn asWritten(a: Allocator, m: *ssa.Module, run: *const random.Run) !usize {
    var r = std.Random.DefaultPrng.init(run.seed *% 0x9e37_79b9_7f4a_7c15);
    // From all registers to very few, and at times a callee that counts as rare, around whose calls values are saved.
    regalloc.withheld = switch (run.seed % 4) {
        0 => 0,
        1 => @as(u32, @truncate(r.next())),
        else => @as(u32, @truncate(r.next())) | @as(u32, @truncate(r.next())),
    };
    defer regalloc.withheld = 0;
    // Half of them keep each split that was tried.
    splits.always_in_test = run.seed & 4 != 0;
    defer splits.always_in_test = false;
    for (m.functions.items) |*f| f.attrs.cold = r.random().boolean();
    return compare(a, m, run);
}

test "machine code does what random programs do" {
    try fixture.requireArmJit();
    try random.each(testing.allocator, 400, asWritten);
}

fn optimized(a: Allocator, m: *ssa.Module, run: *const random.Run) !usize {
    _ = try @import("../../ir/opt.zig").optimizeModule(a, m);
    return asWritten(a, m, run);
}

test "a signed overflow result can reuse an eliminated temporary's register" {
    try fixture.requireArmJit();
    try random.replay(testing.allocator, 241220269500010, asWritten);
    try random.replay(testing.allocator, 241220269500341, optimized);
}

test "a signed overflow result can reuse the arithmetic result's register" {
    try fixture.requireArmJit();
    try random.replay(testing.allocator, 241220269500413, asWritten);
    try random.replay(testing.allocator, 241220269500398, optimized);
}

test "a spilled signed overflow result reaches its later reader" {
    try fixture.requireArmJit();
    try random.replay(testing.allocator, 241220269508854, asWritten);
}

test "machine code of an optimized module does what random programs do" {
    try fixture.requireArmJit();
    try random.each(testing.allocator, 400, optimized);
}
