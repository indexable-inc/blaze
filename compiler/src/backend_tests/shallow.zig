const fixture = @import("fixture.zig");
const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const jit = @import("../codegen/jit.zig");

const bridge = @import("../ir/shallow_bridge.zig");
const clampSource = "fn clamp_in_place(x: &mut i64, lo: i64, hi: i64) { *x = if *x < lo { lo } else if *x > hi { hi } else { *x }; }";
const swapSource = "fn swap_pair(a: &mut i64, b: &mut i64) { let t = *a; *a = *b; *b = t; }";
const incSource = "fn inc_all(v: &mut [u32]) { for x in v { *x = *x + 1; } }";

const ShallowNative = struct {
    arena: jit.JitArena,
    entry: ssa.FnId,

    fn compile(kind: enum { clamp, swap, inc }) !ShallowNative {
        const params: []const ssa.IrType = switch (kind) {
            .clamp => &.{ .ptr, .u64, .u64 },
            .swap => &.{ .ptr, .ptr },
            .inc => &.{ .ptr, .u64 },
        };
        var b = try fixture.builder(@tagName(kind), params);
        defer b.deinit();
        const p = try b.param(0);
        const q = try b.param(1);
        switch (kind) {
            .clamp => {
                const hi = try b.param(2);
                const x = try b.load64(p, 0);
                const upper = try b.select(.u64, try b.cmp(.cmp_lt, hi, x), hi, x);
                try b.store64(p, try b.select(.u64, try b.cmp(.cmp_lt, x, q), q, upper), 0);
            },
            .swap => {
                const x = try b.load64(p, 0);
                try b.store64(p, try b.load64(q, 0), 0);
                try b.store64(q, x, 0);
            },
            .inc => {
                const header = try b.createBlock();
                const body = try b.createBlock();
                const done = try b.createBlock();
                try b.writeVar(0, 0, try b.constU64(0));
                try b.jump(header);
                b.switchToBlock(header);
                const i = try b.readVar(0, header);
                try b.branch(try b.cmp(.cmp_ult, i, q), body, done);
                b.switchToBlock(body);
                try b.sealBlock(body);
                const ptr = try b.gep(p, i, 4);
                const one = try b.constU64(1);
                try b.store32(ptr, try b.add(try b.load32(ptr, 0), one), 0);
                try b.writeVar(0, body, try b.add(i, one));
                try b.jump(header);
                try b.sealBlock(header);
                b.switchToBlock(done);
                try b.sealBlock(done);
            },
        }
        try b.ret(try b.constU64(0));
        var mod: ssa.Module = .{};
        defer mod.deinit(testing.allocator);
        const id = try mod.addFunction(testing.allocator, try b.finish());
        return .{ .arena = try fixture.load(&mod), .entry = id };
    }
};

test "shallow bridge erases unique borrows and matches in-place MAP_JIT" {
    var pool = std.heap.ArenaAllocator.init(testing.allocator);
    defer pool.deinit();
    const a = pool.allocator();
    const clamp = try bridge.translate(a, clampSource);
    const swap = try bridge.translate(a, swapSource);
    const inc = try bridge.translate(a, incSource);
    for ([_][]const u8{ clamp.text, swap.text, inc.text }) |text| {
        for ([_][]const u8{ "(def", "(sig", "(body" }) |term|
            try testing.expect(std.mem.find(u8, text, term) != null);
        for ([_][]const u8{ "&mut", "ptr", "heap", "load", "store", "MIR", "Vec" }) |term|
            try testing.expect(std.mem.find(u8, text, term) == null);
    }
    var c = try ShallowNative.compile(.clamp);
    defer c.arena.deinit();
    var s = try ShallowNative.compile(.swap);
    defer s.arena.deinit();
    var v = try ShallowNative.compile(.inc);
    defer v.arena.deinit();

    var prng = std.Random.DefaultPrng.init(8473);
    const rng = prng.random();
    const edges = [_]i64{ std.math.minInt(i64), -1, 0, 1, std.math.maxInt(i64) };
    for (0..160) |n| {
        const x = if (n < edges.len) edges[n] else rng.int(i64);
        const y = if (n < edges.len) edges[edges.len - 1 - n] else rng.int(i64);
        const z = rng.int(i64);
        const lo = @min(y, z);
        const hi = @max(y, z);
        var left = x;
        var right = y;
        const result = try clamp.eval(a, &.{ .{ .int = x }, .{ .int = lo }, .{ .int = hi } });
        _ = try c.arena.call3(c.entry, @intFromPtr(&left), @bitCast(lo), @bitCast(hi));
        try testing.expectEqual(result[0].int, left);
        left = x;
        const swapped = try swap.eval(a, &.{ .{ .int = x }, .{ .int = y } });
        _ = try s.arena.call2(s.entry, @intFromPtr(&left), @intFromPtr(&right));
        try testing.expectEqual(swapped[0].int, left);
        try testing.expectEqual(swapped[1].int, right);

        var input: [33]u32 = undefined;
        for (&input) |*item| item.* = rng.int(u32) % std.math.maxInt(u32);
        input[0] = std.math.maxInt(u32) - 1;
        var data = input;
        const len = n % (data.len + 1);
        const incremented = try inc.eval(a, &.{.{ .list = input[0..len] }});
        _ = try v.arena.call2(v.entry, @intFromPtr(&data), len);
        try testing.expectEqualSlices(u32, incremented[0].list, data[0..len]);
        try testing.expectEqualSlices(u32, input[len..], data[len..]);
    }
}

test "shallow bridge refuses deep operations and duplicate mutable places" {
    var pool = std.heap.ArenaAllocator.init(testing.allocator);
    defer pool.deinit();
    const a = pool.allocator();
    try testing.expectError(error.RawPointerRequiresDeepModel, bridge.translate(a, "fn bad(x: *mut i64) { *x = 1; }"));
    try testing.expectError(error.RawPointerRequiresDeepModel, bridge.translate(a, "fn bad(x: *const i64) -> i64 { *x }"));
    try testing.expectError(error.UnsafeRequiresDeepModel, bridge.translate(a, "fn bad(x: &mut i64) { unsafe { *x = 1; } }"));
    const swap = try bridge.translate(a, swapSource);
    try testing.expectError(error.AliasedMutBorrow, swap.checkUnique(&.{ 1, 1 }));
    try swap.checkUnique(&.{ 1, 2 });
}

test "shallow bridge binds pre and post values in one namespace" {
    var pool = std.heap.ArenaAllocator.init(testing.allocator);
    defer pool.deinit();
    const a = pool.allocator();
    const f = try bridge.translate(a, "fn encode(x: &mut i64) -> (r: i64) requires(*x >= 0) ensures(r == *x) { *x = *x + 1; *x }");
    for ([_][]const u8{ "(requires (ge x 0))", "(ensures (equal r x'))", "(thm encode.correct", "(tuple $1 $1)" }) |fragment|
        try testing.expect(std.mem.find(u8, f.text, fragment) != null);
    const out = try f.eval(a, &.{.{ .int = 41 }});
    try testing.expectEqual(42, out[0].int);
    try testing.expectEqual(42, out[1].int);
    try testing.expectError(error.Overflow, f.eval(a, &.{.{ .int = std.math.maxInt(i64) }}));
    for ([_][]const u8{ "fn bad() { syscall(); }", "fn bad() { foreign(); }", "extern fn bad() {}" }) |src|
        try testing.expectError(error.UnsafeRequiresDeepModel, bridge.translate(a, src));
}

test "shallow bridge shares records and variants across pure definitions" {
    var pool = std.heap.ArenaAllocator.init(testing.allocator);
    defer pool.deinit();
    const a = pool.allocator();
    const encode = try bridge.translate(a, "fn encode(x: i64) -> Packet { Packet { code: x, kind: Kind::Data } }");
    const decode = try bridge.translate(a, "fn decode(p: Packet) -> i64 { p.code }");
    const packet = try encode.eval(a, &.{.{ .int = -7 }});
    try testing.expectEqualStrings("Data", packet[0].nominal.fields[1].value.nominal.variant.?);
    const result = try decode.eval(a, packet);
    try testing.expectEqual(-7, result[0].int);
}
