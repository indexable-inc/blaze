const fixture = @import("fixture.zig");
const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const jit = @import("../codegen/jit.zig");

const bridge = @import("../ir/shallow_bridge.zig");
const clampSource = "fn clamp_in_place(x: &mut i64, lo: i64, hi: i64) { *x = if *x < lo { lo } else if *x > hi { hi } else { *x }; }";
const swapSource = "fn swap_pair(a: &mut i64, b: &mut i64) { let t = *a; *a = *b; *b = t; }";
const incSource = "fn inc_all(v: &mut Vec<u32>) { for x in v.iter_mut() { *x = *x + 1; } }";

const ShallowNative = struct {
    arena: jit.JitArena,
    entry: ssa.FnId,

    // Give the source definition a reachable entry without duplicating its body in SSA.
    fn compile(src: []const u8) !ShallowNative {
        const a = testing.allocator;
        var ws = try @import("../sema/workspace/mod.zig").Workspace.loadFromSource(a, "shallow", src);
        defer ws.deinit(a);
        try testing.expectEqual(0, ws.totalParseErrors());
        try testing.expectEqual(0, ws.totalInvalidTokens());
        var res = try @import("../sema/resolve/mod.zig").resolveWorkspace(a, &ws);
        defer res.deinit(a);
        try testing.expectEqual(0, res.error_count);
        var ctx = try @import("../sema/typeck.zig").checkWorkspace(a, &ws, &res);
        defer ctx.deinit(a);
        var lowered = try @import("../sema/lower.zig").lowerWorkspace(a, &ws, &res, &ctx, .{ .print_error = true });
        defer lowered.deinit(a);
        const entry = lowered.main_fn orelse return error.MissingEntry;
        return .{ .arena = try fixture.load(&lowered.module), .entry = entry };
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
    var c = try ShallowNative.compile(clampSource ++ "\nfn main(x: &mut i64, lo: i64, hi: i64) -> u64 { clamp_in_place(x, lo, hi); 0 }");
    defer c.arena.deinit();
    var s = try ShallowNative.compile(swapSource ++ "\nfn main(a: &mut i64, b: &mut i64) -> u64 { swap_pair(a, b); 0 }");
    defer s.arena.deinit();
    var v = try ShallowNative.compile(incSource ++ "\nfn main(v: &mut Vec<u32>) -> u64 { inc_all(v); 0 }");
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
        // Blaze Vec ABI stores the data address, element count and capacity.
        var header = [_]usize{ @intFromPtr(&data), len, data.len };
        _ = try v.arena.call1(v.entry, @intFromPtr(&header));
        try testing.expectEqualSlices(usize, &.{ @intFromPtr(&data), len, data.len }, &header);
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
