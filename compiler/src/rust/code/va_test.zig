const std = @import("std");
const host = @import("builtin");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const native = @import("native_test.zig");
const lower = @import("lower.zig");
const x86 = @import("../../codegen/x86_64.zig");

// Exhaust GP registers while XMM registers still have room. The shared
// overflow area must then advance through i32, f64, i32 and f64 in order.
const kinds = "ididididididdddid";

test "rust.code SysV variadic definition crosses both register limits" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var intrinsics: @import("intrinsics.zig").Table = .{};
    const int_item = try ts.make(.{ .fn_def = .{ .def = .fromRaw(1), .args = .no_args } });
    const fp_item = try ts.make(.{ .fn_def = .{ .def = .fromRaw(2), .args = .no_args } });
    try intrinsics.put(a, int_item, .va_arg);
    try intrinsics.put(a, fp_item, .va_arg);

    const mix = "; 4 cast 2; 0 mul 0 1; 0 add 0 4";
    const graph = comptime blk: {
        var src: []const u8 = "1 u64 u64 i32 f64 u64; 0 copy 1; goto 1";
        for (1..kinds.len) |_| src = src ++ mix ++ "; goto 0";
        break :blk src ++ mix ++ "; ret";
    };
    var body = try native.parse(a, graph);
    const blocks = try a.dupe(g.BlockInfo, body.blocks);
    const stmts = try a.dupe(g.Statement, body.statements);
    body.blocks = blocks;
    body.statements = stmts;
    for (kinds, 0..) |kind, index| {
        const fp = kind == 'd';
        const dest = g.Place.of(@fromBackingInt(@as(u32, if (fp) 3 else 2)));
        blocks[index].terminator = .{ .call = .{
            .callee = .{ .constant = .{ .ty = if (fp) fp_item else int_item, .value = .zero_sized } },
            .args = .{},
            .dest = dest,
            .target = @fromBackingInt(@as(u32, @intCast(index + 1))),
            .unwind = .unreachable_,
        } };
        const cast = &stmts[blocks[index + 1].statements.start].assign.value.cast;
        cast.kind = if (fp) .transmute else .int_to_int;
        cast.value = .{ .copy = dest };
    }

    var module: ssa.Module = .{};
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{
        .target = .sysv,
        .export_c = true,
        .variadic_definition = true,
        .intrinsics = &intrinsics,
    }));
    var image = try x86.compileModule(a, &module, .native);
    defer image.deinit(a);
    const native_sysv = host.cpu.arch == .x86_64 and host.os.tag != .windows;
    var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer scratch.deinit();
    var code: @import("../../codegen/jit.zig").JitArena = if (native_sysv) try @import("../../codegen/jit.zig").JitArena.load(a, &image) else undefined;
    defer if (native_sysv) code.deinit();
    const run = if (native_sysv) try code.getFn(*const fn (u64, ...) callconv(.c) u64, id) else undefined;
    var prng = std.Random.DefaultPrng.init(927);
    const rng = prng.random();
    for (0..2048) |_| {
        const seed = rng.int(u64) | 1;
        var i: [7]i32 = undefined;
        var d: [10]f64 = undefined;
        for (&i) |*v| v.* = rng.int(i32);
        for (&d) |*v| v.* = rng.float(f64);
        var expected = seed;
        var gp: usize = 0;
        var fp: usize = 0;
        defer _ = scratch.reset(.retain_capacity);
        var values: [kinds.len]lower.evaluator.Value = undefined;
        for (kinds, &values) |kind, *v| {
            const word: u64 = if (kind == 'd') blk: {
                defer fp += 1;
                break :blk @bitCast(d[fp]);
            } else blk: {
                defer gp += 1;
                break :blk @bitCast(@as(i64, i[gp]));
            };
            v.* = .{ .t = if (kind == 'd') .prim(.f64) else .prim(.i32), .bits = if (kind == 'd') word else @as(u32, @truncate(word)) };
            expected = expected *% seed +% word;
        }
        const result = try lower.evaluator.program(scratch.allocator(), ts, &body, &.{seed}, &.{}, 512, .{ .intrinsics = &intrinsics, .varargs = &values });
        try std.testing.expectEqual(@as(u128, expected), result);
        if (native_sysv) try std.testing.expectEqual(expected, run(seed, i[0], d[0], i[1], d[1], i[2], d[2], i[3], d[3], i[4], d[4], i[5], d[5], d[6], d[7], d[8], i[6], d[9]));
    }
}
