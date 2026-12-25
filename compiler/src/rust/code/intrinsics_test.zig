const std = @import("std");
const host = @import("builtin");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const native = @import("native_test.zig");
const calling = @import("../../codegen/tests/calling.zig");
const lower = @import("lower.zig");
const intrin = @import("intrinsics.zig");
const Target = @import("abi.zig").Target;
const heap = std.heap;
const testing = std.testing;

// Exhaust GP registers while XMM registers still have room. The shared
// overflow area must then advance through i32, f64, i32 and f64 in order.
const gp_first = "ididididididdddid";
// The ninth double spills with all five unnamed GP slots still available.
// The overflow order is now f64, i32, f64, i32.
const fp_first = "dddddddddiiiiiidi";

test "rust.code C variadic definitions cross both register limits" {
    switch (host.cpu.arch) {
        .x86_64 => {
            // The Linux test binary links variadic_caller.c.
            const linux = host.os.tag == .linux;
            try check(.sysv, if (linux) @extern(CCaller, .{ .name = "variadic_gp_first" }) else null);
            try checkOrder(.sysv, fp_first, if (linux) @extern(CCaller, .{ .name = "variadic_fp_first" }) else null);
            try check(.win64, null);
        },
        .aarch64 => {
            if (host.os.tag.isDarwin()) try check(.apple_arm64, null);
            try check(.aapcs64, null);
        },
        else => return error.SkipZigTest,
    }
}

const CCaller = *const fn (usize, u64, [*]const i32, [*]const f64) callconv(.c) u64;

pub fn check(comptime target: Target, oracle: ?CCaller) !void {
    try checkOrder(target, gp_first, oracle);
}

fn checkOrder(comptime target: Target, comptime kinds: []const u8, oracle: ?CCaller) !void {
    const floats_first = comptime std.mem.eql(u8, kinds, fp_first);
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var intrinsics: intrin.Table = .{};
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
        .target = target,
        .export_c = target,
        .variadic_definition = .frame,
        .intrinsics = &intrinsics,
    }));
    const item = try ts.make(.{ .fn_def = .{ .def = .fromRaw(3), .args = .no_args } });
    var caller = try native.parse(a, "3 u64 u64 i32 f64; goto 1; ret");
    const args = try a.alloc(g.Operand, kinds.len + 1);
    args[0] = .{ .copy = .of(@fromBackingInt(1)) };
    for (kinds, args[1..]) |kind, *arg| arg.* = .{ .copy = .of(@fromBackingInt(@as(u32, if (kind == 'i') 2 else 3))) };
    caller.operands = args;
    const wrapper = try a.dupe(g.BlockInfo, caller.blocks);
    caller.blocks = wrapper;
    wrapper[0].terminator = .{ .call = .{
        .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } },
        .args = .{ .len = kinds.len + 1 },
        .dest = .of(.ret),
        .target = @fromBackingInt(1),
        .unwind = .unreachable_,
    } };
    const abi: @import("../ids.zig").Symbol = @fromBackingInt(1);
    const sig = try ts.make(.{ .sig = .{
        .tys = try ts.list(&.{ .of(.ty, .prim(.u64)), .of(.ty, .prim(.u64)) }),
        .flags = .{ .variadic = true },
        .abi = abi,
    } });
    var instances: @import("abi.zig").Instances = .{};
    try instances.put(a, item, .{ .id = id, .signature = try .ofSig(ts, sig) });
    var bodies: lower.evaluator.Bodies = .{};
    try bodies.put(a, item, &body);
    const wrap = try module.addFunction(
        a,
        try lower.lowerWith(a, ts, &caller, .{ .instances = &instances, .target = target, .c_abi = .only(abi, "C") }),
    );
    var scratch = heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    var code = try calling.publishAbi(a, &module, target);
    defer code.deinit();
    const convention = comptime calling.callerConvention(target);
    // On Darwin Zig cannot issue an AAPCS variadic call. For this row all
    // integers fit in x0..7 and the only stack arguments are two doubles,
    // so a fixed prototype gives exactly the AAPCS argument locations.
    const Caller = if (target == .aapcs64 and host.os.tag.isDarwin())
        *const fn (
            u64,
            i32,
            f64,
            i32,
            f64,
            i32,
            f64,
            i32,
            f64,
            i32,
            f64,
            i32,
            f64,
            f64,
            f64,
            f64,
            i32,
            f64,
        ) callconv(.c) u64
    else
        *const fn (u64, ...) callconv(convention) u64;
    const run = try code.getFn(Caller, id);
    const nested = try code.getFn(*const fn (u64, u64, u64) callconv(convention) u64, wrap);
    var prng = std.Random.DefaultPrng.init(927);
    const rng = prng.random();
    for (0..2048) |_| {
        const seed = rng.int(u64) | 1;
        var i: [7]i32 = undefined;
        var d: [10]f64 = undefined;
        for (&i) |*v| v.* = rng.int(i32);
        for (&d) |*v| v.* = rng.float(f64);
        // The FP-first C caller passes these as short and float. Exercise default
        // promotions both in registers and in the shared overflow area.
        if (floats_first) {
            for ([_]usize{ 0, 5 }) |index| i[index] = rng.int(i16);
            for ([_]usize{ 0, 8 }) |index| d[index] = rng.float(f32);
        }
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
            v.* = .{
                .t = if (kind == 'd') .prim(.f64) else .prim(.i32),
                .bits = if (kind == 'd') word else @as(u32, @truncate(word)),
            };
            expected = expected *% seed +% word;
        }
        const result = try lower.evaluator.program(scratch.allocator(), ts, &body, &.{seed}, &.{}, 512, .{
            .intrinsics = &intrinsics,
            .varargs = &values,
        });
        try testing.expectEqual(@as(u128, expected), result);
        const int: u32 = @bitCast(i[0]);
        const double_bits: u64 = @bitCast(d[0]);
        const through = try lower.evaluator.program(
            scratch.allocator(),
            ts,
            &caller,
            &.{ seed, int, double_bits },
            &bodies,
            512,
            .{ .intrinsics = &intrinsics, .instances = &instances },
        );
        try testing.expectEqual(through, @as(u128, nested(seed, int, double_bits)));
        if (oracle) |invoke| try testing.expectEqual(expected, invoke(@intFromPtr(run), seed, &i, &d));
        const direct = if (floats_first)
            run(
                seed,
                d[0],
                d[1],
                d[2],
                d[3],
                d[4],
                d[5],
                d[6],
                d[7],
                d[8],
                i[0],
                i[1],
                i[2],
                i[3],
                i[4],
                i[5],
                d[9],
                i[6],
            )
        else
            run(
                seed,
                i[0],
                d[0],
                i[1],
                d[1],
                i[2],
                d[2],
                i[3],
                d[3],
                i[4],
                d[4],
                i[5],
                d[5],
                d[6],
                d[7],
                d[8],
                i[6],
                d[9],
            );
        try testing.expectEqual(expected, direct);
    }
}

fn rotateGraph(a: std.mem.Allocator, ts: ty.Types, item: ty.Ty, high: bool) !g.Body {
    var body = try native.parse(a, if (high)
        "2 u64 u128 u32 u128; goto 1; 3 shr 3 2; 0 cast 3; ret"
    else
        "2 u64 u128 u32 u128; goto 1; 0 cast 3; ret");
    body.operands = try a.dupe(
        g.Operand,
        &.{ .{ .copy = .of(@fromBackingInt(1)) }, .{ .copy = .of(@fromBackingInt(2)) } },
    );
    const blocks = try a.dupe(g.BlockInfo, body.blocks);
    blocks[0].terminator = .{ .call = .{
        .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } },
        .args = .{ .len = 2 },
        .dest = .of(@fromBackingInt(3)),
        .target = @fromBackingInt(1),
        .unwind = .unreachable_,
    } };
    body.blocks = blocks;
    if (high) {
        const statements = try a.dupe(g.Statement, body.statements);
        const shift = try ts.make(.{ .ct_int = .{ .ty = .prim(.u32), .w0 = 64, .w1 = 0, .w2 = 0, .w3 = 0 } });
        statements[0].assign.value.binary.rhs = .{ .constant = .{ .ty = .prim(.u32), .value = .{ .term = shift } } };
        body.statements = statements;
    }
    return body;
}

test "rust.code u128 rotate intrinsics preserve both limbs across the word boundary" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const item = try ts.make(.{ .fn_def = .{ .def = .fromRaw(1), .args = .no_args } });
    var scratch = heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    for ([_]intrin.Op{ .rotate_left, .rotate_right }) |op| {
        var table: intrin.Table = .{};
        try table.put(a, item, op);
        for ([_]bool{ false, true }) |high| {
            const body = try rotateGraph(a, ts, item, high);
            var module: ssa.Module = .{};
            const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .intrinsics = &table }));
            try ssa.validateFunc(a, &module.functions.items[id], &module);
            var code = try calling.publish(a, &module);
            defer code.deinit();
            const run = try code.getFn(*const fn (u64, u64, u32) callconv(.c) u64, id);
            var random = std.Random.DefaultPrng.init(3757);
            const rng = random.random();
            for (0..2304) |i| {
                defer _ = scratch.reset(.retain_capacity);
                const x = rng.int(u128);
                const count: u32 = if (i < 256) @intCast(i) else rng.int(u32);
                const doubled = (@as(u256, x) << 128) | x;
                const start: u8 = @truncate((if (op == .rotate_left) 0 -% count else count) & 127);
                const expected: u64 = @truncate(doubled >> (start + @as(u8, if (high) 64 else 0)));
                const result = try lower.evaluator.program(scratch.allocator(), ts, &body, &.{ x, count }, &.{}, 32, .{
                    .intrinsics = &table,
                });
                try testing.expectEqual(@as(u128, expected), result);
                try testing.expectEqual(expected, run(@truncate(x), @truncate(x >> 64), count));
            }
        }
    }
}

const Row = struct {
    op: intrin.Op,
    lanes: []const u2,
};

fn array(ts: ty.Types, elem: ty.Ty, n: u32) !ty.Ty {
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = n, .w1 = 0, .w2 = 0, .w3 = 0 } });
    return ts.make(.{ .array = .{ .elem = elem, .len = len } });
}

fn laneGraph(a: std.mem.Allocator, ts: ty.Types, item: ty.Ty, row: Row) !g.Body {
    const n: u32 = @intCast(row.lanes.len);
    var body = try native.parse(a, "5 u32 u8 u8 u8 u8 usize u8 u32; 6 copy 1; goto 1; 0 copy 7; ret");
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    locals[6].ty = try array(ts, .prim(.u8), n);
    const operands = try a.alloc(g.Operand, n + 1);
    body.operands = operands;
    for (row.lanes, operands[0..n]) |source, *operand|
        operand.* = .{ .copy = .of(@fromBackingInt(1 + @as(u32, source))) };
    operands[n] = .{ .copy = .of(@fromBackingInt(6)) };
    const statements = try a.dupe(g.Statement, body.statements);
    body.statements = statements;
    statements[0].assign.value = .{ .aggregate = .{ .kind = .{ .array = .prim(.u8) }, .fields = .{ .len = n } } };
    if (row.op == .widen_add_pairs) {
        locals[7].ty = try array(ts, .prim(.u16), 8);
        locals[0].ty = .prim(.u16);
        body.projections = try a.dupe(g.Projection, &.{.{ .index = @fromBackingInt(5) }});
        statements[1].assign.value.use.copy.path.len = 1;
    }
    const blocks = try a.dupe(g.BlockInfo, body.blocks);
    body.blocks = blocks;
    blocks[0].terminator = .{ .call = .{
        .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } },
        .args = .{ .start = n, .len = 1 },
        .dest = .of(@fromBackingInt(7)),
        .target = @fromBackingInt(1),
        .unwind = .unreachable_,
    } };
    return body;
}

fn reference(row: Row, bytes: [4]u8, index: usize) u32 {
    if (row.op == .widen_add_pairs) {
        const pair = row.lanes[2 * index ..][0..2];
        return @as(u32, bytes[pair[0]]) + bytes[pair[1]];
    }
    var mask: u32 = 0;
    for (row.lanes, 0..) |lane, bit| {
        if (bytes[lane] >= 128) mask |= @as(u32, 1) << @intCast(bit);
    }
    return mask;
}

fn digits(comptime shift: u5) [32]u2 {
    var lanes: [32]u2 = undefined;
    for (&lanes, 0..) |*lane, i| lane.* = @truncate(i >> shift);
    return lanes;
}

test "rust.code byte lane widening pair sums and 32 byte sign masks" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const item = try ts.make(.{ .fn_def = .{ .def = .fromRaw(1), .args = .no_args } });
    var scratch = heap.ArenaAllocator.init(testing.allocator);
    defer scratch.deinit();
    const rows = comptime [_]Row{
        .{ .op = .widen_add_pairs, .lanes = &.{ 0, 1, 2, 3, 0, 2, 1, 3, 0, 3, 2, 1, 0, 0, 3, 3 } },
        // Distinct base-four digits across the three rows distinguish all 32 bit positions.
        .{ .op = .byte_sign_mask, .lanes = &digits(0) },
        .{ .op = .byte_sign_mask, .lanes = &digits(2) },
        .{ .op = .byte_sign_mask, .lanes = &digits(4) },
    };
    for (rows) |row| {
        var table: intrin.Table = .{};
        try table.put(a, item, row.op);
        const body = try laneGraph(a, ts, item, row);
        var module: ssa.Module = .{};
        const id = try module.addFunction(a, try lower.lowerWith(a, ts, &body, .{ .intrinsics = &table }));
        try ssa.validateFunc(a, &module.functions.items[id], &module);
        var code = try calling.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64, u64, u64, u64, usize) callconv(.c) u64, id);
        var random = std.Random.DefaultPrng.init(4499);
        const rng = random.random();
        for (0..2064) |i| {
            defer _ = scratch.reset(.retain_capacity);
            var bytes: [4]u8 = undefined;
            rng.bytes(&bytes);
            if (i < 16) @memset(&bytes, if (i < 8) 255 else 0);
            const index = i % 8;
            const expected = reference(row, bytes, index);
            const result = try lower.evaluator.program(
                scratch.allocator(),
                ts,
                &body,
                &.{ bytes[0], bytes[1], bytes[2], bytes[3], index },
                &.{},
                512,
                .{ .intrinsics = &table },
            );
            try testing.expectEqual(@as(u128, expected), result);
            try testing.expectEqual(@as(u64, expected), run(bytes[0], bytes[1], bytes[2], bytes[3], index));
        }
    }
}
