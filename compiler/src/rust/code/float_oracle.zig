//! Called by `dev c-oracle`. Every argument has different bits even if its
//! type repeats. C hashes the object representations without FP arithmetic.
const std = @import("std");
const g = @import("../flow/graph.zig");
const Origin = @import("../body/hir.zig").Origin;
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const api = @import("lower.zig");
const t = std.testing;

const origin: Origin = .{ .token = @fromBackingInt(0), .place = .{ .buffer = @fromBackingInt(0), .node = .none } };

fn place(index: usize) g.Place {
    return .of(@fromBackingInt(@as(u32, @intCast(index))));
}

fn copy(index: usize) g.Operand {
    return .{ .copy = place(index) };
}

fn assign(index: usize, value: g.Rvalue) g.Statement {
    return .{ .assign = .{ .place = place(index), .value = value } };
}

fn cast(index: usize, src: usize, op: g.CastKind, dst: ty.Ty) g.Statement {
    return assign(index, .{ .cast = .{ .value = copy(src), .ty = dst, .kind = op } });
}

pub fn check(
    comptime convention: api.calls.Target,
    ts: ty.Types,
    target: usize,
    kinds: []const ty.Prim,
    result: ty.Prim,
    seed: u64,
    variadic: bool,
) !void {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    errdefer std.debug.print("mixed C signature {s} #{d}\n", .{ @tagName(convention), seed });
    const types = try a.alloc(ty.Arg, kinds.len + 1);
    const operands = try a.alloc(g.Operand, kinds.len);
    const locals = try a.alloc(g.LocalInfo, 6 + kinds.len);
    @memset(locals, .{ .ty = .prim(.u64), .mutable = true, .origin = origin });
    locals[4].ty = .prim(.u32);
    locals[5].ty = .prim(result);
    var statements: std.ArrayList(g.Statement) = .empty;
    for (kinds, 0..) |kind, i| {
        const term = ty.Ty.prim(kind);
        const dst = 6 + i;
        types[i] = .of(.ty, term);
        operands[i] = copy(dst);
        locals[dst].ty = term;
        try statements.append(a, assign(2, .{ .binary = .{ .op = .add, .lhs = copy(2), .rhs = copy(3) } }));
        if (kind == .f32) try statements.append(a, cast(4, 2, .int_to_int, .prim(.u32)));
        try statements.append(a, switch (kind) {
            .f32 => cast(dst, 4, .transmute, term),
            .f64 => cast(dst, 2, .transmute, term),
            .u8, .u16, .u32, .u64, .u128 => cast(dst, 2, .int_to_int, term),
            else => return error.BadOracleType,
        });
        if (kind == .u128) {
            try statements.append(a, assign(dst, .{ .binary = .{ .op = .mul, .lhs = copy(dst), .rhs = copy(dst) } }));
        }
    }
    types[kinds.len] = .of(.ty, .prim(result));
    const abi: @import("../ids.zig").Symbol = @fromBackingInt(1);
    const declared = if (variadic) try ts.list(&.{ types[0], types[kinds.len] }) else try ts.list(types);
    const sig = try ts.make(.{ .sig = .{ .tys = declared, .flags = .{ .variadic = variadic }, .abi = abi } });
    locals[1].ty = try ts.make(.{ .fn_ptr = .{ .regions = 0, .sig = sig } });
    const split: u32 = @intCast(statements.items.len);
    switch (result) {
        .f32 => {
            try statements.append(a, cast(4, 5, .transmute, .prim(.u32)));
            try statements.append(a, cast(0, 4, .int_to_int, .prim(.u64)));
        },
        .f64 => try statements.append(a, cast(0, 5, .transmute, .prim(.u64))),
        .u128 => {
            locals[0].ty = .prim(.u128);
            try statements.append(a, assign(0, .{ .use = copy(5) }));
        },
        else => return error.BadOracleResult,
    }
    const origins = try a.alloc(Origin, statements.items.len);
    @memset(origins, origin);
    const caller: g.Body = .{
        .owner = .fromRaw(0),
        .phase = .lowered,
        .args = 3,
        .locals = locals,
        .statements = statements.items,
        .statement_origins = origins,
        .blocks = &.{
            .{ .origin = origin, .statements = .{ .len = split }, .terminator = .{ .call = .{
                .callee = copy(1),
                .args = .{ .len = @intCast(kinds.len) },
                .dest = place(5),
                .target = @fromBackingInt(1),
                .unwind = .unreachable_,
            } } },
            .{
                .origin = origin,
                .statements = .{ .start = split, .len = @intCast(statements.items.len - split) },
                .terminator = .return_,
            },
        },
        .operands = operands,
        .projections = &.{},
        .targets = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    var module: ssa.Module = .{};
    const id = try module.addFunction(
        a,
        try api.lowerWith(a, ts, &caller, .{ .c_abi = .only(abi, "C"), .target = convention }),
    );
    var code = try @import("../../codegen/tests/calling.zig").publishAbi(a, &module, convention);
    defer code.deinit();
    const cc = comptime @import("../../codegen/tests/calling.zig").callerConvention(convention);
    const run = try code.getFn(*const fn (usize, u64, u64) callconv(cc) u64, id);
    const wide = try code.getFn(*const fn (usize, u64, u64) callconv(cc) u128, id);
    var prng = std.Random.DefaultPrng.init(seed);
    const rng = prng.random();
    for (0..2048) |_| {
        const x = rng.int(u64);
        const y = rng.int(u64) | 1;
        var expected: u128 = 1;
        var bits = x;
        for (kinds) |kind| {
            bits +%= y;
            const word: u128 = switch (kind) {
                .u128 => @as(u128, bits) * bits,
                .u8 => bits & 255,
                .u16 => bits & 65535,
                .u32, .f32 => bits & 0xffffffff,
                .u64, .f64 => bits,
                else => return error.BadOracleType,
            };
            expected = expected *% 31 +% word;
        }
        if (result == .u128) {
            try t.expectEqual(expected, wide(target, x, y));
            continue;
        }
        expected &= std.math.maxInt(u64);
        if (result == .f32) expected = (expected ^ (expected >> 32)) & 0xffffffff;
        try t.expectEqual(expected, run(target, x, y));
    }
}
