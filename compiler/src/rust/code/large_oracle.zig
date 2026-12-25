//! Called from `dev c-oracle`. Fold the returned fields in declaration order
//! so losing or swapping a word changes the observable result.
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const layout = @import("../layout/mod.zig");
const lower = @import("lower.zig");
const native = @import("native_test.zig");
const calling = @import("../../codegen/tests/calling.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const ids = @import("../ids.zig");
const Origin = @import("../body/hir.zig").Origin;
const Table = lower.calls.records_api.Table;
const A = std.mem.Allocator;
const testing = std.testing;
const word = ty.Ty.prim(.u64);
const c_symbol: ids.Symbol = @fromBackingInt(1);

fn operand(index: u32) g.Operand {
    return .{ .copy = .of(@fromBackingInt(index)) };
}

const Fixture = struct {
    body: g.Body,
    signature: ty.Sig,
    record: ty.Ty,

    fn init(a: A, ts: ty.Types, table: *Table, n: u32, fields: u32, convention: ids.Symbol) !Fixture {
        if (fields != 3 and fields != 4 and fields != 7) return error.InvalidRecordWidth;
        if (n > std.math.maxInt(u32) - fields - 3) return error.TooManyArguments;
        const def = ids.Def.fromRaw(20 + fields);
        const record = try ts.make(.{ .adt = .{ .def = def, .args = .no_args } });
        const field_types = try a.alloc(ty.Ty, fields);
        @memset(field_types, word);
        const info = try a.alloc(layout.Layout, fields);
        @memset(info, layout.primitive(.u64, 8));
        try table.put(a, record, .{
            .fields = field_types,
            .info = try layout.held(a, try layout.record(a, info, .{ .c = true })),
            .c = true,
        });

        const types = try a.alloc(ty.Arg, n + 3);
        @memset(types, .of(.ty, word));
        types[n] = .of(.ty, record);
        types[n + 2] = .of(.ty, record);
        const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(types), .abi = convention, .flags = .{} } });
        var body = try native.parse(a, "3 u64 u64 u64 u64 u64 u64; goto 1; ret");
        const locals = try a.dupe(g.LocalInfo, body.locals);
        body.locals = locals;
        if (convention != .empty) locals[1].ty = try ts.make(.{ .fn_ptr = .{ .regions = 0, .sig = sig } });
        locals[4].ty = record;
        locals[5].ty = record;

        const operands = try a.alloc(g.Operand, fields + n + 2);
        body.operands = operands;
        for (0..fields) |i| operands[i] = operand(2 + @as(u32, @intCast(i % 2)));
        @memset(operands[fields..][0..n], operand(2));
        operands[fields + n] = operand(4);
        operands[fields + n + 1] = operand(3);

        const count = 2 * fields + @as(u32, @intFromBool(convention == .empty));
        const statements = try a.alloc(g.Statement, count);
        body.statements = statements;
        const origins = try a.alloc(Origin, statements.len);
        @memset(origins, locals[0].origin);
        body.statement_origins = origins;
        statements[0] = .{ .assign = .{
            .place = .of(@fromBackingInt(4)),
            .value = .{ .aggregate = .{
                .kind = .{ .adt = .{ .def = def, .variant = 0, .args = .no_args } },
                .fields = .{ .len = fields },
            } },
        } };
        const projections = try a.alloc(g.Projection, fields);
        body.projections = projections;
        const prime = try ts.make(.{ .ct_int = .{ .ty = ty.Ty.prim(.u64), .w0 = 31, .w1 = 0, .w2 = 0, .w3 = 0 } });
        for (projections, 0..) |*proj, index| {
            const i: u32 = @intCast(index);
            proj.* = .{ .field = .{ .index = i, .ty = word } };
            var field = operand(5);
            field.copy.path = .{ .start = i, .len = 1 };
            if (i == 0) {
                statements[1] = .{ .assign = .{ .place = .of(.ret), .value = .{ .use = field } } };
                continue;
            }
            statements[2 * i] = .{ .assign = .{
                .place = .of(.ret),
                .value = .{ .binary = .{
                    .op = .mul,
                    .lhs = operand(0),
                    .rhs = .{ .constant = .{ .ty = word, .value = .{ .term = prime } } },
                } },
            } };
            statements[2 * i + 1] = .{ .assign = .{
                .place = .of(.ret),
                .value = .{ .binary = .{ .op = .add, .lhs = operand(0), .rhs = field } },
            } };
        }
        if (convention == .empty) {
            // A by-value parameter must not alias the caller's copy.
            var original = operand(4);
            original.copy.path = .{ .start = fields - 1, .len = 1 };
            statements[count - 1] = .{ .assign = .{
                .place = .of(.ret),
                .value = .{ .binary = .{ .op = .sub, .lhs = operand(0), .rhs = original } },
            } };
        }
        const blocks = try a.dupe(g.BlockInfo, body.blocks);
        body.blocks = blocks;
        blocks[0].statements = .{ .len = 1 };
        const callee: g.Operand = if (convention != .empty)
            operand(1)
        else
            .{ .constant = .{
                .ty = try ts.make(.{ .fn_def = .{ .def = .fromRaw(9), .args = .no_args } }),
                .value = .zero_sized,
            } };
        blocks[0].terminator = .{ .call = .{
            .callee = callee,
            .args = .{ .start = fields, .len = n + 2 },
            .dest = .of(@fromBackingInt(5)),
            .target = @fromBackingInt(1),
            .unwind = .unreachable_,
        } };
        blocks[1].statements = .{ .start = 1, .len = count - 1 };
        return .{ .body = body, .signature = sig, .record = record };
    }
};

pub fn check(comptime abi: lower.calls.Target, ts: ty.Types, address: usize, n: u32, fields: u32) !void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: Table = .{};
    const caller = try Fixture.init(a, ts, &table, n, fields, c_symbol);
    var module: ssa.Module = .{};
    const entry = try module.addFunction(
        a,
        try lower.lowerWith(a, ts, &caller.body, .{ .records = &table, .c_abi = .only(c_symbol, "C"), .target = abi }),
    );
    var code = try calling.publishAbi(a, &module, abi);
    defer code.deinit();
    const cc = comptime calling.callerConvention(abi);
    const run = try code.getFn(*const fn (usize, u64, u64) callconv(cc) u64, entry);
    var random = std.Random.DefaultPrng.init((@as(u64, fields) << 32) | n);
    const rng = random.random();
    for (0..2048) |_| {
        const x = rng.int(u64);
        const y = rng.int(u64);
        errdefer std.debug.print("large record {s} fields={d} prefix={d} x={x} y={x}\n", .{
            @tagName(abi),
            fields,
            n,
            x,
            y,
        });
        var total: u64 = 1;
        for (0..n) |_| total = total *% 31 +% x;
        var expected: u64 = 0;
        for (0..fields) |i| {
            const input = if (i % 2 == 0) x else y;
            expected = expected *% 31 +% (input *% (i + 1) +% total +% y);
        }
        try testing.expectEqual(expected, run(address, x, y));
    }
}

test "rust.code large records pass by value and return through memory" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var random = std.Random.DefaultPrng.init(1618);
    const rng = random.random();
    for ([_]u32{ 3, 4, 7 }) |fields| {
        var table: Table = .{};
        const caller = try Fixture.init(a, ts, &table, 0, fields, .empty);
        var callee = try native.parse(a, "2 u64 u64 u64; 1 sub 1 2; 0 copy 1; ret");
        const locals = try a.dupe(g.LocalInfo, callee.locals);
        callee.locals = locals;
        locals[0].ty = caller.record;
        locals[1].ty = caller.record;
        callee.projections = caller.body.projections;
        const statements = try a.dupe(g.Statement, callee.statements);
        callee.statements = statements;
        const last: g.Range = .{ .start = fields - 1, .len = 1 };
        statements[0].assign.place.path = last;
        statements[0].assign.value.binary.lhs.copy.path = last;
        const item = caller.body.blocks[0].terminator.call.callee.constant.ty;
        var module: ssa.Module = .{};
        const id = try module.addFunction(a, try lower.lowerWith(a, ts, &callee, .{ .records = &table }));
        var instances: lower.calls.Instances = .{};
        try instances.put(a, item, .{ .id = id, .signature = try .ofSig(ts, caller.signature) });
        const entry = try module.addFunction(
            a,
            try lower.lowerWith(a, ts, &caller.body, .{ .records = &table, .instances = &instances }),
        );
        var code = try calling.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64, u64, u64) callconv(.c) u64, entry);
        var bodies: lower.evaluator.Bodies = .{};
        try bodies.put(a, item, &callee);
        var scratch = std.heap.ArenaAllocator.init(testing.allocator);
        defer scratch.deinit();
        for (0..2048) |_| {
            defer _ = scratch.reset(.retain_capacity);
            const x = rng.int(u64);
            const y = rng.int(u64);
            var expected: u64 = 0;
            for (0..fields) |i| {
                var v = if (i % 2 == 0) x else y;
                if (i == fields - 1) v -%= y;
                expected = expected *% 31 +% v;
            }
            expected -%= if (fields % 2 == 0) y else x;
            const interpreted = try lower.evaluator.program(
                scratch.allocator(),
                ts,
                &caller.body,
                &.{ 0, x, y },
                &bodies,
                1024,
                .{ .table = &table },
            );
            try testing.expectEqual(@as(u128, expected), interpreted);
            try testing.expectEqual(expected, run(0, x, y));
        }
    }
}
