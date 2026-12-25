//! Records that C passes and returns, against a C compiler; see `dev c-oracle`.
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const lower = @import("lower.zig");
const floats = @import("floats.zig");
const records = @import("records.zig");
const native = @import("native_test.zig");
const calling = @import("../../codegen/tests/calling.zig");

pub fn check(comptime abi: lower.calls.Target, ts: ty.Types, target_address: usize, n: u32, kinds: [2]ty.Prim) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: records.Table = .{};
    const fields = [_]ty.Ty{ .prim(kinds[0]), .prim(kinds[1]) };
    const rec = try records.sample(a, ts, &table, fields);
    const single = kinds[0] == .f32;
    const word = ty.Ty.prim(if (single) .u32 else .u64);
    const symbol: @import("../ids.zig").Symbol = @fromBackingInt(1);
    var body = try native.parse(
        a,
        "3 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64; 6 copy 2; 7 copy 3; 4 copy 2; goto 1; 8 copy 5; 9 copy 5; 0 sub 8 9; ret",
    );
    const locals = try a.dupe(g.LocalInfo, body.locals);
    body.locals = locals;
    for ([_]usize{ 0, 2, 3, 8, 9 }) |i| locals[i].ty = word;
    locals[4].ty = rec;
    locals[5].ty = rec;
    const types = try a.alloc(ty.Arg, n + 3);
    @memset(types, .of(.ty, word));
    if (single) @memset(types[0..n], .of(.ty, .prim(.f32)));
    types[n] = .of(.ty, rec);
    types[n + 2] = .of(.ty, rec);
    const sig = try ts.make(.{ .sig = .{ .abi = symbol, .tys = try ts.list(types), .flags = .{} } });
    locals[1].ty = try ts.make(.{ .fn_ptr = .{ .sig = sig, .regions = 0 } });
    const stmts = try a.dupe(g.Statement, body.statements);
    body.statements = stmts;
    stmts[2].assign.value = .{ .aggregate = .{
        .kind = .{ .adt = .{ .def = ts.get(rec).adt.def, .variant = 0, .args = .no_args } },
        .fields = .{ .len = 2 },
    } };
    for (fields, 0..) |field, k| {
        locals[6 + k].ty = field;
        const path: g.Range = .{ .start = @intCast(k), .len = 1 };
        stmts[3 + k].assign.value.use.copy.path = path;
        if (field != word) {
            const conversion: g.CastKind = if (!single and (try records.lookup(&table, rec)).compact())
                .int_to_int
            else
                .transmute;
            const input = stmts[k].assign.value.use;
            const output = stmts[3 + k].assign.value.use;
            stmts[k].assign.value = .{ .cast = .{ .value = input, .ty = field, .kind = conversion } };
            stmts[3 + k].assign.value = .{ .cast = .{ .value = output, .ty = word, .kind = conversion } };
        }
    }
    body.projections = &.{
        .{ .field = .{ .index = 0, .ty = fields[0] } },
        .{ .field = .{ .index = 1, .ty = fields[1] } },
    };
    const operands = try a.alloc(g.Operand, n + 4);
    body.operands = operands;
    @memset(operands, .{ .copy = .of(@fromBackingInt(2)) });
    operands[0] = .{ .copy = .of(@fromBackingInt(6)) };
    operands[1] = .{ .copy = .of(@fromBackingInt(7)) };
    if (single) @memset(operands[2 .. n + 2], operands[0]);
    operands[n + 2] = .{ .copy = .of(@fromBackingInt(4)) };
    operands[n + 3] = .{ .copy = .of(@fromBackingInt(3)) };
    const blocks = try a.dupe(g.BlockInfo, body.blocks);
    body.blocks = blocks;
    blocks[0].terminator = .{ .call = .{
        .callee = .{ .copy = .of(@fromBackingInt(1)) },
        .args = .{ .start = 2, .len = n + 2 },
        .dest = .of(@fromBackingInt(5)),
        .target = @fromBackingInt(1),
        .unwind = .unreachable_,
    } };
    var module: @import("../../ir/ssa/mod.zig").Module = .{};
    const id = try module.addFunction(
        a,
        try lower.lowerWith(a, ts, &body, .{ .records = &table, .c_abi = .only(symbol, "C"), .target = abi }),
    );
    var code = try calling.publishAbi(a, &module, abi);
    defer code.deinit();
    const cc = comptime calling.callerConvention(abi);
    const run = try code.getFn(*const fn (usize, u64, u64) callconv(cc) u64, id);
    var random = std.Random.DefaultPrng.init(n);
    const rng = random.random();
    for (0..2048) |_| {
        const x = rng.int(u64);
        const y = rng.int(u64);
        errdefer std.debug.print("struct {s} {d} {x} {x}\n", .{ @tagName(abi), n, x, y });
        var total: u64 = 1;
        for (0..n) |_| total = total *% 31 +% x;
        if (single) {
            try std.testing.expectEqual(
                @as(u64, @as(u32, @truncate((x +% total) -% (y *% 4)))),
                run(target_address, x, y),
            );
            continue;
        }
        const left = if (floats.kind(fields[0]) != null)
            std.math.maxInt(u64)
        else
            (try lower.Integer.of(ts, fields[0])).mask();
        const right = if (floats.kind(fields[1]) != null)
            std.math.maxInt(u64)
        else
            (try lower.Integer.of(ts, fields[1])).mask();
        try std.testing.expectEqual(((x +% total) & left) -% ((y *% 3 +% y) & right), run(target_address, x, y));
    }
}
