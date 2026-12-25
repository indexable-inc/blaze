//! The hidden location argument, behind every count of ordinary arguments, on both sides of the spill boundary.
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const layout = @import("../layout/mod.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("lower.zig");
const native = @import("native_test.zig");
const calling = @import("../../codegen/tests/calling.zig");
const calls = lower.calls;
const limit = @import("abi.zig").limit;
const t = std.testing;

const word = ty.Ty.prim(.u64);
const Shape = enum { word, wide, record };

fn local(i: usize) g.Place {
    return .of(@fromBackingInt(@as(u32, @intCast(i))));
}

const Fixture = struct {
    a: std.mem.Allocator,
    ts: ty.Types,
    result: ty.Ty,
    shape: Shape,
    origin: @FieldType(g.BlockInfo, "origin"),

    /// Locals: result, arguments, then `extra`. Every block ends as given and has its own origin.
    fn body(
        f: Fixture,
        def: u32,
        result: ty.Ty,
        args: usize,
        extra: []const ty.Ty,
        blocks: []const struct { []const g.Statement, g.Terminator },
        operands: []const g.Operand,
        projections: []const g.Projection,
    ) !g.Body {
        var b = try native.parse(f.a, "0 u64; ret");
        const locals = try f.a.alloc(g.LocalInfo, 1 + args + extra.len);
        for (locals, 0..) |*l, i| {
            l.* = .{
                .ty = if (i == 0) result else if (i <= args) word else extra[i - args - 1],
                .mutable = true,
                .origin = f.origin,
            };
        }
        var statements: std.ArrayList(g.Statement) = .empty;
        const infos = try f.a.alloc(g.BlockInfo, blocks.len);
        for (blocks, infos, 0..) |block, *info, i| {
            var origin = f.origin;
            origin.token = @fromBackingInt(def * 16 + @as(u32, @intCast(i)));
            info.* = .{
                .origin = origin,
                .statements = .{ .start = @intCast(statements.items.len), .len = @intCast(block[0].len) },
                .terminator = block[1],
            };
            try statements.appendSlice(f.a, block[0]);
        }
        const origins = try f.a.alloc(@TypeOf(f.origin), statements.items.len);
        @memset(origins, f.origin);
        b.owner = .fromRaw(def);
        b.args = @intCast(args);
        b.locals = locals;
        b.blocks = infos;
        b.statements = statements.items;
        b.statement_origins = origins;
        b.operands = operands;
        b.projections = projections;
        return b;
    }

    fn assign(place: g.Place, value: g.Rvalue) g.Statement {
        return .{ .assign = .{ .place = place, .value = value } };
    }

    fn call(callee: g.Operand, n: usize, dest: usize) g.Terminator {
        return .{ .call = .{
            .callee = callee,
            .args = .{ .len = @intCast(n) },
            .dest = local(dest),
            .target = @fromBackingInt(1),
            .unwind = .unreachable_,
        } };
    }

    fn item(t_: ty.Ty) g.Operand {
        return .{ .constant = .{ .ty = t_, .value = .zero_sized } };
    }

    fn field(at: u32) g.Place {
        return .{ .local = .ret, .path = .{ .start = at, .len = 1 } };
    }
};

test "rust.code caller location follows direct calls, tracked callers and function pointers" {
    for (std.enums.values(Shape)) |shape| {
        for ([_]usize{ 0, 1, 6, 7, 8, 9, limit - 2, limit - 1, limit, limit + 1, limit + 3 }) |n| {
            errdefer std.debug.print("{t} result, {d} arguments\n", .{ shape, n });
            var arena = std.heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const global = try a.create(ty.Global);
            try global.init(a);
            defer global.deinit();
            const ts: ty.Types = .{ .global = global };
            const record = try ts.make(.{ .adt = .{ .def = .fromRaw(90), .args = .no_args } });
            var records: calls.records_api.Table = .{};
            const part = layout.primitive(.u64, 8);
            try records.put(a, record, .{
                .fields = &.{ word, word, word },
                .info = try layout.held(a, try layout.record(a, &.{ part, part, part }, .{})),
                .c = false,
            });
            const result = switch (shape) {
                .word => word,
                .wide => ty.Ty.prim(.u128),
                .record => record,
            };
            const f: Fixture = .{
                .a = a,
                .ts = ts,
                .result = result,
                .shape = shape,
                .origin = (try native.parse(a, "0 u64; ret")).locals[0].origin,
            };
            const place = try ts.make(.{ .ref = .{ .region = .re_erased, .ty = word, .mutability = .not } });
            const tys = try a.alloc(ty.Arg, n + 1);
            @memset(tys, .of(.ty, word));
            tys[n] = .of(.ty, result);
            const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(tys), .abi = .empty, .flags = .{} } });
            const pointer = try ts.make(.{ .fn_ptr = .{ .regions = 0, .sig = sig } });
            var items: [3]ty.Ty = undefined;
            for (&items, 1..) |*it, i| {
                it.* = try ts.make(.{ .fn_def = .{ .def = .fromRaw(@intCast(i)), .args = .no_args } });
            }
            const leaf, const middle, const where = items;

            const projections = [_]g.Projection{
                .deref,
                .{ .field = .{ .index = 0, .ty = word } },
                .{ .field = .{ .index = 1, .ty = word } },
                .{ .field = .{ .index = 2, .ty = word } },
            };
            // leaf: `*caller_location() + a1 + 2 * a2 + ..`, as a fold so that every argument has its own weight.
            const sum = n + 2;
            var fold: std.ArrayList(g.Statement) = .empty;
            try fold.append(
                a,
                Fixture.assign(local(sum), .{ .use = .{ .copy = .{
                    .local = local(n + 1).local,
                    .path = .{ .start = 0, .len = 1 },
                } } }),
            );
            var expected: [2]u64 = @splat(0);
            for (1..n + 1) |i| {
                for (0..i) |_| {
                    try fold.append(
                        a,
                        Fixture.assign(local(sum), .{ .binary = .{
                            .op = .add,
                            .lhs = .{ .copy = local(sum) },
                            .rhs = .{ .copy = local(i) },
                        } }),
                    );
                }
            }
            const total: g.Operand = .{ .copy = local(sum) };
            switch (shape) {
                .word => try fold.append(a, Fixture.assign(local(0), .{ .use = total })),
                .wide => try fold.append(
                    a,
                    Fixture.assign(local(0), .{ .cast = .{ .kind = .int_to_int, .value = total, .ty = result } }),
                ),
                .record => for (1..4) |i|
                    try fold.append(a, Fixture.assign(Fixture.field(@intCast(i)), .{ .use = total })),
            }
            const leaf_body = try f.body(1, result, n, &.{ place, word }, &.{
                .{ &.{}, Fixture.call(Fixture.item(where), 0, n + 1) },
                .{ fold.items, .return_ },
            }, &.{}, &projections);

            const forwarded = try a.alloc(g.Operand, n);
            for (forwarded, 1..) |*op, i| op.* = .{ .copy = local(i) };
            const middle_body = try f.body(2, result, n, &.{}, &.{
                .{ &.{}, Fixture.call(Fixture.item(leaf), n, 0) },
                .{ &.{}, .return_ },
            }, forwarded, &projections);

            // The roots take x and pass x, 2x, 3x and so on.
            const extra = try a.alloc(ty.Ty, n + 2);
            @memset(extra, word);
            extra[n] = result;
            extra[n + 1] = pointer;
            const operands = try a.alloc(g.Operand, n);
            var prepare: std.ArrayList(g.Statement) = .empty;
            for (operands, 2..) |*op, i| {
                op.* = .{ .copy = local(i) };
                try prepare.append(
                    a,
                    Fixture.assign(
                        local(i),
                        if (i == 2)
                            .{ .use = .{ .copy = local(1) } }
                        else
                            .{ .binary = .{
                                .op = .add,
                                .lhs = .{ .copy = local(i - 1) },
                                .rhs = .{ .copy = local(1) },
                            } },
                    ),
                );
            }
            const got = n + 2;
            const back: g.Statement = Fixture.assign(local(0), switch (shape) {
                .word => .{ .use = .{ .copy = local(got) } },
                .wide => .{ .cast = .{ .kind = .int_to_int, .value = .{ .copy = local(got) }, .ty = word } },
                .record => .{ .use = .{ .copy = .{ .local = local(got).local, .path = .{ .start = 3, .len = 1 } } } },
            });
            const reify = Fixture.assign(local(got + 1), .{ .cast = .{
                .kind = .reify_fn,
                .value = Fixture.item(middle),
                .ty = pointer,
            } });
            const direct_body = try f.body(4, word, 1, extra, &.{
                .{ prepare.items, Fixture.call(Fixture.item(middle), n, got) },
                .{ &.{back}, .return_ },
            }, operands, &projections);
            try prepare.append(a, reify);
            const pointer_body = try f.body(5, word, 1, extra, &.{
                .{ prepare.items, Fixture.call(.{ .copy = local(got + 1) }, n, got) },
                .{ &.{back}, .return_ },
            }, operands, &projections);

            var module: ssa.Module = .{};
            var pool: lower.constants.Pool = .{ .allocator = a, .module = &module };
            var table: calls.intrinsics.Table = .empty;
            try table.put(a, where, .caller_location);
            var instances: calls.Instances = .{};
            try instances.put(a, leaf, .{ .id = 0, .signature = try .ofSig(ts, sig), .how = .located(true) });
            try instances.put(a, middle, .{ .id = 1, .signature = try .ofSig(ts, sig), .how = .located(true) });
            var opts: calls.Options = .{
                .instances = &instances,
                .records = &records,
                .pool = &pool,
                .intrinsics = &table,
            };
            const entry: g.Block = .entry;
            try t.expect(try calls.needsLocation(ts, &direct_body, opts, entry));
            try t.expect(try calls.needsLocation(ts, &leaf_body, opts, entry));
            try t.expect(!try calls.needsLocation(ts, &pointer_body, opts, entry));
            try t.expectError(error.GapCallerLocation, lower.lowerWith(a, ts, &direct_body, opts));
            try t.expectError(error.GapLocationShim, lower.lowerWith(a, ts, &pointer_body, opts));
            instances.getPtr(middle).?.how = try .shimmed(2);

            const definition: lower.constants.Site = .{ .crate = 0, .origin = middle_body.blocks[1].origin };
            const sites = [_]lower.constants.Site{
                .{ .crate = 0, .origin = direct_body.blocks[0].origin },
                definition,
            };
            const marks = [_]u64{ 0x1111_0000_0000, 0x2222_0000_0000 };
            for (sites, marks) |site, mark| {
                const image = try pool.plain(std.mem.asBytes(&mark), 8);
                try pool.place(image, false);
                try pool.locate(site, image);
            }
            const other = try pool.plain(&.{0}, 1);
            try t.expectError(error.DuplicateLocation, pool.locate(definition, other));
            opts.location = true;
            try t.expect(!try calls.needsLocation(ts, &leaf_body, opts, entry));
            _ = try module.addFunction(a, try lower.lowerWith(a, ts, &leaf_body, opts));
            _ = try module.addFunction(a, try lower.lowerWith(a, ts, &middle_body, opts));
            _ = try module.addFunction(a, try calls.shim(a, ts, instances.get(middle).?, definition, opts));
            opts.location = false;
            const direct = try module.addFunction(a, try lower.lowerWith(a, ts, &direct_body, opts));
            const through = try module.addFunction(a, try lower.lowerWith(a, ts, &pointer_body, opts));
            for (module.functions.items) |*func| try ssa.validateFunc(a, func, &module);
            var code = try calling.publish(a, &module);
            defer code.deinit();
            for (1..5) |x| {
                for (&expected, marks) |*e, mark| {
                    e.* = mark;
                    for (1..n + 1) |i| e.* += i * i * x;
                }
                try t.expectEqual(expected[0], (try code.getFn(*const fn (u64) callconv(.c) u64, direct))(x));
                try t.expectEqual(expected[1], (try code.getFn(*const fn (u64) callconv(.c) u64, through))(x));
            }
        }
    }
}
