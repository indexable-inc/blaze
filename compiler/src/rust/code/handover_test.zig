//! Tests of `handover.zig` on graphs made by hand. The builder of graphs gives a call's result a temporary of its own,
//! so source text never makes `x = f(&x)` one call.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const handover = @import("handover.zig");
const testing = std.testing;

const Test = struct {
    arena: std.heap.ArenaAllocator,
    ts: ty.Types,
    /// Three words, so in memory.
    array: ty.Ty,

    const lower = @import("lower.zig");
    const native = @import("native_test.zig");

    fn init(s: *Test) !void {
        s.arena = .init(testing.allocator);
        errdefer s.arena.deinit();
        const global = try s.arena.allocator().create(ty.Global);
        try global.init(s.arena.allocator());
        s.ts = .{ .global = global };
        const len = try s.ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 3, .w1 = 0, .w2 = 0, .w3 = 0 } });
        s.array = try s.ts.make(.{ .array = .{ .elem = .prim(.u64), .len = len } });
    }

    fn deinit(s: *Test) void {
        s.ts.global.deinit();
        s.arena.deinit();
    }

    /// `text` with arrays for the locals of `arrays`.
    fn body(s: *Test, text: []const u8, arrays: []const u32) !g.Body {
        const a = s.arena.allocator();
        var b = try native.parse(a, text);
        const locals = try a.dupe(g.LocalInfo, b.locals);
        for (arrays) |i| locals[i].ty = s.array;
        b.locals = locals;
        b.blocks = try a.dupe(g.BlockInfo, b.blocks);
        return b;
    }
};

fn at(i: u32) g.Place {
    return .of(@fromBackingInt(i));
}

test "rust.code handover a destination is new until it is written or lent, and again when its storage is" {
    var s: Test = undefined;
    try s.init();
    defer s.deinit();
    const live: g.Statement = .{ .storage_live = @fromBackingInt(3) };
    const dead: g.Statement = .{ .storage_dead = @fromBackingInt(3) };
    const write: g.Statement = .{ .assign = .{ .place = at(3), .value = .{ .use = .{ .copy = at(1) } } } };
    const away: g.Statement = .{ .assign = .{ .place = at(4), .value = .{ .use = .{ .move = at(3) } } } };
    const read: g.Statement = .{ .assign = .{ .place = at(4), .value = .{ .use = .{ .copy = at(3) } } } };
    const lend: g.Statement = .{ .assign = .{
        .place = at(5),
        .value = .{ .raw_ref = .{ .mutability = .mut, .place = at(3) } },
    } };
    const Row = struct {
        bool,
        []const g.Statement,
        struct { dest: u32 = 3, arg: ?g.Operand = null, again: bool = false, pad: bool = false },
    };
    for ([_]Row{
        .{ true, &.{live}, .{} },
        .{ true, &.{}, .{} },
        // What it holds matters only if a panic of the callee leaves it to the caller.
        .{ true, &.{ live, write, read }, .{} },
        .{ false, &.{ live, write }, .{ .pad = true } },
        .{ true, &.{ live, write, away }, .{ .pad = true } },
        .{ true, &.{ live, write, away }, .{} },
        .{ true, &.{ live, write, dead, live }, .{} },
        .{ false, &.{ live, lend }, .{} },
        // The address of what moved away is still known.
        .{ false, &.{ live, write, lend, away }, .{} },
        .{ true, &.{ live, lend, dead, live }, .{} },
        .{ false, &.{live}, .{ .arg = .{ .copy = at(3) } } },
        .{ false, &.{ live, write }, .{ .arg = .{ .move = at(3) } } },
        .{ true, &.{ live, write }, .{ .dest = 4, .arg = .{ .move = at(3) } } },
        // The caller made what a parameter holds, and nothing for the result.
        .{ false, &.{}, .{ .dest = 1, .pad = true } },
        .{ true, &.{}, .{ .dest = 0 } },
        // The second time round it holds the first result.
        .{ false, &.{}, .{ .again = true, .pad = true } },
        .{ true, &.{live}, .{ .again = true, .pad = true } },
        .{ false, &.{ live, lend }, .{ .again = true } },
        .{ true, &.{ live, lend, dead, live }, .{ .again = true } },
    }, 0..) |row, i| {
        errdefer std.debug.print("row {d}\n", .{i});
        var b = try s.body("1 u64 u64 u64 u64 u64 u64; goto 1; switch 2 2 1 0; ret; 4 copy 1; ret", &.{ 0, 1, 3, 4 });
        const args: []const g.Operand = if (row[2].arg) |*op| op[0..1] else &.{};
        b.operands = args;
        const last: g.Statement = .{ .assign = .{ .place = at(5), .value = .{ .discriminant = at(row[2].dest) } } };
        b.statements = try std.mem.concat(s.arena.allocator(), g.Statement, &.{ row[1], &.{last} });
        const blocks = @constCast(b.blocks);
        blocks[0].statements.len = @intCast(row[1].len);
        blocks[3].statements = .{ .start = @intCast(row[1].len), .len = 1 };
        blocks[0].terminator = .{ .call = .{
            .callee = .{ .copy = at(2) },
            .args = .{ .len = @intCast(args.len) },
            .dest = at(row[2].dest),
            .target = @fromBackingInt(if (row[2].again) 1 else 2),
            .unwind = if (row[2].pad) .{ .cleanup = @fromBackingInt(3) } else .resume_,
        } };
        var l = (try @import("lives.zig").of(testing.allocator, s.ts, null, &b)).?;
        defer l.deinit();
        var h = try handover.plan(testing.allocator, &l);
        defer h.deinit(testing.allocator);
        try testing.expectEqual(row[0], h.results.isSet(0));
    }
}

test "rust.code handover an argument is the caller's own place only if nobody sees it again" {
    var s: Test = undefined;
    try s.init();
    defer s.deinit();
    const write: g.Statement = .{ .assign = .{ .place = at(3), .value = .{ .use = .{ .copy = at(1) } } } };
    const read: g.Statement = .{ .assign = .{ .place = at(5), .value = .{ .discriminant = at(3) } } };
    const raw: g.Statement = .{ .assign = .{
        .place = at(5),
        .value = .{ .raw_ref = .{ .mutability = .mut, .place = at(3) } },
    } };
    const lend: g.Statement = .{ .assign = .{
        .place = at(5),
        .value = .{ .ref = .{ .kind = .shared, .region = undefined, .place = at(3) } },
    } };
    const Row = struct {
        gives: bool,
        /// Null: it is written.
        before: ?[]const g.Statement = null,
        args: []const g.Operand = &.{.{ .move = at(3) }},
        /// What the ways out read: that of a return, and that of a panic.
        after: []const g.Statement = &.{},
        pad: []const g.Statement = &.{},
    };
    for ([_]Row{
        .{ .gives = true },
        .{ .gives = true, .args = &.{.{ .copy = at(3) }} },
        .{ .gives = false, .args = &.{.{ .copy = at(3) }}, .after = &.{read} },
        .{ .gives = false, .args = &.{.{ .copy = at(3) }}, .before = &.{ write, lend } },
        .{ .gives = false, .after = &.{read} },
        .{ .gives = false, .pad = &.{read} },
        // A new value may come into the place afterwards.
        .{ .gives = true, .after = &.{ write, read }, .pad = &.{ write, read } },
        .{ .gives = true, .before = &.{ write, lend } },
        .{ .gives = false, .before = &.{ write, raw } },
        .{ .gives = false, .args = &.{ .{ .move = at(3) }, .{ .copy = at(3) } } },
        .{ .gives = false, .args = &.{ .{ .move = at(3) }, .{ .move = at(3) } } },
        .{ .gives = true, .args = &.{ .{ .move = at(3) }, .{ .copy = at(1) } } },
    }, 0..) |row, i| {
        errdefer std.debug.print("row {d}\n", .{i});
        var b = try s.body("1 u64 u64 u64 u64 u64 u64; goto 1; goto 2; ret; ret", &.{ 0, 1, 3, 4 });
        b.operands = row.args;
        const before = row.before orelse &.{write};
        b.statements = try std.mem.concat(s.arena.allocator(), g.Statement, &.{ before, row.after, row.pad });
        const blocks = @constCast(b.blocks);
        var start: u32 = 0;
        for ([_][]const g.Statement{ before, row.after, row.pad }, [_]usize{ 0, 1, 3 }) |list, k| {
            blocks[k].statements = .{ .start = start, .len = @intCast(list.len) };
            start += @intCast(list.len);
        }
        blocks[0].terminator = .{ .call = .{
            .callee = .{ .copy = at(2) },
            .args = .{ .len = @intCast(row.args.len) },
            .dest = at(4),
            .target = @fromBackingInt(1),
            .unwind = .{ .cleanup = @fromBackingInt(3) },
        } };
        var l = (try @import("lives.zig").of(testing.allocator, s.ts, null, &b)).?;
        defer l.deinit();
        var h = try handover.plan(testing.allocator, &l);
        defer h.deinit(testing.allocator);
        try testing.expectEqual(row.gives, h.arguments.isSet(0));
    }
}

test "rust.code handover a callee that writes its result first still reads what the caller lends or passes" {
    const eval = @import("eval.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    var s: Test = undefined;
    try s.init();
    defer s.deinit();
    const a = s.arena.allocator();
    const item = try s.ts.make(.{ .fn_def = .{ .def = .fromRaw(1), .args = .no_args } });
    const pointer = try s.ts.make(.{ .ptr = .{ .ty = s.array, .mutability = .mut } });
    const three = s.ts.get(s.array).array.len;
    const steps = [_]g.Projection{
        .deref,
        .{ .constant_index = .{ .min_len = 3, .offset = 0, .from_end = false } },
        .{ .constant_index = .{ .min_len = 3, .offset = 1, .from_end = false } },
    };
    // The array itself or its address goes to the callee: `x = f(x, y)` and `x = f(&raw x, y)`.
    for ([_]bool{ false, true }) |lent| {
        const given = if (lent) pointer else s.array;
        // f: _0 = [y; 3]; _3 = first of the array; _0[1] = _3
        var callee = try s.body("2 u64 u64 u64 u64; 0 copy 2; 3 copy 1; 0 copy 3; ret", &.{0});
        @constCast(callee.locals)[1].ty = given;
        callee.projections = &steps;
        const inner = @constCast(callee.statements);
        inner[0].assign.value = .{ .repeat = .{ .value = .{ .copy = at(2) }, .len = three } };
        inner[1].assign.value.use.copy.path = if (lent) .{ .start = 0, .len = 2 } else .{ .start = 1, .len = 1 };
        inner[2].assign.place.path = .{ .start = 2, .len = 1 };
        // _3 = [x; 3]; _4 = &raw _3; _3 = f(.., y); _3[1]
        var caller = try s.body("2 u64 u64 u64 u64 u64; 3 copy 1; 4 copy 1; goto 1; 0 copy 3; ret", &.{3});
        @constCast(caller.locals)[4].ty = pointer;
        caller.projections = &steps;
        const outer = @constCast(caller.statements);
        outer[0].assign.value = .{ .repeat = .{ .value = .{ .copy = at(1) }, .len = three } };
        outer[1].assign.value = .{ .raw_ref = .{ .mutability = .mut, .place = at(3) } };
        outer[2].assign.value.use.copy.path = .{ .start = 2, .len = 1 };
        caller.operands = &.{ .{ .copy = at(if (lent) 4 else 3) }, .{ .copy = at(2) } };
        @constCast(caller.blocks)[0].terminator = .{ .call = .{
            .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } },
            .args = .{ .len = 2 },
            .dest = at(3),
            .target = @fromBackingInt(1),
            .unwind = .unreachable_,
        } };

        const sig = try s.ts.make(.{ .sig = .{
            .tys = try s.ts.list(&.{ .of(.ty, given), .of(.ty, .prim(.u64)), .of(.ty, s.array) }),
            .abi = .empty,
            .flags = .{},
        } });
        var module: @import("../../ir/ssa/mod.zig").Module = .{};
        var instances: Test.lower.calls.Instances = .{};
        try instances.put(a, item, .{
            .id = try module.addFunction(a, try Test.lower.lower(a, s.ts, &callee)),
            .signature = try .ofSig(s.ts, sig),
        });
        const entry = try module.addFunction(
            a,
            try Test.lower.lowerWith(a, s.ts, &caller, .{ .instances = &instances }),
        );
        var code = try calling.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, entry);
        var bodies: eval.Bodies = .{};
        try bodies.put(a, item, &callee);
        try testing.expectEqual(5, try eval.evalProgram(a, s.ts, &caller, &.{ 5, 9 }, &bodies, 1000));
        try testing.expectEqual(5, run(5, 9));
    }
}
