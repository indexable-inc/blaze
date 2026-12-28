//! Loops that look for a byte of a random set, before and after the search in vectors, as the interpreter runs them.
//! It gives the bytes that the program may not read other values each time, and refuses a read into another page.
const std = @import("std");
const A = std.mem.Allocator;
const ssa = @import("../../ssa/mod.zig");
const search = @import("../loop_search.zig");
const lanes = @import("../loop_lanes.zig");
const Interp = ssa.Interp;
const Id = ssa.ValueId;
const debug = std.debug;
const testing = std.testing;
const heap = std.heap;

/// One comparison of the byte.
const Term = union(enum) {
    byte: u8,
    span: [2]u8,
    bits: u8,
    needle,
    /// A span but for one byte in it, asked in a block of its own behind the span: both ways out of it go on.
    except: [3]u8,
    /// A span but for the needle, which is asked first.
    unless: [2]u8,
};
const most_terms = 12;

const Shape = struct {
    terms: [most_terms]Term,
    len: usize,
    /// Each comparison has a branch of its own.
    apart: bool,
    /// The loop is entered only if there is a turn.
    asks_first: bool,
    /// It ends when the counter is the bound, and not when it is no longer below.
    equal: bool,
    /// The address walks, and not the place.
    pointer: bool,
    /// It goes from the last byte to the first.
    down: bool,
    /// Each turn asks the counter before it reads.
    top: bool,
    /// What it asked last goes with it.
    answer: bool,
    step: u64,
    needle: u8,

    fn init(r: std.Random) Shape {
        var s: Shape = .{
            .terms = undefined,
            .len = if (r.boolean()) r.intRangeAtMost(usize, 1, 5) else r.intRangeAtMost(usize, 6, most_terms),
            .apart = false,
            .asks_first = r.boolean(),
            .equal = false,
            .pointer = r.boolean(),
            .down = r.boolean(),
            .top = r.uintLessThan(u8, 4) == 0,
            .answer = r.uintLessThan(u8, 4) == 0,
            .step = r.int(u8),
            .needle = r.int(u8),
        };
        s.equal = s.asks_first and r.boolean();
        s.answer = s.answer and s.asks_first and !s.top;
        s.apart = s.len <= 3 and r.boolean();
        // At most three of these fit into the blocks of a turn beside three others.
        var ways: usize = 3;
        for (s.terms[0..s.len]) |*t| {
            if (ways != 0 and r.uintLessThan(u8, 6) == 0) {
                const x = r.int(u8);
                const last = x +| r.uintLessThan(u8, if (s.len > 5) 6 else 60);
                t.* = if (r.boolean())
                    .{ .except = .{ x, last, r.intRangeAtMost(u8, x, last) } }
                else
                    .{ .unless = .{ x, last } };
                ways -= 1;
                continue;
            }
            t.* = switch (r.uintLessThan(u8, 8)) {
                0...2 => .{ .byte = r.int(u8) },
                3...5 => blk: {
                    const x = r.int(u8);
                    break :blk .{ .span = .{
                        x,
                        x +| r.uintLessThan(u8, if (s.len > 5) 5 else if (r.boolean()) 12 else 160),
                    } };
                },
                6 => if (s.len > 5)
                    .{ .byte = r.int(u8) }
                else
                    .{ .bits = @as(u8, 0xff) << r.intRangeAtMost(u3, 5, 7) },
                else => .needle,
            };
        }
        return s;
    }

    fn stops(s: *const Shape, x: u8) bool {
        for (s.terms[0..s.len]) |t| if (switch (t) {
            .byte => |c| x == c,
            .span => |c| c[0] <= x and x <= c[1],
            .bits => |c| x & c != 0,
            .needle => x == s.needle,
            .except => |c| c[0] <= x and x <= c[1] and x != c[2],
            .unless => |c| c[0] <= x and x <= c[1] and x != s.needle,
        }) return true;
        return false;
    }

    /// `fn(bytes, from, n, needle)`: what the loop leaves in its counters, and which way it left.
    fn function(s: *const Shape, a: A, joins: *bool) !ssa.Function {
        var ways: usize = 0;
        defer joins.* = ways != 0;
        var b = try ssa.SsaBuilder.init(a, "search", &.{ .ptr, .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const on = try b.createBlock();
        const hit = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const from = try b.param(1);
        const n = try b.param(2);
        const needle = try b.param(3);
        try b.writeVar(0, entry, from);
        try b.writeVar(1, entry, n);
        try b.writeVar(2, entry, try b.gep(p, if (s.down) try b.sub(n, from) else from, 1));
        if (s.asks_first) {
            const some = try b.cmp(.cmp_ult, from, n);
            try b.writeVar(3, entry, some);
            try b.branch(some, head, done);
        } else try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const other = try b.readVar(1, head);
        const place = try b.readVar(2, head);
        const answer = if (s.answer) try b.readVar(3, head) else ssa.NONE;
        if (s.top) {
            const body = try b.createBlock();
            try b.branch(try b.cmp(if (s.equal) .cmp_ne else .cmp_ult, i, n), body, done);
            b.switchToBlock(body);
        }
        const byte = try b.load8(if (s.pointer) place else try b.gep(p, if (s.down) try b.sub(n, i) else i, 1), 0);
        var any: Id = ssa.NONE;
        for (s.terms[0..s.len], 0..) |t, k| {
            const within = switch (t) {
                .except => |c| c[0..2].*,
                .unless => |c| c,
                else => null,
            };
            if (within) |c| {
                const inner = try b.createBlock();
                const next = try b.createBlock();
                const spans = try b.cmp(.cmp_ule, try b.sub(byte, try b.constU64(c[0])), try b.constU64(c[1] - c[0]));
                const free = try b.cmp(.cmp_eq, byte, if (t == .except) try b.constU64(t.except[2]) else needle);
                if (t == .except) try b.branch(spans, inner, next) else try b.branch(free, next, inner);
                b.switchToBlock(inner);
                if (t == .except) try b.branch(free, next, hit) else try b.branch(spans, hit, next);
                b.switchToBlock(next);
                ways += 1;
                continue;
            }
            const is = switch (t) {
                .byte => |c| try b.cmp(.cmp_eq, byte, try b.constU64(c)),
                .span => |c| try b.cmp(.cmp_ule, try b.sub(byte, try b.constU64(c[0])), try b.constU64(c[1] - c[0])),
                .bits => |c| try b.cmp(.cmp_ne, try b.bitAnd(byte, try b.constU64(c)), try b.constU64(0)),
                .needle => try b.cmp(.cmp_eq, byte, needle),
                .except, .unless => unreachable,
            };
            if (s.apart and k + 1 < s.len) {
                const next = try b.createBlock();
                try b.branch(is, hit, next);
                b.switchToBlock(next);
            } else any = if (any == ssa.NONE) is else try b.bitOr(any, is);
        }
        if (any == ssa.NONE) try b.jump(on) else try b.branch(any, hit, on);
        b.switchToBlock(on);
        const i_next = try b.add(i, try b.constU64(1));
        try b.writeVar(0, on, i_next);
        try b.writeVar(1, on, try b.add(other, try b.constU64(s.step)));
        try b.writeVar(2, on, try b.gep(place, try b.constU64(if (s.down) std.math.maxInt(u64) else 1), 1));
        if (s.top) try b.jump(head) else {
            const more = try b.cmp(if (s.equal) .cmp_ne else .cmp_ult, i_next, n);
            try b.writeVar(3, on, more);
            try b.branch(more, head, done);
        }
        for ([_]ssa.BlockId{ hit, done }, 0..) |to, k| {
            b.switchToBlock(to);
            const count = try b.mul(try b.readVar(0, to), try b.constU64(1000));
            var both = try b.add(count, try b.readVar(1, to));
            if (s.answer and k == 0) both = try b.select(.u64, answer, both, count);
            const walked = try b.sub(try b.readVar(2, to), p);
            try b.ret(try b.add(try b.mul(try b.add(both, walked), try b.constU64(2)), try b.constU64(k)));
        }
        return b.finish();
    }
};

/// How many searches looked the bytes up in tables, and how many turns had ways that meet again.
var tables: usize = 0;
var joined: usize = 0;

/// How many sums and differences are with 0.
fn idle(f: *const ssa.Function) usize {
    var n: usize = 0;
    for (0..f.insts.len) |i| {
        const x = f.insts.get(i);
        if (x.op == .add or x.op == .sub) {
            n += @intFromBool(f.insts.items(.op)[x.rhs] == .const_u64 and f.constValueAt(x.rhs) == 0);
        }
    }
    return n;
}

/// Whether the search took the loop.
fn compare(a: A, seed: u64, loud: bool) !bool {
    errdefer if (loud) debug.print("search of seed {d}, alone with BLAZE_RANDOM_PROGRAM={d}\n", .{ seed, seed });
    var random: std.Random.DefaultPrng = .init(seed);
    const r = random.random();
    const shape: Shape = .init(r);
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var branches = false;
    const before = try m.addFunction(a, try shape.function(a, &branches));
    const after = try m.addFunction(a, try shape.function(a, &branches));
    var arena: heap.ArenaAllocator = .init(a);
    defer arena.deinit();
    if (!try lanes.run(a, &m.functions.items[after], arena.allocator())) return false;
    try ssa.validateModule(a, &m);
    if (idle(&m.functions.items[after]) > idle(&m.functions.items[before])) return error.AddsNothing;
    joined += @intFromBool(branches);
    const lookup: ssa.VectorOp = .tbl;
    const insts = m.functions.items[after].insts;
    for (insts.items(.op), insts.items(.aux)) |op, aux| {
        if (op == .v128 and aux == lookup.encode()) {
            tables += 1;
            break;
        }
    }

    var passing: [256]u8 = undefined;
    var stopping: [256]u8 = undefined;
    var pass: usize = 0;
    var stop: usize = 0;
    for (0..256) |x| {
        if (shape.stops(@intCast(x))) {
            stopping[stop] = @intCast(x);
            stop += 1;
        } else {
            passing[pass] = @intCast(x);
            pass += 1;
        }
    }
    if (pass == 0 or stop == 0) return true;
    const n = r.uintAtMost(u32, if (seed % 8 == 0) 400 else 100);
    const front = r.uintLessThan(u32, 70);
    var run: Interp = .init(a, &m, .{});
    run.place = 64 * r.uintLessThan(u64, 64);
    // One byte more than the bound says, for a loop that does not ask before its first turn. Behind it nothing is
    // known.
    const object = run.allocate(front + n + 1 + r.uintLessThan(u32, 40), 1) catch unreachable;
    const mean = r.intRangeAtMost(u32, 1, 120);
    for (0..front + n + 1) |k| {
        // Those before the text stop the loop, if anything looks at them.
        const stops = k < front or r.uintLessThan(u32, mean) == 0;
        run.store(.{ .slot = object }, @intCast(k), 1, .{
            .word = if (stops) stopping[r.uintLessThan(usize, stop)] else passing[r.uintLessThan(usize, pass)],
        }) catch unreachable;
    }
    for (0..n + 1) |from| {
        errdefer if (loud)
            debug.print("{any}\n{d} bytes from {d}, {d} before them, page {d}\n", .{
                shape,
                n,
                from,
                front,
                run.place.?,
            });
        const args = [_]Interp.Value{
            .{ .slot = .{ .base = object.base, .size = object.size, .off = front } },
            .{ .word = from },
            .{ .word = n },
            .{ .word = shape.needle },
        };
        run.fuel = 100_000;
        const want = try run.call(before, &args);
        run.fuel = 100_000 + @as(u32, @intCast(from));
        const got = run.call(after, &args) catch |err| {
            if (loud and err == error.Unknown) debug.print("stopped at {?}\n", .{run.stopped});
            return err;
        };
        if (want.word != got.word) return error.Different;
    }
    return true;
}

test "searches for random sets keep what random programs do" {
    const a = testing.allocator;
    if (try ssa.testing.random.number("BLAZE_RANDOM_PROGRAM")) |seed| {
        _ = try compare(a, seed, true);
        return;
    }
    const count = @max(600, try ssa.testing.random.number("BLAZE_RANDOM_SEEDS") orelse 0);
    var taken: usize = 0;
    tables = 0;
    joined = 0;
    for (0..count) |seed| taken += @intFromBool(try compare(a, seed, true));
    errdefer debug.print("{d} taken of {d}, {d} by tables, {d} with ways\n", .{ taken, count, tables, joined });
    try testing.expect(taken > count / 4 and tables > count / 20 and joined > count / 20);
}

test "a search that asks nothing of the page, or looks at bytes that are not its own, is found out" {
    const a = testing.allocator;
    defer search.planted = .nothing;
    for ([_]search.Plant{ .page, .before, .behind, .page64, .before64, .behind64 }) |plant| {
        search.planted = plant;
        errdefer debug.print("planted {t}\n", .{plant});
        // One before the text is seen only if the text begins right behind the start of a page.
        const found = for (0..20_000) |seed| {
            _ = compare(a, seed, false) catch |err| break err;
        } else return error.NotFound;
        // A turn too many reads what nothing wrote.
        const right = if (plant == .page or plant == .page64)
            found == error.FalseClaim
        else
            found == error.Different or found == error.Unknown;
        if (!right) return found;
    }
}

/// Count a prefix of equal words. The caller can only read up to the first unequal word.
fn prefix(a: A, width: u32, masked: bool) !ssa.Function {
    var b = try ssa.SsaBuilder.init(a, "prefix", &.{ .ptr, .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const count = try b.createBlock();
    const on = try b.createBlock();
    const done = try b.createBlock();
    const over = try b.createBlock();
    b.switchToBlock(entry);
    const base = try b.param(0);
    const n = try b.param(1);
    const mask = try b.param(2);
    const expected = try b.param(3);
    const start = try b.param(4);
    const end = try b.gep(base, n, width);
    try b.writeVar(0, entry, base);
    try b.writeVar(1, entry, start);
    try b.branch(try b.cmp(.cmp_ne, base, end), head, done);
    b.switchToBlock(head);
    const p = try b.readVar(0, head);
    const i = try b.readVar(1, head);
    const x = switch (width) {
        2 => try b.load16(p, 0),
        4 => try b.load32(p, 0),
        8 => try b.load64(p, 0),
        else => unreachable,
    };
    const same = try b.cmp(.cmp_eq, expected, if (masked) try b.bitAnd(x, mask) else x);
    try b.branch(same, count, done);
    b.switchToBlock(count);
    const one = try b.constU64(1);
    const next = try b.add(i, one);
    try b.branch(try b.cmp(.cmp_ult, next, i), over, on);
    b.switchToBlock(on);
    const q = try b.gep(p, one, width);
    try b.writeVar(0, on, q);
    try b.writeVar(1, on, next);
    try b.branch(try b.cmp(.cmp_eq, q, end), done, head);
    b.switchToBlock(done);
    try b.ret(try b.readVar(1, done));
    b.switchToBlock(over);
    try b.ret(try b.constU64(42));
    return b.finish();
}

test "word searches respect masked mismatches, page boundaries and counter overflow" {
    const a = testing.allocator;
    for ([_]u32{ 2, 4, 8 }) |width| {
        for ([_]bool{ false, true }) |masked| {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            const before = try m.addFunction(a, try prefix(a, width, masked));
            const after = try m.addFunction(a, try prefix(a, width, masked));
            try testing.expect(try lanes.run(a, &m.functions.items[after], a));
            try ssa.validateModule(a, &m);
            try testing.expect(std.mem.containsAtLeastScalar(
                ssa.Op,
                m.functions.items[after].insts.items(.op),
                .peek128,
                4,
            ));
            const group = 64 / width;
            const high: u64 = @as(u64, 1) << @intCast(8 * width - 1);
            const mask = high | 1;
            for (0..group * 2 + 2) |match| {
                var run: Interp = .init(a, &m, .{});
                const object = try run.allocate(@intCast(width * (match + 1)), 1);
                for (0..match + 1) |i| {
                    const x = if (i == match) 1 else high | 1;
                    try run.store(.{ .slot = object }, @intCast(i * width), width, .{
                        .word = if (masked) x | 2 else x,
                    });
                }
                for ([_]u64{ 0, 3, ssa.smallest_page - 64, ssa.smallest_page - 63, ssa.smallest_page - 1 }) |at| {
                    run.place = at;
                    // The bound may exceed the allocation. Only a mismatch keeps that loop in bounds.
                    for ([_]u64{ match, group * 3, 0 }) |n| {
                        const last = std.math.maxInt(u64);
                        for ([_]u64{ 0, last - @as(u64, group), last - 1 }) |start| {
                            var expected = mask;
                            if (start == 0 and at == 3 and width < 8) expected |= high * 2;
                            if (start == 0 and at == ssa.smallest_page - 64 and masked) expected |= 2;
                            const values = [_]Interp.Value{
                                .{ .slot = object },   .{ .word = n },     .{ .word = mask },
                                .{ .word = expected }, .{ .word = start },
                            };
                            run.fuel = 10000;
                            const want = try run.call(before, &values);
                            run.fuel = 10000;
                            const got = try run.call(after, &values);
                            try testing.expectEqual(want.word, got.word);
                        }
                    }
                }
            }
        }
    }
}

test "loop_search refuses loops with proven trip-count upper bound below 16 and caps searched loops per function" {
    const a = testing.allocator;

    // 1. Dominated branch `n < 16` bounds trip count to `<= 15`: must stay scalar.
    //    `n < 17` allows 16 turns: must vectorize.
    for ([_]u64{ 16, 17 }) |guard_limit| {
        var b = try ssa.SsaBuilder.init(a, "guarded_search", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const pre = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const step = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        const needle = try b.param(2);
        try b.branch(try b.cmp(.cmp_ult, n, try b.constU64(guard_limit)), pre, done);
        b.switchToBlock(pre);
        try b.writeVar(0, pre, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, n), body, done);
        b.switchToBlock(body);
        const byte = try b.load8(try b.add(p, i), 0);
        try b.branch(try b.cmp(.cmp_eq, byte, needle), done, step);
        b.switchToBlock(step);
        try b.writeVar(0, step, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(done);
        try b.ret(try b.constU64(0));
        var f = try b.finish();
        defer f.deinit(a);
        var arena = heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const changed = try lanes.run(a, &f, arena.allocator());
        try testing.expectEqual(guard_limit >= 17, changed);
    }

    // 2. Alignment-slack prefix `((p + 7) & ~7) - p` has proven range `0..7`: must stay scalar.
    {
        var b = try ssa.SsaBuilder.init(a, "align_prefix_search", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const step = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const needle = try b.param(1);
        const aligned = try b.bitAnd(try b.add(p, try b.constU64(7)), try b.constU64(~@as(u64, 7)));
        const slack = try b.sub(aligned, p);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, slack), body, done);
        b.switchToBlock(body);
        const byte = try b.load8(try b.add(p, i), 0);
        try b.branch(try b.cmp(.cmp_eq, byte, needle), done, step);
        b.switchToBlock(step);
        try b.writeVar(0, step, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(done);
        try b.ret(try b.constU64(0));
        var f = try b.finish();
        defer f.deinit(a);
        var arena = heap.ArenaAllocator.init(a);
        defer arena.deinit();
        try testing.expect(!try lanes.run(a, &f, arena.allocator()));
    }

    // 3. Function with 10 sequential dynamic-length byte-search loops caps vectorization at `cost.searched_loops`.
    {
        const cap = @import("../cost.zig").searched_loops;
        var b = try ssa.SsaBuilder.init(a, "many_searches", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const n = try b.param(1);
        const needle = try b.param(2);
        var cur = entry;
        for (0..cap + 2) |k| {
            const head = try b.createBlock();
            const body = try b.createBlock();
            const step = try b.createBlock();
            const next = try b.createBlock();
            b.switchToBlock(cur);
            try b.writeVar(@intCast(k), cur, try b.constU64(0));
            try b.jump(head);
            b.switchToBlock(head);
            const i = try b.readVar(@intCast(k), head);
            try b.branch(try b.cmp(.cmp_ult, i, n), body, next);
            b.switchToBlock(body);
            const byte = try b.load8(try b.add(p, i), 0);
            try b.branch(try b.cmp(.cmp_eq, byte, needle), next, step);
            b.switchToBlock(step);
            try b.writeVar(@intCast(k), step, try b.add(i, try b.constU64(1)));
            try b.jump(head);
            cur = next;
        }
        b.switchToBlock(cur);
        try b.ret(try b.constU64(0));
        var f = try b.finish();
        defer f.deinit(a);
        var arena = heap.ArenaAllocator.init(a);
        defer arena.deinit();
        try testing.expect(try lanes.run(a, &f, arena.allocator()));
        var shrn_count: usize = 0;
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
            if (op == .v128 and aux == ssa.VectorOp.shrn.encode()) shrn_count += 1;
        }
        // Each vectorized search loop emits 2 `shrn` ops (`edge` and `first`).
        try testing.expectEqual(cap * 2, shrn_count);
    }
}
