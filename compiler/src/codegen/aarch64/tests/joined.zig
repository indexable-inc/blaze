//! Comparisons whose readers ask the flags, against the interpreter: `joined.zig`, and `share` in `selection.zig`.
const std = @import("std");
const ssa = @import("../../../ir/ssa/mod.zig");
const aarch64 = @import("../../aarch64.zig");
const jit = @import("../../jit.zig");
const joined = @import("../joined.zig");
const t = std.testing;
const Op = ssa.Op;
const enums = std.enums;

const compares = [_]Op{ .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule };
const Use = enum { branch, select, mask, value, stored };
const Fn = *const fn (u64, u64, u64, u64) callconv(.c) u64;

const max = std.math.maxInt(u64);
const top = @as(u64, 1) << 63;
/// Every outcome of the four flags: equal, less and greater in both orders alike, in one only, and with overflow.
const sides = [_][2]u64{
    .{ 7, 7 },         .{ 7, 8 },     .{ 8, 7 }, .{ max, 0 }, .{ 0, max }, .{ top, 1 },
    .{ top - 1, max }, .{ top, top },
};

fn finish(b: *ssa.SsaBuilder, cond: u32, use: Use) !void {
    switch (use) {
        .branch => {
            const yes = try b.createBlock();
            const no = try b.createBlock();
            try b.branch(cond, yes, no);
            for ([_]u32{ yes, no }, [_]u64{ 11, 22 }) |block, k| {
                b.switchToBlock(block);
                try b.sealBlock(block);
                try b.ret(try b.constU64(k));
            }
        },
        .select => try b.ret(try b.select(.u64, cond, try b.param(0), try b.param(3))),
        .mask => try b.ret(try b.select(.u64, cond, try b.constU64(0), try b.constU64(max))),
        .value => try b.ret(try b.select(.u64, cond, try b.constU64(1), try b.constU64(0))),
        // Read twice, so it is a value of its own.
        .stored => try b.ret(try b.add(
            try b.select(.u64, cond, try b.param(1), try b.param(2)),
            try b.reinterpret(cond, .u64),
        )),
    }
}

fn start() !ssa.SsaBuilder {
    var b = try ssa.SsaBuilder.init(t.allocator, "joined", &.{ .u64, .u64, .u64, .u64 }, .u64);
    errdefer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    return b;
}

fn add(m: *ssa.Module, b: *ssa.SsaBuilder) !void {
    var f = try b.finish();
    errdefer f.deinit(t.allocator);
    _ = try m.addFunction(t.allocator, f);
}

/// How many words of function `k` are conditional compares.
fn count(image: *const aarch64.CompiledModule, k: usize) usize {
    const from = image.fn_byte_offsets.items[k] / 4;
    const to = if (k + 1 < image.fn_byte_offsets.items.len)
        image.fn_byte_offsets.items[k + 1] / 4
    else
        image.code_words;
    var n: usize = 0;
    for (image.words.items[from..to]) |w| n += @intFromBool(w & 0xFFE0_0410 == 0xFA40_0000);
    return n;
}

fn same(m: *const ssa.Module, run: Fn, k: u32, args: [4]u64) !void {
    var vm = ssa.Interp.init(t.allocator, m, .{ .fuel = 1000, .depth = 4 });
    const want = try (try vm.call(
        k,
        &.{ .{ .word = args[0] }, .{ .word = args[1] }, .{ .word = args[2] }, .{ .word = args[3] } },
    )).bits();
    const got = run(args[0], args[1], args[2], args[3]);
    if (want == got) return;
    std.debug.print("function {d} of {any}: {d} instead of {d}\n", .{ k, args, got, want });
    return error.WrongCondition;
}

test "joined comparisons: every pair of conditions in every use says what the interpreter says" {
    var m: ssa.Module = .{};
    defer m.deinit(t.allocator);
    for (compares) |one| {
        for (compares) |two| {
            for ([_]Op{ .bit_and, .bit_or }) |both| {
                for (enums.values(Use)) |use| {
                    var b = try start();
                    defer b.deinit();
                    const x = try b.cmp(one, try b.param(0), try b.param(1));
                    const y = try b.cmp(two, try b.param(2), try b.param(3));
                    try finish(&b, if (both == .bit_and) try b.bitAnd(x, y) else try b.bitOr(x, y), use);
                    try add(&m, &b);
                }
            }
        }
    }
    var image = try aarch64.compileModule(t.allocator, &m, .native, .native());
    defer image.deinit(t.allocator);
    for (0..m.functions.items.len) |k| try t.expectEqual(1, count(&image, k));
    if (!jit.arm_host) return error.SkipZigTest;
    var arena = try jit.JitArena.load(t.allocator, &image);
    defer arena.deinit();
    for (0..m.functions.items.len) |k| {
        const run = try arena.getFn(Fn, @intCast(k));
        for (sides) |l| for (sides) |r| try same(&m, run, @intCast(k), .{ l[0], l[1], r[0], r[1] });
    }
}

const Tree = struct {
    b: *ssa.SsaBuilder,
    r: std.Random,

    /// A comparison of two parameters, or of one with a constant about the limits of both fields, on either side.
    fn leaf(tree: Tree) !u32 {
        const op = compares[tree.r.uintLessThan(usize, compares.len)];
        const x = try tree.b.param(tree.r.uintLessThan(u8, 4));
        const constants = [_]u64{ 0, 1, 7, 31, 32, 4095, 4096, max, top };
        const y = if (tree.r.boolean())
            try tree.b.param(tree.r.uintLessThan(u8, 4))
        else
            try tree.b.constU64(constants[tree.r.uintLessThan(usize, constants.len)]);
        return if (tree.r.boolean()) tree.b.cmp(op, x, y) else tree.b.cmp(op, y, x);
    }

    fn make(tree: Tree, leaves: u32) anyerror!u32 {
        if (leaves == 1) return tree.leaf();
        const left = 1 + tree.r.uintLessThan(u32, leaves - 1);
        const l = try tree.make(left);
        const r = try tree.make(leaves - left);
        return if (tree.r.boolean()) tree.b.bitAnd(l, r) else tree.b.bitOr(l, r);
    }
};

test "joined comparisons: random trees say what the interpreter says" {
    var prng = std.Random.DefaultPrng.init(0x6a6f696e);
    const r = prng.random();
    var m: ssa.Module = .{};
    defer m.deinit(t.allocator);
    for (0..1500) |k| {
        var b = try start();
        defer b.deinit();
        // Five are one more than a sequence holds.
        try finish(
            &b,
            try (Tree{ .b = &b, .r = r }).make(2 + r.uintLessThan(u32, joined.most)),
            @fromBackingInt(@intCast(k % enums.values(Use).len)),
        );
        try add(&m, &b);
    }
    var image = try aarch64.compileModule(t.allocator, &m, .native, .native());
    defer image.deinit(t.allocator);
    var seen: [joined.most + 1]usize = @splat(0);
    for (0..m.functions.items.len) |k| seen[@min(count(&image, k), joined.most)] += 1;
    // Sequences of every length are there.
    for (seen[1..joined.most]) |n| try t.expect(n > 50);
    if (!jit.arm_host) return error.SkipZigTest;
    var arena = try jit.JitArena.load(t.allocator, &image);
    defer arena.deinit();
    const edges = [_]u64{ 0, 1, 7, 31, 32, 33, 4095, 4096, top - 1, top, max - 1, max };
    for (0..m.functions.items.len) |k| {
        const run = try arena.getFn(Fn, @intCast(k));
        for (0..200) |_| {
            var args: [4]u64 = undefined;
            for (&args) |*v| v.* = edges[r.uintLessThan(usize, edges.len)];
            try same(&m, run, @intCast(k), args);
        }
    }
}

/// How many words of function `k` make a truth value out of flags: `cset`.
fn values(image: *const aarch64.CompiledModule, k: usize) usize {
    const from = image.fn_byte_offsets.items[k] / 4;
    const to = if (k + 1 < image.fn_byte_offsets.items.len)
        image.fn_byte_offsets.items[k + 1] / 4
    else
        image.code_words;
    var n: usize = 0;
    for (image.words.items[from..to]) |w| n += @intFromBool(w & 0xFFFF_0FE0 == 0x9A9F_07E0);
    return n;
}

test "shared comparisons: several selects and a branch ask one compare, whatever stands between them" {
    const Between = enum { nothing, sum, comparison, borrow, call };
    var m: ssa.Module = .{};
    defer m.deinit(t.allocator);
    for (enums.values(Between)) |between| {
        for (compares) |op| {
            for ([_]bool{ false, true }) |branches| {
                for ([_]bool{ false, true }) |constant| {
                    var b = try start();
                    defer b.deinit();
                    const p = [4]u32{ try b.param(0), try b.param(1), try b.param(2), try b.param(3) };
                    const c = try b.cmp(op, p[0], if (constant) try b.constU64(7) else p[1]);
                    const one = try b.select(.u64, c, p[2], p[3]);
                    const mixed = switch (between) {
                        .nothing => one,
                        .sum => try b.add(one, try b.bitXor(p[2], p[1])),
                        .comparison => try b.select(.u64, try b.cmp(.cmp_ult, p[2], p[3]), one, p[0]),
                        .borrow => try b.add(one, try b.subsB(p[2], p[3])),
                        .call => try b.call(0, .u64, &.{ p[0], one, p[2], p[3] }),
                    };
                    const two = try b.select(.u64, c, mixed, p[1]);
                    const three = try b.select(.u64, c, p[3], try b.add(two, one));
                    const sum = try b.bitXor(try b.add(one, two), three);
                    if (branches) {
                        const yes = try b.createBlock();
                        const no = try b.createBlock();
                        try b.branch(c, yes, no);
                        for ([_]u32{ yes, no }, [_]u64{ 1, 2 }) |block, k| {
                            b.switchToBlock(block);
                            try b.sealBlock(block);
                            try b.ret(try b.add(sum, try b.constU64(k)));
                        }
                    } else try b.ret(sum);
                    // The first function calls nobody, so the others can call it.
                    try add(&m, &b);
                }
            }
        }
    }
    var image = try aarch64.compileModule(t.allocator, &m, .native, .native());
    defer image.deinit(t.allocator);
    const each = m.functions.items.len / enums.values(Between).len;
    // A call takes the operands away, and only then a register holds the answer.
    for (0..each * @backingInt(Between.borrow)) |k| try t.expectEqual(0, values(&image, k));
    if (!jit.arm_host) return error.SkipZigTest;
    var arena = try jit.JitArena.load(t.allocator, &image);
    defer arena.deinit();
    for (0..m.functions.items.len) |k| {
        const run = try arena.getFn(Fn, @intCast(k));
        for (sides) |l| for (sides) |r| try same(&m, run, @intCast(k), .{ l[0], l[1], r[0], r[1] });
    }
}

test "shared comparisons: random straight code with many readers of few conditions" {
    var prng = std.Random.DefaultPrng.init(0x666c6167);
    const r = prng.random();
    var m: ssa.Module = .{};
    defer m.deinit(t.allocator);
    for (0..1500) |_| {
        var b = try start();
        defer b.deinit();
        var words: [48]u32 = undefined;
        for (words[0..4], 0..) |*w, k| w.* = try b.param(@intCast(k));
        var n: usize = 4;
        var asked: [4]u32 = undefined;
        for (&asked) |*c| {
            c.* = try b.cmp(
                compares[r.uintLessThan(usize, compares.len)],
                words[r.uintLessThan(usize, 4)],
                words[r.uintLessThan(usize, 4)],
            );
        }
        while (n < 4 + r.uintLessThan(usize, 40)) : (n += 1) {
            const x = words[n - 1 - r.uintLessThan(usize, @min(n, 6))];
            const y = words[r.uintLessThan(usize, n)];
            const c = &asked[r.uintLessThan(usize, asked.len)];
            words[n] = switch (r.uintLessThan(u8, 12)) {
                0...6 => try b.select(.u64, c.*, x, y),
                7 => try b.add(x, y),
                8 => try b.shl(x, try b.constU64(1 + r.uintLessThan(u64, 60))),
                9 => try b.subsB(x, y),
                10 => try b.mul(x, y),
                else => blk: {
                    const d = try b.cmp(compares[r.uintLessThan(usize, compares.len)], x, y);
                    c.* = if (r.boolean()) d else if (r.boolean()) try b.bitAnd(c.*, d) else try b.bitOr(c.*, d);
                    break :blk x;
                },
            };
        }
        var sum = words[n - 1];
        for (words[4..n]) |w| sum = try b.add(try b.mul(sum, try b.constU64(3)), w);
        try b.ret(sum);
        try add(&m, &b);
    }
    var image = try aarch64.compileModule(t.allocator, &m, .native, .native());
    defer image.deinit(t.allocator);
    if (!jit.arm_host) return error.SkipZigTest;
    var arena = try jit.JitArena.load(t.allocator, &image);
    defer arena.deinit();
    for (0..m.functions.items.len) |k| {
        const run = try arena.getFn(Fn, @intCast(k));
        for (0..60) |_| {
            const l = sides[r.uintLessThan(usize, sides.len)];
            const q = sides[r.uintLessThan(usize, sides.len)];
            try same(&m, run, @intCast(k), .{ l[0], l[1], q[0], q[1] });
        }
    }
}

test "shared comparisons: selects ask the carry of a sum and the borrow of a difference" {
    const Form = enum { adds_c, subs_b, wraps };
    var m: ssa.Module = .{};
    defer m.deinit(t.allocator);
    for (enums.values(Form)) |form| {
        for ([_]bool{ false, true }) |constant| {
            for ([_]bool{ false, true }) |twice| {
                var b = try start();
                defer b.deinit();
                const p = [4]u32{ try b.param(0), try b.param(1), try b.param(2), try b.param(3) };
                const y = if (constant) try b.constU64(7) else p[1];
                const sum = if (form == .subs_b) try b.sub(p[0], y) else try b.add(p[0], y);
                const carry = switch (form) {
                    .adds_c => try b.addsC(p[0], y),
                    .subs_b => try b.subsB(p[0], y),
                    .wraps => try b.cmp(.cmp_ult, sum, p[0]),
                };
                const one = try b.select(.u64, carry, p[2], sum);
                try b.ret(if (twice) try b.add(one, try b.select(.u64, carry, try b.constU64(0), p[3])) else one);
                try add(&m, &b);
            }
        }
    }
    var image = try aarch64.compileModule(t.allocator, &m, .native, .native());
    defer image.deinit(t.allocator);
    // `adc rd, xzr, xzr` and a compare are what this is without.
    for (0..m.functions.items.len) |k| {
        try t.expectEqual(0, values(&image, k));
        const from = image.fn_byte_offsets.items[k] / 4;
        for (image.words.items[from..][0..4]) |w| {
            try t.expect(w & 0xFFFF_FFE0 != 0x9A1F_03E0 and w & 0xFFC0_001F != 0xF100_001F);
        }
    }
    if (!jit.arm_host) return error.SkipZigTest;
    var arena = try jit.JitArena.load(t.allocator, &image);
    defer arena.deinit();
    for (0..m.functions.items.len) |k| {
        const run = try arena.getFn(Fn, @intCast(k));
        for (sides) |l| for (sides) |r| try same(&m, run, @intCast(k), .{ l[0], l[1], r[0], r[1] });
    }
}

test "joined comparisons: a sequence that asks whether a sum wrapped takes the place of its carry" {
    var m: ssa.Module = .{};
    defer m.deinit(t.allocator);
    for ([_]Op{ .bit_and, .bit_or }) |both| {
        for (enums.values(Use)) |use| {
            for ([_]bool{ false, true }) |difference| {
                for (0..3) |form| {
                    var b = try start();
                    defer b.deinit();
                    const p = [4]u32{ try b.param(0), try b.param(1), try b.param(2), try b.param(3) };
                    // The addend dies with the carry, so the carry gets its register.
                    const x = try b.add(p[0], p[2]);
                    const sum = if (difference) try b.sub(p[1], x) else try b.add(p[1], x);
                    const carry = if (difference) try b.subsB(p[1], x) else try b.cmp(.cmp_ult, sum, x);
                    const other = switch (form) {
                        0 => try b.cmp(.cmp_ult, p[3], sum),
                        1 => try b.cmp(.cmp_ne, sum, p[3]),
                        // A second carry in the same sequence.
                        else => try b.cmp(.cmp_ult, try b.add(p[3], sum), sum),
                    };
                    const all = if (both == .bit_and) try b.bitAnd(carry, other) else try b.bitOr(carry, other);
                    if (use == .stored) {
                        // Everything is written out, so a register that was written over shows.
                        const said = try b.reinterpret(all, .u64);
                        const mixed = try b.add(try b.mul(sum, try b.constU64(31)), said);
                        try b.ret(try b.bitXor(mixed, try b.mul(p[3], try b.constU64(17))));
                    } else try finish(&b, all, use);
                    try add(&m, &b);
                }
            }
        }
    }
    var image = try aarch64.compileModule(t.allocator, &m, .native, .native());
    defer image.deinit(t.allocator);
    if (!jit.arm_host) return error.SkipZigTest;
    var arena = try jit.JitArena.load(t.allocator, &image);
    defer arena.deinit();
    for (0..m.functions.items.len) |k| {
        const run = try arena.getFn(Fn, @intCast(k));
        for (sides) |l| for (sides) |r| try same(&m, run, @intCast(k), .{ l[0], l[1], r[0], r[1] });
    }
}

test "shared comparisons: a select computes one of its values, whichever that is and wherever the condition comes from" {
    const Form = enum { more, more_swapped, less_ones, negated, inverse, inverse_swapped, from_ones };
    const From = enum { compared, joined, kept, value };
    var m: ssa.Module = .{};
    defer m.deinit(t.allocator);
    for (compares) |op| {
        for (enums.values(Form)) |form| {
            for (enums.values(From)) |from| {
                for ([_]bool{ false, true }) |first| {
                    var b = try start();
                    defer b.deinit();
                    const p = [4]u32{ try b.param(0), try b.param(1), try b.param(2), try b.param(3) };
                    const c = switch (from) {
                        .joined => try b.bitOr(try b.cmp(op, p[0], p[1]), try b.cmp(.cmp_ult, p[1], p[3])),
                        else => try b.cmp(op, p[0], p[1]),
                    };
                    // The truth value in a register: two others read it.
                    if (from == .value) try b.store64(try b.stackAlloc(8, 8), try b.reinterpret(c, .u64), 0);
                    const other = if (from == .kept) try b.select(.u64, c, p[1], p[3]) else p[3];
                    const ones = try b.constU64(max);
                    const x = switch (form) {
                        .more => try b.add(p[2], try b.constU64(1)),
                        .more_swapped => try b.add(try b.constU64(1), p[2]),
                        .less_ones => try b.sub(p[2], ones),
                        .negated => try b.sub(try b.constU64(0), p[2]),
                        .inverse => try b.bitXor(p[2], ones),
                        .inverse_swapped => try b.bitXor(ones, p[2]),
                        .from_ones => try b.sub(ones, p[2]),
                    };
                    // What it is made from is still needed behind it.
                    try b.ret(try b.bitXor(
                        if (first) try b.select(.u64, c, x, other) else try b.select(.u64, c, other, x),
                        try b.lsr(p[2], try b.constU64(1)),
                    ));
                    try add(&m, &b);
                }
            }
        }
    }
    var image = try aarch64.compileModule(t.allocator, &m, .native, .native());
    defer image.deinit(t.allocator);
    for (0..m.functions.items.len) |k| {
        const from = image.fn_byte_offsets.items[k] / 4;
        const to = if (k + 1 < m.functions.items.len) image.fn_byte_offsets.items[k + 1] / 4 else image.code_words;
        var n: usize = 0;
        for (image.words.items[from..to]) |w| {
            // Any of the three, but no truth value, which reads the zero register twice.
            n += @intFromBool(w & 0x3FE0_0800 == 0x1A80_0000 and
                w & 0x4000_0400 != 0 and
                w & 0x001F_03E0 != 0x001F_03E0);
        }
        try t.expectEqual(1, n);
    }
    if (!jit.arm_host) return error.SkipZigTest;
    var arena = try jit.JitArena.load(t.allocator, &image);
    defer arena.deinit();
    for (0..m.functions.items.len) |k| {
        const run = try arena.getFn(Fn, @intCast(k));
        for (sides) |l| {
            for ([_][2]u64{ .{ 5, 9 }, .{ max, 0 }, .{ top, max }, .{ 0, 7 } }) |r| {
                try same(&m, run, @intCast(k), .{ l[0], l[1], r[0], r[1] });
            }
        }
    }
}
