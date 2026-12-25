//! Operands that one instruction changes on its way in, and constants that one instruction puts into every lane.
const std = @import("std");
const ssa = @import("../../../ir/ssa/mod.zig");
const aarch64 = @import("../../aarch64.zig");
const enc = @import("../enc.zig");
const jit = @import("../../jit.zig");
const t = std.testing;
const debug = std.debug;

const max = std.math.maxInt(u64);
const Form = enum { bic, orn, eon, minus, minus_address, sbfx, ubfx };

/// Whether `w` is the instruction that `form` stands for.
fn is(w: u32, form: Form) bool {
    return switch (form) {
        .bic => w & 0xFFE0_FC00 == 0x8A20_0000,
        .orn => w & 0xFFE0_FC00 == 0xAA20_0000,
        .eon => w & 0xFFE0_FC00 == 0xCA20_0000,
        .minus, .minus_address => w & 0xFFE0_FC00 == 0xCB00_0000 and w >> 5 & 31 != 31,
        .sbfx => w & 0xFFC0_0000 == 0x9340_0000,
        .ubfx => w & 0xFFC0_0000 == 0xD340_0000,
    };
}

const Case = struct { form: Form, first: bool = false, up: u6 = 0, down: u6 = 0, mask: u64 = 0 };

fn body(b: *ssa.SsaBuilder, c: Case) !u32 {
    const x = try b.param(0);
    const y = try b.param(1);
    switch (c.form) {
        .bic, .orn, .eon => {
            const not = try b.bitXor(y, try b.constU64(max));
            const l, const r = if (c.first) .{ not, x } else .{ x, not };
            return b.binop(switch (c.form) {
                .bic => .bit_and,
                .orn => .bit_or,
                else => .bit_xor,
            }, .u64, l, r);
        },
        .minus => {
            const less = try b.sub(try b.constU64(0), y);
            return if (c.first) b.add(less, x) else b.add(x, less);
        },
        .minus_address => return b.reinterpret(
            try b.gep(try b.reinterpret(x, .ptr), try b.sub(try b.constU64(0), y), 1),
            .u64,
        ),
        .sbfx => return b.asr(try b.shl(x, try b.constU64(c.up)), try b.constU64(c.down)),
        .ubfx => return b.shl(try b.bitAnd(x, try b.constU64(c.mask)), try b.constU64(c.up)),
    }
}

test "an inverse, a negative or a field that one instruction reads is a part of it" {
    var cases: std.ArrayList(Case) = .empty;
    defer cases.deinit(t.allocator);
    for ([_]Form{ .bic, .orn, .eon, .minus }) |form| {
        for ([_]bool{ false, true }) |first| try cases.append(t.allocator, .{ .form = form, .first = first });
    }
    try cases.append(t.allocator, .{ .form = .minus_address });
    const shifts = [_]u6{ 1, 7, 31, 32, 56, 63 };
    for (shifts) |up| for (shifts) |down| try cases.append(t.allocator, .{ .form = .sbfx, .up = up, .down = down });
    // Fields that end below, at and beyond the end of the word.
    for (shifts) |up| {
        for ([_]u64{ 1, 0xff, 0xffff_ffff, max >> 1 }) |mask| {
            try cases.append(t.allocator, .{ .form = .ubfx, .up = up, .mask = mask });
        }
    }

    var m: ssa.Module = .{};
    defer m.deinit(t.allocator);
    for (cases.items) |c| {
        var b = try ssa.SsaBuilder.init(t.allocator, "operand", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        try b.ret(try body(&b, c));
        var f = try b.finish();
        errdefer f.deinit(t.allocator);
        _ = try m.addFunction(t.allocator, f);
    }
    var image = try aarch64.compileModule(t.allocator, &m, .native, .native());
    defer image.deinit(t.allocator);
    for (cases.items, 0..) |c, k| {
        const from = image.fn_byte_offsets.items[k] / 4;
        const to = if (k + 1 < image.fn_byte_offsets.items.len)
            image.fn_byte_offsets.items[k + 1] / 4
        else
            image.code_words;
        var n: usize = 0;
        for (image.words.items[from..to]) |w| n += @intFromBool(is(w, c.form));
        t.expectEqual(1, n) catch |err| {
            debug.print("{any}: {any}\n", .{ c, image.words.items[from..to] });
            return err;
        };
    }
    if (!jit.arm_host) return error.SkipZigTest;
    var arena = try jit.JitArena.load(t.allocator, &image);
    defer arena.deinit();
    const values = [_]u64{
        0,                     1,                     0x7f,        0x80,
        0xff,                  0x8000,                0x7fff_ffff, 0x8000_0000,
        0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, 1 << 63,     max,
    };
    for (cases.items, 0..) |c, k| {
        const run = try arena.getFn(*const fn (u64, u64) callconv(.c) u64, @intCast(k));
        for (values) |x| {
            for (values) |y| {
                const want = switch (c.form) {
                    .bic => if (c.first) ~y & x else x & ~y,
                    .orn => x | ~y,
                    .eon => x ^ ~y,
                    .minus, .minus_address => x -% y,
                    .sbfx => @as(u64, @bitCast(@as(i64, @bitCast(x << c.up)) >> c.down)),
                    .ubfx => (x & c.mask) << c.up,
                };
                t.expectEqual(want, run(x, y)) catch |err| {
                    debug.print("{any} of {x} and {x}\n", .{ c, x, y });
                    return err;
                };
            }
        }
    }
}

/// What MOVI or MVNI with 16 lanes of the word `w` puts into 8 bytes, from the manual's table of `cmode`.
fn lanes(w: u32) u64 {
    const byte: u64 = (w >> 16 & 7) << 5 | (w >> 5 & 31);
    const cmode = w >> 12 & 15;
    const inverted = w >> 29 & 1 == 1;
    if (cmode == 14) {
        if (!inverted) return byte * 0x0101_0101_0101_0101;
        var out: u64 = 0;
        for (0..8) |i| {
            if (byte >> @intCast(i) & 1 == 1) {
                out |= @as(u64, 0xff) << @intCast(8 * i);
            }
        }
        return out;
    }
    const by: u6 = @intCast(8 * (cmode >> 1 & 3));
    const out = if (cmode & 8 == 0)
        (byte << by) * 0x0000_0001_0000_0001
    else
        (byte << (by & 8)) * 0x0001_0001_0001_0001;
    return if (inverted) ~out else out;
}

test "one instruction makes a constant of every shape that it has, and no other" {
    const shapes = [_]struct { u64, u7, bool }{
        .{ 0, 1, true },                .{ 0x5b, 1, true },                  .{ 0x1_5b, 1, true },
        .{ 0xff, 1, true },             .{ 0x1200, 2, true },                .{ 0x0012, 2, true },
        .{ 0xff12, 2, true },           .{ 0x1234, 2, false },               .{ 0x12, 4, true },
        .{ 0x1200, 4, true },           .{ 0x12_0000, 4, true },             .{ 0x1200_0000, 4, true },
        .{ 0xffff_ff12, 4, true },      .{ 0x12ff_ffff, 4, true },           .{ 0x00ff_00ff, 4, true },
        .{ 0x1212_1212, 4, true },      .{ 0x1234_5678, 4, false },          .{ 0x9e37_79b1, 4, false },
        .{ 0x0012_0012, 4, true },      .{ 0x1200_1200, 4, true },           .{ 0x12_1200, 4, false },
        .{ 0xff00_ff00_00ff, 8, true }, .{ 0x8080_8080_8080_8080, 8, true }, .{ 0x12, 8, false },
        .{ max, 8, true },
    };
    for (shapes) |s| {
        const value, const size, const one = s;
        const word = enc.moviSplat(3, value, size) orelse {
            try t.expect(!one);
            continue;
        };
        try t.expect(one);
        try t.expectEqual(0x0f00_0400, word & 0x9ff8_0c00);
        try t.expectEqual(3, word & 31);
        try t.expectEqual(1, word >> 30 & 1);
        const got = lanes(word);
        for (0..8) |i| {
            try t.expectEqual(
                @as(u8, @truncate(value >> @intCast(8 * (i % size)))),
                @as(u8, @truncate(got >> @intCast(8 * i))),
            );
        }
    }
}

test "a compare takes a constant, its negative, thousands of 4096 and the high end of 32 bits without a register" {
    const compares = [_]ssa.Op{ .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule };
    const Limit = struct { k: u64, half: bool = false, held: bool = false };
    const limits = [_]Limit{
        .{ .k = 4095 },
        .{ .k = 4096 },
        .{ .k = 0xfff000 },
        .{ .k = max },
        .{ .k = 0 -% @as(u64, 4095) },
        .{ .k = 0 -% @as(u64, 4096) },
        .{ .k = 0 -% @as(u64, 0xfff000) },
        .{ .k = 0xffff_ffff, .half = true },
        .{ .k = 0xffff_f001, .half = true },
        .{ .k = 31, .held = true },
        .{ .k = max, .held = true },
        .{ .k = 0 -% @as(u64, 31), .held = true },
        .{ .k = 0xffff_ffe1, .half = true, .held = true },
    };
    var m: ssa.Module = .{};
    defer m.deinit(t.allocator);
    for (limits) |c| {
        for (compares) |op| {
            for ([_]bool{ false, true }) |first| {
                var b = try ssa.SsaBuilder.init(t.allocator, "compare", &.{ .u64, .u64 }, .u64);
                defer b.deinit();
                const entry = try b.createBlock();
                b.switchToBlock(entry);
                try b.sealBlock(entry);
                const whole = try b.param(0);
                const x = if (c.half) try b.bitAnd(whole, try b.constU64(0xffff_ffff)) else whole;
                const k = try b.constU64(c.k);
                const asks = if (first) try b.cmp(op, k, x) else try b.cmp(op, x, k);
                const cond = if (c.held) try b.bitAnd(try b.cmp(.cmp_ult, whole, try b.param(1)), asks) else asks;
                try b.ret(try b.select(.u64, cond, try b.param(1), try b.constU64(max)));
                var f = try b.finish();
                errdefer f.deinit(t.allocator);
                _ = try m.addFunction(t.allocator, f);
            }
        }
    }
    var image = try aarch64.compileModule(t.allocator, &m, .native, .native());
    defer image.deinit(t.allocator);
    // Signed comparisons read the top bit, so the low half cannot answer for them.
    var k: usize = 0;
    for (limits) |c| {
        for (compares) |op| {
            for (0..2) |_| {
                defer k += 1;
                if (c.half and (op == .cmp_lt or op == .cmp_le)) continue;
                const from = image.fn_byte_offsets.items[k] / 4;
                const to = if (k + 1 < image.fn_byte_offsets.items.len)
                    image.fn_byte_offsets.items[k + 1] / 4
                else
                    image.code_words;
                for (image.words.items[from..to]) |w| t.expect(w & 0x1F80_0000 != 0x1280_0000) catch |err| {
                    debug.print("{t} with {x}: {any}\n", .{ op, c.k, image.words.items[from..to] });
                    return err;
                };
            }
        }
    }
    if (!jit.arm_host) return error.SkipZigTest;
    var arena = try jit.JitArena.load(t.allocator, &image);
    defer arena.deinit();
    for (0..m.functions.items.len) |i| {
        const run = try arena.getFn(*const fn (u64, u64) callconv(.c) u64, @intCast(i));
        const near = limits[i / (2 * compares.len)].k;
        for ([_]u64{ 0, 1, 1 << 63, (1 << 63) - 1, max, near -% 1, near, near +% 1, near | 1 << 32, 0 -% near }) |x| {
            for ([_]u64{ 5, max - 1 }) |y| {
                var vm = ssa.Interp.init(t.allocator, &m, .{ .fuel = 1000, .depth = 4 });
                const want = try (try vm.call(@intCast(i), &.{ .{ .word = x }, .{ .word = y } })).bits();
                t.expectEqual(want, run(x, y)) catch |err| {
                    debug.print("{t} with {x} of {x} and {x}\n", .{ compares[i / 2 % compares.len], near, x, y });
                    return err;
                };
            }
        }
    }
}

test "a choice between a value and 1 or all ones needs no register for the constant" {
    var m: ssa.Module = .{};
    defer m.deinit(t.allocator);
    for ([_]u64{ 1, max }) |k| {
        for ([_]bool{ false, true }) |first| {
            var b = try ssa.SsaBuilder.init(t.allocator, "choice", &.{ .u64, .u64 }, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            b.switchToBlock(entry);
            try b.sealBlock(entry);
            const x = try b.param(0);
            const cond = try b.cmp(.cmp_ult, x, try b.param(1));
            const c = try b.constU64(k);
            try b.ret(if (first) try b.select(.u64, cond, c, x) else try b.select(.u64, cond, x, c));
            var f = try b.finish();
            errdefer f.deinit(t.allocator);
            _ = try m.addFunction(t.allocator, f);
        }
    }
    var image = try aarch64.compileModule(t.allocator, &m, .native, .native());
    defer image.deinit(t.allocator);
    for (image.words.items[0..image.code_words]) |w| try t.expect(w & 0x1F80_0000 != 0x1280_0000);
    if (!jit.arm_host) return error.SkipZigTest;
    var arena = try jit.JitArena.load(t.allocator, &image);
    defer arena.deinit();
    for ([_]u64{ 1, 1, max, max }, 0..) |k, i| {
        const run = try arena.getFn(*const fn (u64, u64) callconv(.c) u64, @intCast(i));
        for ([_][2]u64{ .{ 3, 9 }, .{ 9, 3 } }) |x| {
            try t.expectEqual(if ((x[0] < x[1]) == (i % 2 == 1)) k else x[0], run(x[0], x[1]));
        }
    }
}
