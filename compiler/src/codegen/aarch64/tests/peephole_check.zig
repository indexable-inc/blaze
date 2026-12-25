//! What the check of the peephole refuses, and that it follows long programs.
const std = @import("std");
const enc = @import("../../aarch64.zig").enc;
const SP = @import("../../aarch64.zig").SP;
const ph = @import("../peephole.zig");
const proof = @import("../peephole_check.zig");
const Patches = @import("../../regalloc_check.zig").Patches;
const debug = std.debug;
const heap = std.heap;
const testing = std.testing;

/// X0 and everything that a callee keeps.
pub const returned: u64 = 0x7ff8_0001;

pub fn refused(in: proof.Input) !bool {
    var fault: proof.Fault = .{};
    proof.run(testing.allocator, in, &fault) catch |err| return if (err == error.WrongPeephole) true else err;
    return false;
}

/// What the check gets, and the new words in it, which a test can change.
pub const Optimized = struct { in: proof.Input, words: []u32 };

/// `old` and what the peephole makes of it.
pub fn optimized(a: std.mem.Allocator, old: []const u32, patches: ph.Patches) !Optimized {
    const words = try a.dupe(u32, old);
    const cuts = try a.alloc(u32, old.len);
    var filled = patches;
    filled.cuts = cuts;
    const new = words[0..try ph.optimize(a, words, .strict, filled)];
    return .{
        .in = .{ .old = .{ .words = old }, .new = .{ .words = new }, .returned = returned, .cuts = cuts },
        .words = new,
    };
}

/// The cuts of a program that nothing rewrote.
fn identity(comptime n: usize) [n]u32 {
    var out: [n]u32 = undefined;
    for (&out, 0..) |*to, i| to.* = @intCast(i);
    return out;
}

/// Flips that keep the meaning where flags or the new target are dead: a
/// branch's hint, ADD/SUB to ADDS/SUBS, MOV (ORR xzr) to ADDS xzr, and a
/// compare that also writes its difference. Offset zero has a scaled and an
/// unscaled spelling.
pub fn harmless(word: u32, bit: u5) bool {
    if (word >> 24 == 0x54) return bit == 4;
    if (word & 0xFFBFFC00 == 0xF9000000) return bit == 24;
    if (word & 0xFFE0FFE0 == 0xAA0003E0) return bit == 24;
    if (word >> 24 == 0x8B or
        word >> 24 == 0xCB or
        ((word >> 23 == 0x122 or word >> 23 == 0x1A2) and word & 31 != 31))
    {
        return bit == 29;
    }
    return word & 0x9F00001F == 0x9100001F and word >> 29 & 1 == 1 and bit < 5 or
        word & 0xFF80001F == 0xF200001F and bit < 5 or word & 0xFF20001F == 0xEB00001F and bit < 5;
}

const Rewrite = struct {
    name: []const u8,
    old: []const u32,
    live: u64 = returned,
    last_use: []const u32 = &.{},
    same: u32 = 0,
};
const rewrites = [_]Rewrite{
    .{
        .name = "vector reload",
        .old = &.{ enc.ldrQ(0, SP, 5), enc.eor16B(16, 16, 0), enc.ldrQ(0, SP, 5), enc.orr16B(17, 17, 0), enc.RET },
        .live = returned | 0x3_0001 << 32,
    },
    .{
        .name = "double load",
        .old = &.{ enc.ldr64Imm(9, 1, 4), enc.fmovGprToD(3, 9), enc.RET },
        .live = returned | 1 << 35,
    },
    .{ .name = "double store", .old = &.{ enc.fmovDToGpr(9, 3), enc.str64Imm(9, 1, 4), enc.RET } },
    .{ .name = "madd", .old = &.{ enc.mulReg(9, 1, 2), enc.addReg(0, 3, 9), enc.RET } },
    .{ .name = "msub", .old = &.{ enc.mulReg(9, 1, 2), enc.subReg(0, 3, 9), enc.RET } },
    .{ .name = "add shifted", .old = &.{ enc.lslImm(9, 2, 5), enc.addReg(0, 1, 9), enc.RET } },
    .{ .name = "sub shifted", .old = &.{ enc.lslImm(9, 2, 5), enc.subReg(0, 1, 9), enc.RET } },
    .{ .name = "ldp", .old = &.{ enc.ldr64Imm(0, 2, 6), enc.ldr64Imm(1, 2, 7), enc.RET }, .live = returned | 2 },
    .{ .name = "stp", .old = &.{ enc.str64Imm(0, 2, 6), enc.str64Imm(1, 2, 7), enc.RET } },
    .{
        .name = "ldp across copy",
        .old = &.{ enc.ldr64Imm(0, 2, 6), enc.movReg(3, 0), enc.ldr64Imm(1, 2, 7), enc.RET },
        .live = returned | 10,
    },
    .{
        .name = "stp across copy",
        .old = &.{ enc.str64Imm(0, 2, 6), enc.movReg(0, 1), enc.str64Imm(0, 2, 7), enc.RET },
    },
    .{
        .name = "ldp of halves, upper first",
        .old = &.{ enc.ldr32Imm(0, 2, 7), enc.ldr32Imm(1, 2, 6), enc.RET },
        .live = returned | 2,
    },
    .{ .name = "stp of halves, upper first", .old = &.{ enc.str32Imm(0, 2, 7), enc.str32Imm(1, 2, 6), enc.RET } },
    .{
        .name = "ldp over loads and a sum",
        .old = &.{
            enc.ldr64Imm(3, 2, 6), enc.ldr64Imm(4, 5, 1), enc.addReg(4, 4, 3), enc.ldrbImm(6, 2, 3),
            enc.ldr64Imm(1, 2, 7), enc.RET,
        },
        .live = returned | 0x5a,
    },
    .{
        .name = "stp of three neighbours, upper first",
        .old = &.{ enc.str64Imm(0, 2, 2), enc.str64Imm(1, 2, 1), enc.str64Imm(3, 2, 0), enc.RET },
    },
    .{
        .name = "stp next to a store that overlaps another",
        .old = &.{
            enc.str64Imm(0, 2, 3), enc.str32Imm(1, 2, 7), enc.str64Imm(3, 2, 1), enc.str64Imm(4, 2, 0),
            enc.RET,
        },
    },
    .{
        .name = "ldp of vectors over a sum of them",
        .old = &.{ enc.ldrQ(1, 2, 7), enc.orr16B(16, 16, 1), enc.ldrQ(0, 2, 8), enc.RET },
        .live = returned | 0x1_0003 << 32,
    },
    .{
        .name = "stp of vectors, upper first",
        .old = &.{ enc.strQ(1, 2, 8), enc.strQ(0, 2, 7), enc.RET },
        .live = returned,
    },
    .{
        .name = "stp over a product",
        .old = &.{ enc.str32Imm(0, 2, 6), enc.mulReg(1, 3, 4), enc.str32Imm(1, 2, 7), enc.RET },
        .live = returned | 2,
    },
    .{ .name = "forward", .old = &.{ enc.str64Imm(1, SP, 1), enc.ldr64Imm(0, SP, 1), enc.RET } },
    .{
        .name = "cbz",
        .old = &.{ enc.cmpImm(3, 0), enc.bCond(.eq, 3), enc.movReg(0, 1), enc.RET, enc.movReg(0, 2), enc.RET },
    },
    .{
        .name = "csel",
        .old = &.{ enc.cmpImm(3, 7), enc.bCond(.cc, 3), enc.movReg(0, 1), enc.b(2), enc.movReg(0, 2), enc.RET },
    },
    .{
        .name = "cset",
        .old = &.{ enc.cmpImm(3, 7), enc.bCond(.cc, 3), enc.movz(0, 0, 0), enc.b(2), enc.movz(0, 1, 0), enc.RET },
    },
    .{
        .name = "back edge",
        .old = &.{ enc.cbz(0, 4), enc.subImm(0, 0, 1, false), enc.movReg(1, 1), enc.b(-3), enc.RET },
    },
    .{
        .name = "add overflow branch",
        .old = &.{ enc.addReg(0, 1, 2), enc.cmpReg(0, 1), enc.bCond(.cc, 2), enc.RET, enc.brk(1) },
    },
    .{
        .name = "add imm overflow branch",
        .old = &.{ enc.addImm(0, 1, 7, false), enc.cmpReg(0, 1), enc.bCond(.cc, 2), enc.RET, enc.brk(1) },
    },
    .{
        .name = "add imm overflow self",
        .old = &.{ enc.addImm(0, 0, 7, false), enc.cmpImm(0, 7), enc.bCond(.cc, 2), enc.RET, enc.brk(1) },
    },
    .{
        .name = "add overflow cset",
        .live = returned | 1 << 9,
        .old = &.{ enc.addReg(9, 1, 2), enc.cmpReg(9, 2), enc.cset(0, .cc), enc.RET },
    },
    .{
        .name = "sub compare",
        .live = returned | 1 << 9,
        .old = &.{ enc.subReg(9, 1, 2), enc.cmpReg(1, 2), enc.cset(0, .cc), enc.RET },
    },
    .{
        .name = "sub imm compare",
        .live = returned | 1 << 9,
        .old = &.{ enc.subImm(9, 1, 5, false), enc.cmpImm(1, 5), enc.cset(0, .cc), enc.RET },
    },
    .{
        .name = "add32",
        .old = &.{ enc.addReg(9, 1, 2), enc.andImm(0, 9, enc.LogicalImm64.lowMask(0xffff_ffff).?), enc.RET },
    },
    .{
        .name = "sub32",
        .old = &.{ enc.subReg(0, 1, 2), enc.andImm(0, 0, enc.LogicalImm64.lowMask(0xffff_ffff).?), enc.RET },
    },
    .{
        .name = "add32 imm",
        .old = &.{ enc.addImm(0, 1, 13, false), enc.andImm(0, 0, enc.LogicalImm64.lowMask(0xffff_ffff).?), enc.RET },
    },
    .{
        .name = "mul32",
        .old = &.{ enc.mulReg(0, 1, 2), enc.andImm(0, 0, enc.LogicalImm64.lowMask(0xffff_ffff).?), enc.RET },
    },
    .{
        .name = "madd32",
        .old = &.{
            enc.mulReg(9, 1, 2),
            enc.addReg(9, 3, 9),
            enc.andImm(0, 9, enc.LogicalImm64.lowMask(0xffff_ffff).?),
            enc.RET,
        },
    },
    .{ .name = "ldrsb", .old = &.{ enc.ldrbImm(9, 1, 3), enc.sbfx(0, 9, .{ .first = 0, .last = 7 }), enc.RET } },
    .{ .name = "ldursh", .old = &.{ 0x785f_e020, enc.sbfx(0, 0, .{ .first = 0, .last = 15 }), enc.RET } },
    .{
        .name = "ldrsw with a register",
        .old = &.{ enc.ldrWRegShift(9, 1, 2, true), enc.sbfx(0, 9, .{ .first = 0, .last = 31 }), enc.RET },
    },
    // AND; CBZ; ADD shifted; ADD; MOV; B; LSR; MOV in a counted loop.
    // Where word 3 counts, word 2 has just made both of its sources equal.
    .{ .name = "shifted diamond", .live = returned | 3 << 9, .same = 0x9100_054b, .old = &.{
        0x9240_0009,                 enc.cbz(9, 5),     enc.addRegLsl(10, 0, 0, 1),
        enc.addImm(9, 10, 1, false), enc.movReg(11, 9), enc.b(3),
        enc.lsrImm(9, 0, 1),         enc.movReg(11, 9), enc.movReg(0, 11),
        enc.movz(9, 1, 0),           enc.cmpImm(0, 7),  enc.cset(0, .eq),
        enc.RET,
    } },
    // Two uses of one literal, another, and two words, which stay.
    .{ .name = "literals", .live = returned | 7 << 9, .old = &.{
        enc.movz(9, 0x3030, 0), enc.movk(9, 0x3a30, 1), enc.movk(9, 0x303a, 2), enc.movk(9, 0x2d30, 3),
        enc.cbz(0, 6),          enc.movz(10, 1, 0),     enc.movk(10, 2, 2),     enc.movk(10, 3, 3),
        enc.movz(11, 5, 0),     enc.movk(11, 6, 1),     enc.movz(0, 0x3030, 0), enc.movk(0, 0x3a30, 1),
        enc.movk(0, 0x303a, 2), enc.movk(0, 0x2d30, 3), enc.RET,
    } },
    .{ .name = "entry into a constant", .live = returned | 1 << 9, .old = &.{
        enc.movz(9, 1, 0),  enc.movk(9, 2, 1), enc.movk(9, 3, 2), enc.movk(9, 4, 3), enc.subsImm(0, 0, 1),
        enc.bCond(.ne, -2), enc.movReg(1, 1),  enc.RET,
    } },
    .{ .name = "carry branch", .last_use = &.{1}, .old = &.{
        enc.addsReg(1, 1, 2),       enc.adcReg(9, 31, 31), enc.cbnz(9, 3), enc.addImm(1, 1, 1, false),
        enc.addImm(1, 1, 4, false), enc.movReg(0, 1),      enc.RET,
    } },
    .{ .name = "bit branch", .last_use = &.{0}, .old = &.{
        enc.andImm(9, 1, enc.encodeLogicalImm64(1 << 31).?),
        enc.cbnz(9, 3),
        enc.addImm(2, 2, 1, false),
        enc.addImm(2, 2, 4, false),
        enc.movReg(0, 2),
        enc.RET,
    } },
    // The retry loop of a 16-byte compare and swap, whose branch tests what its store of two registers answered.
    .{ .name = "exclusive pair", .live = returned | 3 << 6, .old = &.{
        enc.ldaxp(6, 7, 1),      enc.cmpReg(6, 2),       enc.ccmpReg(7, 3, .eq, 0), enc.csel(9, 4, 6, .eq),
        enc.csel(10, 5, 7, .eq), enc.stlxp(8, 9, 10, 1), enc.cbnzW(8, -6),          enc.mulReg(9, 1, 2),
        enc.addReg(0, 3, 9),     enc.RET,
    } },
};

test "peephole every rewrite is proved and every flipped bit in its words is refused" {
    const a = testing.allocator;
    var flips: usize = 0;
    var missed: usize = 0;
    for (rewrites) |r| {
        errdefer debug.print("rewrite {s}\n", .{r.name});
        var arena = heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const made = try optimized(arena.allocator(), r.old, .{ .last_use = r.last_use });
        const words = made.words;
        var in = made.in;
        in.returned = r.live;
        try testing.expect(!std.mem.eql(u32, r.old, words));
        try proof.prove(a, in);
        for (words, 0..) |word, k| {
            for (0..32) |bit| {
                words[k] = word ^ @as(u32, 1) << @intCast(bit);
                defer words[k] = word;
                flips += 1;
                if (!harmless(word, @intCast(bit)) and words[k] != r.same and !try refused(in)) {
                    debug.print("{s}: word {d} 0x{x} passed as 0x{x}\n", .{ r.name, k, word, words[k] });
                    missed += 1;
                }
            }
        }
    }
    try testing.expectEqual(0, missed);
    try testing.expect(flips > 1000);
}

test "peephole check divides a long block before or after a rewrite, never inside of it" {
    // Whatever word of a rewrite stands where a path should end, the proof holds and a wrong last word is found. Behind
    // a branch in it a path starts anyway.
    for (rewrites) |r| {
        for (0..r.old.len) |back| {
            errdefer debug.print("rewrite {s}, {d} words back\n", .{ r.name, back });
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const before = proof.path_words - back;
            const old = try a.alloc(u32, before + r.old.len);
            @memset(old, enc.NOP);
            @memcpy(old[before..], r.old);
            const last_use = try a.dupe(u32, r.last_use);
            for (last_use) |*at| at.* += @intCast(before);
            const made = try optimized(a, old, .{ .last_use = last_use });
            var in = made.in;
            in.returned = r.live;
            try proof.prove(a, in);
            made.words[made.words.len - 1] = enc.brk(77);
            try testing.expect(try refused(in));
        }
    }
}

test "peephole check refuses each unproved side condition" {
    const x = enc.addReg(0, 0, 9);
    const mul = enc.mulReg(9, 1, 2);
    const Case = struct {
        name: []const u8,
        old: []const u32,
        new: []const u32,
        cuts: []const u32,
        calls: []const proof.Call = &.{},
    };
    const none = ph.NONE;
    for ([_]Case{
        .{
            .name = "temporary read again",
            .old = &.{ mul, x, enc.addReg(0, 0, 9), enc.RET },
            .new = &.{ enc.maddReg(0, 1, 2, 0), enc.addReg(0, 0, 9), enc.RET },
            .cuts = &.{ 0, 0, 1, 2 },
        },
        .{
            .name = "temporary read in the next block",
            .old = &.{ mul, x, enc.cbz(3, 2), enc.movReg(0, 9), enc.RET },
            .new = &.{ enc.maddReg(0, 1, 2, 0), enc.cbz(3, 2), enc.movReg(0, 9), enc.RET },
            .cuts = &.{ 0, 0, 1, 2, 3 },
        },
        .{
            .name = "temporary is an argument",
            .old = &.{ mul, x, enc.blr(16), enc.RET },
            .new = &.{ enc.maddReg(0, 1, 2, 0), enc.blr(16), enc.RET },
            .cuts = &.{ 0, 0, 1, 2 },
            .calls = &.{.{ .pos = 2, .reads = 1 << 9, .lost = 0x7ffff }},
        },
        .{
            .name = "temporary survives the call",
            .old = &.{ mul, x, enc.blr(16), enc.movReg(0, 9), enc.RET },
            .new = &.{ enc.maddReg(0, 1, 2, 0), enc.blr(16), enc.movReg(0, 9), enc.RET },
            .cuts = &.{ 0, 0, 1, 2, 3 },
            .calls = &.{.{ .pos = 2, .reads = 1, .lost = 1 }},
        },
        .{
            .name = "second entry",
            .old = &.{ enc.cbz(3, 2), mul, x, enc.RET },
            .new = &.{ enc.cbz(3, 1), enc.maddReg(0, 1, 2, 0), enc.RET },
            .cuts = &.{ 0, 1, 1, 2 },
        },
        .{
            .name = "flags read after a register test",
            .old = &.{ enc.cmpImm(3, 0), enc.bCond(.eq, 2), enc.RET, enc.cset(0, .cs), enc.RET },
            .new = &.{ enc.cbz(3, 2), enc.RET, enc.cset(0, .cs), enc.RET },
            .cuts = &.{ 0, 0, 1, 2, 3 },
        },
        .{
            .name = "base lost to the first load",
            .old = &.{ enc.ldr64Imm(2, 2, 0), enc.ldr64Imm(0, 2, 1), enc.RET },
            .new = &.{ enc.ldp64(2, 0, 2, 0), enc.RET },
            .cuts = &.{ 0, 0, 1 },
        },
        .{
            .name = "loads exchanged",
            .old = &.{ enc.ldr64Imm(0, 2, 1), enc.ldr64Imm(3, 2, 0), enc.RET },
            .new = &.{ enc.ldp64(0, 3, 2, 0), enc.RET },
            .cuts = &.{ 0, 0, 1 },
        },
        .{
            .name = "stores exchanged",
            .old = &.{ enc.str32Imm(0, 2, 1), enc.str32Imm(3, 2, 0), enc.RET },
            .new = &.{ enc.stp32(0, 3, 2, 0), enc.RET },
            .cuts = &.{ 0, 0, 1 },
        },
        .{
            .name = "loads in the other order around a store",
            .old = &.{ enc.ldr64Imm(0, 2, 2), enc.str64Imm(4, 5, 0), enc.ldr64Imm(3, 2, 0), enc.RET },
            .new = &.{ enc.ldr64Imm(3, 2, 0), enc.str64Imm(4, 5, 0), enc.ldr64Imm(0, 2, 2), enc.RET },
            .cuts = &.{ 0, none, none, 3 },
        },
        .{
            .name = "stores that are no neighbours in the other order",
            .old = &.{ enc.str64Imm(0, 2, 0), enc.str64Imm(4, 5, 0), enc.RET },
            .new = &.{ enc.str64Imm(4, 5, 0), enc.str64Imm(0, 2, 0), enc.RET },
            .cuts = &.{ 0, none, 2 },
        },
        .{
            .name = "stores that overlap in the other order",
            .old = &.{ enc.str64Imm(0, 2, 0), enc.str32Imm(4, 2, 1), enc.RET },
            .new = &.{ enc.str32Imm(4, 2, 1), enc.str64Imm(0, 2, 0), enc.RET },
            .cuts = &.{ 0, none, 2 },
        },
        .{
            .name = "a word loaded from before the store of its half",
            .old = &.{ enc.str64Imm(3, 2, 0), enc.str32Imm(4, 2, 1), enc.ldr64Imm(0, 2, 0), enc.RET },
            .new = &.{ enc.str64Imm(3, 2, 0), enc.str32Imm(4, 2, 1), enc.movReg(0, 3), enc.RET },
            .cuts = &.{ 0, none, none, 3 },
        },
        .{
            .name = "one of two equal loads dropped",
            .old = &.{ enc.ldr64Imm(0, 2, 0), enc.ldr64Imm(9, 2, 0), enc.RET },
            .new = &.{ enc.ldr64Imm(0, 2, 0), enc.RET },
            .cuts = &.{ 0, 1, 1 },
        },
        .{
            .name = "a word as two halves",
            .old = &.{ enc.str64Imm(0, 2, 0), enc.str64Imm(3, 2, 1), enc.RET },
            .new = &.{ enc.stp32(0, 3, 2, 0), enc.RET },
            .cuts = &.{ 0, 0, 1 },
        },
        .{
            .name = "base lost to the upper load",
            .old = &.{ enc.ldr32Imm(2, 2, 1), enc.ldr32Imm(0, 2, 0), enc.RET },
            .new = &.{ enc.ldp32(0, 2, 2, 0), enc.RET },
            .cuts = &.{ 0, 0, 1 },
        },
        .{
            .name = "load dropped",
            .old = &.{ enc.ldr64Imm(9, 2, 0), enc.RET },
            .new = &.{enc.RET},
            .cuts = &.{ 0, 0 },
        },
        .{
            .name = "changed vector slot",
            .old = &.{ enc.ldrQ(0, SP, 1), enc.strQ(3, SP, 1), enc.ldrQ(0, SP, 1), enc.RET },
            .new = &.{ enc.ldrQ(0, SP, 1), enc.strQ(3, SP, 1), enc.RET },
            .cuts = &.{ 0, 1, 2, 2 },
        },
        .{
            .name = "non-stack vector reload",
            .old = &.{ enc.ldrQ(0, 3, 1), enc.ldrQ(0, 3, 1), enc.RET },
            .new = &.{ enc.ldrQ(0, 3, 1), enc.RET },
            .cuts = &.{ 0, 1, 1 },
        },
        .{
            .name = "store dropped",
            .old = &.{ enc.str64Imm(9, 2, 0), enc.RET },
            .new = &.{enc.RET},
            .cuts = &.{ 0, 0 },
        },
        .{
            .name = "call dropped",
            .old = &.{ enc.blr(16), enc.RET },
            .new = &.{enc.RET},
            .cuts = &.{ 0, 0 },
            .calls = &.{.{ .pos = 0, .reads = 0, .lost = 0 }},
        },
        .{ .name = "loop left", .old = &.{enc.b(0)}, .new = &.{enc.RET}, .cuts = &.{0} },
        .{
            .name = "loop without a cut",
            .old = &.{ enc.movz(0, 1, 0), enc.b(0) },
            .new = &.{ enc.movz(0, 1, 0), enc.RET },
            .cuts = &.{ 0, none },
        },
        .{
            .name = "entry moved",
            .old = &.{ enc.movz(0, 1, 0), enc.RET },
            .new = &.{ enc.movz(0, 2, 0), enc.movz(0, 1, 0), enc.RET },
            .cuts = &.{ 1, 2 },
        },
        .{ .name = "wrong exit", .old = &.{enc.brk(3)}, .new = &.{enc.brk(4)}, .cuts = &.{0} },
    }) |c| {
        errdefer debug.print("side condition: {s}\n", .{c.name});
        const same = proof.Input{
            .old = .{ .words = c.old },
            .new = .{ .words = c.old },
            .returned = returned,
            .calls = c.calls,
            .cuts = &.{ 0, 1, 2, 3, 4 },
        };
        try proof.prove(testing.allocator, same);
        var in = same;
        in.new.words = c.new;
        in.cuts = c.cuts;
        try testing.expect(try refused(in));
    }
}

test "peephole check follows any number of calls in one block" {
    var words: [64]u32 = @splat(enc.blr(16));
    words[63] = enc.RET;
    var calls: [63]proof.Call = undefined;
    for (&calls, 0..) |*c, i| c.* = .{ .pos = @intCast(i), .reads = 1, .lost = 0x3ffff };
    const cuts = identity(64);
    var in = proof.Input{
        .old = .{ .words = &words },
        .new = .{ .words = &words },
        .returned = returned,
        .calls = &calls,
        .cuts = &cuts,
    };
    try proof.prove(testing.allocator, in);
    var other = words;
    for (0..63) |i| {
        other[i] = enc.blr(17);
        defer other[i] = words[i];
        in.new.words = &other;
        try testing.expect(try refused(in));
    }
}

test "peephole check never divides the words of an address" {
    const at = proof.path_words - 1;
    // The second word of the address is where a path should end.
    inline for (.{
        .{ 2, Patches{ .fn_ptr = &.{.{ .pos = at, .rd = 0, .value = 9 }} } },
        .{ 4, Patches{ .thread_addr = &.{.{ .pos = at, .rd = 0, .value = 9 }} } },
    }) |case| {
        const size, const patches = case;
        const words = @as([at + size]u32, @splat(enc.NOP)) ++ [1]u32{enc.RET};
        const cuts = identity(words.len);
        const program = proof.Program{ .words = &words, .patches = patches };
        try proof.prove(testing.allocator, .{ .old = program, .new = program, .returned = 1, .cuts = &cuts });
    }
}

test "peephole check needs little memory for a long block of stores or loads" {
    const n = 2000;
    // Each store goes before all others in the order of the check, so a block of them without a border is quadratic.
    var stores: [n + 1]u32 = undefined;
    for (stores[0..n], 0..) |*w, i| w.* = enc.str64Imm(3, 2, @intCast(4000 - 2 * i));
    // Loads that the peephole moved have no place, so nothing divides them.
    var loads: [n + 1]u32 = undefined;
    for (loads[0..n], 0..) |*w, i| w.* = enc.ldr64Imm(31, 2, @intCast(2 * i));
    stores[n] = enc.RET;
    loads[n] = enc.RET;
    var turned = loads;
    std.mem.reverse(u32, turned[0..n]);
    const places = identity(n + 1);
    const nowhere = [1]u32{0} ++ @as([n]u32, @splat(ph.NONE));
    const room = try testing.allocator.alloc(u8, 8 << 20);
    defer testing.allocator.free(room);
    for ([_]struct { old: []const u32, new: []const u32, cuts: []const u32, wrong: u32 }{
        .{ .old = &stores, .new = &stores, .cuts = &places, .wrong = enc.str64Imm(4, 2, 2000) },
        .{ .old = &loads, .new = &turned, .cuts = &nowhere, .wrong = enc.ldr64Imm(31, 2, 1) },
    }) |case| {
        var small = heap.FixedBufferAllocator.init(room);
        var in = proof.Input{
            .old = .{ .words = case.old },
            .new = .{ .words = case.new },
            .returned = returned,
            .cuts = case.cuts,
        };
        try proof.prove(small.allocator(), in);
        var other: [n + 1]u32 = case.new[0 .. n + 1].*;
        other[n / 2] = case.wrong;
        in.new.words = &other;
        try testing.expect(try refused(in));
    }
}

test "peephole check sees a wrong last use and a relocation left behind" {
    const a = testing.allocator;
    // The claim that word 0 has one reader is false: word 2 reads it too.
    const old = [_]u32{ enc.mulReg(9, 1, 2), enc.addReg(0, 0, 9), enc.addReg(0, 0, 9), enc.RET };
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const false_use = try optimized(arena.allocator(), &old, .{ .last_use = &.{0} });
    try testing.expectEqual(3, false_use.words.len);
    try testing.expect(try refused(false_use.in));

    const plain = [_]u32{ enc.movReg(1, 1), enc.NOP, enc.NOP, enc.NOP, enc.NOP, enc.RET };
    const in = proof.Input{
        .old = .{
            .words = &plain,
            .patches = .{ .fn_ptr = &.{.{ .pos = 1, .rd = 0, .value = 9 }}, .call = &.{.{ .pos = 4, .value = 8 }} },
        },
        .new = .{
            .words = plain[1..],
            .patches = .{ .fn_ptr = &.{.{ .pos = 0, .rd = 0, .value = 9 }}, .call = &.{.{ .pos = 3, .value = 8 }} },
        },
        .calls = &.{.{ .pos = 4, .reads = 1, .lost = 0x7ffff }},
        .returned = returned,
        .cuts = &.{ 0, 0, 1, 2, 3, 4 },
    };
    try proof.prove(a, in);
    for ([_]Patches{
        .{ .call = in.new.patches.call },
        .{ .fn_ptr = in.new.patches.fn_ptr },
        .{ .fn_ptr = &.{.{ .pos = 1, .rd = 0, .value = 9 }}, .call = &.{.{ .pos = 4, .value = 8 }} },
        .{ .fn_ptr = &.{.{ .pos = 0, .rd = 1, .value = 9 }}, .call = in.new.patches.call },
        .{ .fn_ptr = &.{.{ .pos = 0, .rd = 0, .value = 8 }}, .call = in.new.patches.call },
        .{ .fn_ptr = in.new.patches.fn_ptr, .call = &.{.{ .pos = 3, .value = 9 }} },
    }) |patches| {
        var bad = in;
        bad.new.patches = patches;
        try testing.expect(try refused(bad));
    }
}
