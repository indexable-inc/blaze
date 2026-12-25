//! The instruction behind an intrinsic that LLVM has for one processor, and the registers that it uses.
const std = @import("std");
const arm = @import("aarch64/vendor.zig");
const x86 = @import("x86_64/vendor.zig");
pub const wasm = @import("wasm_vendor.zig");
const ssa = @import("../ir/ssa/mod.zig");
const asmr = @import("assembler.zig");
const arm_asm = @import("aarch64/asm.zig");
const Target = ssa.convention.Target;
const mem = std.mem;

/// A two-register instruction whose meaning is already in the portable IR.
/// Require the exact encoding, including operand widths and destination use.
pub fn binaryVector(x: ssa.Machine.One) ?ssa.VectorOp {
    if (x.words or x.count != 2) return null;
    return switch (x.code.encode()) {
        @import("aarch64/enc.zig").tbl_one => .tbl,
        else => null,
    };
}

/// What the call passes or returns. `size`: bytes of one element; `count`: how many a vector has.
pub const Shape = union(enum) {
    vector: struct { size: u8, count: u8 },
    float: u8,
    int: u8,
    pointer,
    /// The instruction holds the number.
    constant: i128,

    pub fn eql(a: Shape, b: Shape) bool {
        return std.meta.eql(a, b);
    }
};
/// Text for the assembler. `in`: a register for each argument that is no constant; `out`: one for each result.
pub const Call = struct { text: []const u8, in: []const []const u8, out: []const []const u8 };

pub const Row = union(enum) {
    arm: arm.Row,
    x86: x86.Row,
    /// Its code has no registers and no text: see `wasm_vendor.body`.
    wasm: wasm.Row,

    /// Whether the instruction holds this one of `count` arguments.
    pub fn immediate(row: Row, index: usize, count: usize) bool {
        return switch (row) {
            inline else => |r| r.immediate(index, count),
        };
    }

    /// The feature whose processors have an encoding of their own for it, where the name of the intrinsic does not say
    /// so.
    pub fn older(row: Row) ?[]const u8 {
        return switch (row) {
            .arm, .wasm => null,
            .x86 => |r| r.older(),
        };
    }

    /// `vex`: in the encoding that `older` speaks of.
    pub fn call(row: Row, a: mem.Allocator, args: []const Shape, out: []const Shape, vex: bool) !Call {
        return switch (row) {
            .arm => |r| r.call(a, args, out),
            .x86 => |r| r.call(a, args, out, vex),
            .wasm => error.InvalidVendorIntrinsic,
        };
    }
};

/// The text as one instruction on registers alone, if it is that and its registers can be any others: what
/// `ssa.Encoded` can hold. The assembler decides it. `call` is of a row that touches registers only.
///
/// These stay calls. A load or a store of several registers and a prefetch touch memory. A table of more than one
/// register needs neighbours. A sum of four floats is two instructions. A conversion between a float and an integer of
/// 32 or 64 bits has a general register on one side and a vector register on the other. On x86-64 every one does: its
/// vectors are in memory between two operations, so there is no register to choose yet.
pub fn single(a: mem.Allocator, target: Target, called: Call) !?ssa.Machine.One {
    if (target != .apple_arm64 and target != .aapcs64) return null;
    const count = called.in.len;
    if (count == 0 or count > ssa.Encoded.most or called.out.len != 1) return null;
    const file = called.out[0][0];
    for (called.in) |name| if (name[0] != file) return null;
    var widest: [ssa.Encoded.most]u8 = @splat(0);
    const zeros = try assembled(a, called.text, @splat(0), &widest) orelse return null;
    // The instruction names the register of the first argument once: as the result, or beside it.
    for ([_]bool{ false, true }) |onto| {
        const code: ssa.Encoded = @bitCast(zeros | @intFromBool(onto));
        if (zeros & 1 != 0 or !code.takes(count)) continue;
        // Numbers that no two fields share. Not 31, which has another meaning.
        const names: [ssa.Encoded.most]u5 = .{ if (onto) 0 else 9, 18, 21 };
        const word = try assembled(a, called.text, names, &widest) orelse continue;
        if (word != code.with(0, names[@intFromBool(onto)..count])) continue;
        var known = code;
        for (widest[0..count], 0..) |bytes, j| known = known.reading(j, switch (bytes) {
            4 => .low4,
            8 => .low8,
            else => .whole,
        });
        return .{ .code = known, .words = file == 'x', .in = undefined, .count = @intCast(count), .out = undefined };
    }
    return null;
}

/// The word that the text means with these registers in the place of 0, 1 and 2. The first register stays: it is the
/// result. Null if it is not one word, or no text for the assembler. `widest`: how many bytes each register has under
/// the widest of its names. An instruction reads no more of it than its name says.
fn assembled(a: mem.Allocator, text: []const u8, names: [ssa.Encoded.most]u5, widest: *[ssa.Encoded.most]u8) !?u32 {
    var out: std.ArrayList(u8) = .empty;
    var results: usize = 1;
    var i = (mem.findScalar(u8, text, ' ') orelse return null) + 1;
    try out.appendSlice(a, text[0..i]);
    while (i < text.len) {
        const start = i;
        while (i < text.len and std.ascii.isAlphanumeric(text[i])) i += 1;
        const token = text[start..i];
        if (token.len == 2 and
            mem.findScalar(u8, "vbhsdqwx", token[0]) != null and
            token[1] < '0' + ssa.Encoded.most and
            token[1] >= '0' and
            (start == 0 or mem.findScalar(u8, ".#", text[start - 1]) == null))
        {
            const bytes = &widest[token[1] - '0'];
            bytes.* = @max(bytes.*, @as(u8, switch (token[0]) {
                'b', 'h', 's', 'w' => 4,
                'd', 'x' => 8,
                else => 16,
            }));
            try out.print(a, "{c}{d}", .{ token[0], if (results != 0) 0 else names[token[1] - '0'] });
            results -|= 1;
        } else try out.appendSlice(a, token);
        if (i < text.len) {
            try out.append(a, text[i]);
            i += 1;
        }
    }
    var o: asmr.Output = .{ .a = a, .underscore = false };
    // Not `inline_asm`, which ends a block that goes on with a trap.
    var t: arm_asm.Target = .{};
    asmr.assemble(&o, out.items, arm_asm.Target.comments, &t) catch |err|
        return if (err == error.OutOfMemory) error.OutOfMemory else null;
    o.finish() catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else null;
    return if (o.bytes.items.len == 4) mem.readInt(u32, o.bytes.items[0..4], .little) else null;
}

/// Null for a name that no row covers.
pub fn find(target: Target, link: []const u8) ?Row {
    return switch (target) {
        .apple_arm64, .aapcs64 => .{ .arm = arm.find(link) orelse return null },
        .sysv, .win64 => .{ .x86 = x86.find(link) orelse return null },
        .wasm32 => .{ .wasm = wasm.find(link) orelse return null },
    };
}

test "codegen.vendor what is one instruction on registers, and what stays a call" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const V = struct {
        fn v(size: u8, count: u8) Shape {
            return .{ .vector = .{ .size = size, .count = count } };
        }
    }.v;
    const bytes = V(1, 16);
    const words = V(4, 4);
    const int: Shape = .{ .int = 4 };
    const Case = struct { []const u8, []const Shape, Shape, ?struct { u32, bool, u8 } };
    for ([_]Case{
        .{ "crypto.aese", &.{ bytes, bytes }, bytes, .{ 0x4e284800, true, 2 } },
        .{ "crypto.aesmc", &.{bytes}, bytes, .{ 0x4e286800, false, 1 } },
        .{ "crypto.sha256h", &.{ words, words, words }, words, .{ 0x5e004000, true, 3 } },
        .{ "crypto.sha256h2", &.{ words, words, words }, words, .{ 0x5e005000, true, 3 } },
        .{ "crypto.sha256su0", &.{ words, words }, words, .{ 0x5e282800, true, 2 } },
        .{ "crypto.sha256su1", &.{ words, words, words }, words, .{ 0x5e006000, true, 3 } },
        .{ "crypto.sha1c", &.{ words, int, words }, words, .{ 0x5e000000, true, 3 } },
        .{ "crypto.sha1h", &.{int}, int, .{ 0x5e280800, false, 1 } },
        .{ "crypto.eor3u.v16i8", &.{ bytes, bytes, bytes }, bytes, .{ 0xce000000, false, 3 } },
        .{ "crypto.sm3tt1a", &.{ words, words, words, .{ .constant = 2 } }, words, .{ 0xce40a000, true, 3 } },
        .{ "neon.pmull64", &.{ .{ .int = 8 }, .{ .int = 8 } }, bytes, .{ 0x0ee0e000, false, 2 } },
        .{ "neon.uqrshrn.v8i8", &.{ V(2, 8), .{ .constant = 1 } }, V(1, 8), .{ 0x2f0f9c00, false, 1 } },
        .{ "neon.vsli.v16i8", &.{ bytes, bytes, .{ .constant = 3 } }, bytes, .{ 0x6f0b5400, true, 2 } },
        .{ "neon.uaddlv.i32.v16i8", &.{bytes}, int, .{ 0x6e303800, false, 1 } },
        .{ "neon.tbl1.v16i8", &.{ bytes, bytes }, bytes, .{ 0x4e000000, false, 2 } },
        .{ "neon.tbx1.v16i8", &.{ bytes, bytes, bytes }, bytes, .{ 0x4e001000, true, 3 } },
        .{ "crc32cx", &.{ int, .{ .int = 8 } }, int, .{ 0x9ac05c00, false, 2 } },
        .{ "crc32b", &.{ int, int }, int, .{ 0x1ac04000, false, 2 } },
        // Neighbours, two instructions, and two kinds of register.
        .{ "neon.tbl2.v16i8", &.{ bytes, bytes, bytes }, bytes, null },
        .{ "neon.faddv.f32.v4f32", &.{words}, .{ .float = 4 }, null },
        .{ "neon.fcvtns.i32.f32", &.{.{ .float = 4 }}, int, null },
    }) |case| {
        const name, const args, const out, const want = case;
        errdefer std.debug.print("{s}\n", .{name});
        const row = find(.apple_arm64, try mem.concat(a, u8, &.{ "llvm.aarch64.", name })) orelse return error.NoRow;
        try t.expect(row.arm.registerOnly());
        const found = try single(a, .apple_arm64, try row.call(a, args, &.{out}, false));
        if (want) |x| {
            const word, const onto, const count = x;
            const got = found orelse return error.StaysACall;
            try t.expectEqual(@as(?ssa.VectorOp, if (word == 0x4e000000) .tbl else null), binaryVector(got));
            try t.expectEqual(word, got.code.with(0, (&[_]u5{ 0, 0, 0 })[0 .. count - @intFromBool(onto)]));
            const parts: [3]?u32 = if (mem.eql(u8, name, "crypto.sha1c"))
                .{ null, 4, null }
            else if (mem.eql(u8, name, "crypto.sha1h"))
                .{ 4, null, null }
            else if (mem.eql(u8, name, "crc32cx"))
                .{ 4, 8, null }
            else if (mem.eql(u8, name, "crc32b"))
                .{ 4, 4, null }
            else
                @splat(null);
            for (parts[0..count], 0..) |part, j| try t.expectEqual(part, got.code.reads(j));
            try t.expectEqual(onto, got.code.onto);
            try t.expectEqual(count, got.count);
            try t.expectEqual(mem.startsWith(u8, name, "crc32"), got.words);
        } else try t.expectEqual(null, found);
    }
}
