//! The instruction behind an intrinsic that LLVM has for one processor, and the registers that it uses.
const std = @import("std");
const arm = @import("aarch64/vendor.zig");
const x86 = @import("x86_64/vendor.zig");
pub const wasm = @import("wasm_vendor.zig");
const ssa = @import("../ir/ssa/mod.zig");
const asmr = @import("assembler.zig");
const arm_asm = @import("aarch64/asm.zig");
const x86_asm = @import("x86_64/asm.zig");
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
/// 32 or 64 bits has a general register on one side and a vector register on the other. On x86-64 pure 128-bit
/// integer/crypto/shuffle SSE register-only vector instructions (`0F 38`, `66 0F 38`, `66 0F`, plus `sha256rnds2`
/// with implicit `xmm0`) inline into `ssa.Encoded.X86`; MXCSR-dependent FP, partial-result, wider YMM/ZMM, immediate,
/// and GPR forms stay calls.
pub fn single(a: mem.Allocator, target: Target, called: Call) !?ssa.Machine.One {
    if (target == .sysv or target == .win64) return singleX86(a, called);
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

fn xmmIndex(name: []const u8) ?u4 {
    const r = x86_asm.register(name) orelse return null;
    if (r.class != .vector or r.size != 16 or r.upper) return null;
    return r.n;
}

fn ymmIndex(name: []const u8) ?u4 {
    const r = x86_asm.register(name) orelse return null;
    if (r.class != .vector or r.size != 32 or r.upper) return null;
    return r.n;
}

const ParsedVex = struct { map: u5, pp: u2, wide_w: bool, wide_vec: bool, opcode: u8, reg: u4, vvvv: u4, rm: u4 };

/// Parses a single 2-byte (`C5`) or 3-byte (`C4`) VEX register-register instruction with no immediate.
fn parseVexBytes(bytes: []const u8) ?ParsedVex {
    if (bytes.len < 4) return null;
    var map: u5 = 1;
    var pp: u2 = 0;
    var wide_w = false;
    var wide_vec = false;
    var r_hi: u4 = 0;
    var b_hi: u4 = 0;
    var vvvv: u4 = 0;
    var at: usize = 0;
    if (bytes[0] == 0xc5) {
        if (bytes.len != 4) return null;
        const b1 = bytes[1];
        r_hi = @intCast(((b1 >> 7) ^ 1) << 3);
        vvvv = @truncate(~(b1 >> 3));
        wide_vec = ((b1 >> 2) & 1) != 0;
        pp = @truncate(b1 & 3);
        at = 2;
    } else if (bytes[0] == 0xc4) {
        if (bytes.len != 5) return null;
        const b1 = bytes[1];
        const b2 = bytes[2];
        if (((b1 >> 6) & 1) == 0) return null; // VEX.X must be 1 (inactive) for reg-reg.
        r_hi = @intCast(((b1 >> 7) ^ 1) << 3);
        b_hi = @intCast(((b1 >> 5) & 1 ^ 1) << 3);
        map = @truncate(b1 & 0x1f);
        wide_w = (b2 >> 7) != 0;
        vvvv = @truncate(~(b2 >> 3));
        wide_vec = ((b2 >> 2) & 1) != 0;
        pp = @truncate(b2 & 3);
        at = 3;
    } else return null;
    const modrm = bytes[at + 1];
    if ((modrm & 0xc0) != 0xc0) return null;
    return .{
        .map = map,
        .pp = pp,
        .wide_w = wide_w,
        .wide_vec = wide_vec,
        .opcode = bytes[at],
        .reg = r_hi | @as(u4, @intCast((modrm >> 3) & 7)),
        .vvvv = vvvv,
        .rm = b_hi | @as(u4, @intCast(modrm & 7)),
    };
}

const ParsedSse = struct { has_66: bool, map_0f38: bool, opcode: u8, reg: u4, rm: u4 };

/// Parses a single legacy SSE register-register instruction (`[66] [REX.RB] 0F [38] op ModRM`) with no immediate.
fn parseSseBytes(bytes: []const u8) ?ParsedSse {
    var at: usize = 0;
    if (at >= bytes.len) return null;
    const has_66 = bytes[at] == 0x66;
    if (has_66) at += 1;
    var r_hi: u4 = 0;
    var b_hi: u4 = 0;
    if (at < bytes.len and (bytes[at] & 0xf0) == 0x40) {
        const rex = bytes[at];
        if ((rex & 0x0a) != 0) return null;
        r_hi = @intCast(((rex >> 2) & 1) << 3);
        b_hi = @intCast((rex & 1) << 3);
        at += 1;
    }
    if (at >= bytes.len or bytes[at] != 0x0f) return null;
    at += 1;
    if (at >= bytes.len) return null;
    const map_0f38 = bytes[at] == 0x38;
    if (map_0f38) {
        at += 1;
    } else if (bytes[at] == 0x3a) {
        return null;
    }
    if (bytes.len - at != 2) return null;
    const modrm = bytes[at + 1];
    if ((modrm & 0xc0) != 0xc0) return null;
    return .{
        .has_66 = has_66,
        .map_0f38 = map_0f38,
        .opcode = bytes[at],
        .reg = r_hi | @as(u4, @intCast((modrm >> 3) & 7)),
        .rm = b_hi | @as(u4, @intCast(modrm & 7)),
    };
}

/// Assembles an x86-64 `Call` and packs a pure 128-bit SSE or 256-bit VEX register-only instruction
/// into `ssa.Encoded.X86`.
fn singleX86(a: mem.Allocator, called: Call) !?ssa.Machine.One {
    const count = called.in.len;
    if (count == 0 or count > ssa.Encoded.most or called.out.len != 1) return null;
    if (mem.findAny(u8, called.text, "\n;") != null) return null;

    if (ymmIndex(called.out[0])) |out_reg| {
        if (count != 2) return null;
        const in0 = ymmIndex(called.in[0]) orelse return null;
        const in1 = ymmIndex(called.in[1]) orelse return null;
        if (in0 == in1) return null;
        var o: asmr.Output = .{ .a = a, .underscore = false };
        var t: x86_asm.Target = .{};
        asmr.assemble(&o, called.text, x86_asm.Target.comments, &t) catch |err|
            return if (err == error.OutOfMemory) error.OutOfMemory else null;
        o.finish() catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else null;
        if (o.refs.items.len != 0) return null;

        const p = parseVexBytes(o.bytes.items) orelse return null;
        if (!p.wide_vec or p.pp != 1 or p.reg != out_reg) return null;
        const swapped = if (p.vvvv == in0 and p.rm == in1)
            false
        else if (p.vvvv == in1 and p.rm == in0)
            true
        else
            return null;
        const kind: ssa.Encoded.X86.Kind = if (p.map == 1 and !p.wide_w)
            .vex256_66_0f
        else if (p.map == 2 and !p.wide_w)
            .vex256_66_0f38
        else if (p.map == 2 and p.wide_w)
            .vex256_66_0f38_w1
        else
            return null;
        const encoded: ssa.Encoded.X86 = .{ .kind = kind, .opcode = p.opcode, .onto = false };
        if (!encoded.isValid()) return null;
        const code = encoded.encode();
        std.debug.assert(code.takes(4));
        return .{
            .code = code,
            .words = false,
            .swapped = swapped,
            .in = undefined,
            .count = 2,
            .out = undefined,
        };
    }

    const out_reg = xmmIndex(called.out[0]) orelse return null;
    var in_regs: [ssa.Encoded.most]u4 = undefined;
    for (called.in, 0..) |name, i| in_regs[i] = xmmIndex(name) orelse return null;

    var o: asmr.Output = .{ .a = a, .underscore = false };
    var t: x86_asm.Target = .{};
    asmr.assemble(&o, called.text, x86_asm.Target.comments, &t) catch |err|
        return if (err == error.OutOfMemory) error.OutOfMemory else null;
    o.finish() catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else null;
    if (o.refs.items.len != 0) return null;

    const p = parseSseBytes(o.bytes.items) orelse return null;
    const encoded: ssa.Encoded.X86 = switch (count) {
        3 => blk: {
            if (p.has_66 or !p.map_0f38 or in_regs[0] != out_reg or in_regs[1] == out_reg or in_regs[2] != 0) {
                return null;
            }
            if (p.reg != in_regs[0] or p.rm != in_regs[1]) return null;
            break :blk .{ .kind = .op_0f38_xmm0, .opcode = p.opcode, .onto = true };
        },
        2 => blk: {
            if (in_regs[0] != out_reg or in_regs[1] == out_reg or p.reg != in_regs[0] or p.rm != in_regs[1]) {
                return null;
            }
            const kind: ssa.Encoded.X86.Kind = if (p.map_0f38)
                (if (p.has_66) .op_66_0f38 else .op_0f38)
            else if (p.has_66)
                .op_66_0f
            else
                return null;
            break :blk .{ .kind = kind, .opcode = p.opcode, .onto = true };
        },
        1 => blk: {
            if (p.reg != out_reg or p.rm != in_regs[0] or !p.has_66 or !p.map_0f38) return null;
            break :blk .{ .kind = .op_66_0f38, .opcode = p.opcode, .onto = false };
        },
        else => return null,
    };
    if (!encoded.isValid()) return null;
    const code = encoded.encode();
    std.debug.assert(code.takes(count));
    return .{ .code = code, .words = false, .in = undefined, .count = @intCast(count), .out = undefined };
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

test "codegen.vendor x86-64 128-bit SSE register-only intrinsics encode cleanly" {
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
    const f32x4 = V(4, 4);
    const f64x2 = V(8, 2);
    const wide = V(1, 32);
    const i32_s: Shape = .{ .int = 4 };
    const one_c: Shape = .{ .constant = 1 };
    const Want = struct { ssa.Encoded.X86.Kind, u8, bool, u8 };
    const Case = struct { []const u8, []const Shape, Shape, ?Want };
    for ([_]Case{
        .{ "sha256rnds2", &.{ words, words, words }, words, .{ .op_0f38_xmm0, 0xcb, true, 3 } },
        .{ "sha256msg1", &.{ words, words }, words, .{ .op_0f38, 0xcc, true, 2 } },
        .{ "sha256msg2", &.{ words, words }, words, .{ .op_0f38, 0xcd, true, 2 } },
        .{ "sha1msg1", &.{ words, words }, words, .{ .op_0f38, 0xc9, true, 2 } },
        .{ "sha1msg2", &.{ words, words }, words, .{ .op_0f38, 0xca, true, 2 } },
        .{ "sha1nexte", &.{ words, words }, words, .{ .op_0f38, 0xc8, true, 2 } },
        .{ "aesni.aesenc", &.{ bytes, bytes }, bytes, .{ .op_66_0f38, 0xdc, true, 2 } },
        .{ "aesni.aesenclast", &.{ bytes, bytes }, bytes, .{ .op_66_0f38, 0xdd, true, 2 } },
        .{ "aesni.aesdec", &.{ bytes, bytes }, bytes, .{ .op_66_0f38, 0xde, true, 2 } },
        .{ "aesni.aesdeclast", &.{ bytes, bytes }, bytes, .{ .op_66_0f38, 0xdf, true, 2 } },
        .{ "aesni.aesimc", &.{bytes}, bytes, .{ .op_66_0f38, 0xdb, false, 1 } },
        .{ "ssse3.pshuf.b.128", &.{ bytes, bytes }, bytes, .{ .op_66_0f38, 0x00, true, 2 } },
        .{ "sse41.packusdw", &.{ words, words }, V(2, 8), .{ .op_66_0f38, 0x2b, true, 2 } },
        .{ "sse41.phminposuw", &.{V(2, 8)}, V(2, 8), .{ .op_66_0f38, 0x41, false, 1 } },
        .{ "sse2.packssdw.128", &.{ words, words }, V(2, 8), .{ .op_66_0f, 0x6b, true, 2 } },
        .{ "sse2.pavg.b", &.{ bytes, bytes }, bytes, .{ .op_66_0f, 0xe0, true, 2 } },
        .{ "sse2.pmadd.wd", &.{ V(2, 8), V(2, 8) }, words, .{ .op_66_0f, 0xf5, true, 2 } },
        .{ "sse2.psad.bw", &.{ bytes, bytes }, V(8, 2), .{ .op_66_0f, 0xf6, true, 2 } },
        .{ "vgf2p8mulb.128", &.{ bytes, bytes }, bytes, .{ .op_66_0f38, 0xcf, true, 2 } },
        // MXCSR-dependent FP ops, partial-result ops (extrq), scalar F2/F3, immediate, YMM, GPR, and flag forms stay
        // calls.
        .{ "sse2.cvtps2dq", &.{f32x4}, words, null },
        .{ "sse2.cvttpd2dq", &.{f64x2}, words, null },
        .{ "sse2.min.pd", &.{ f64x2, f64x2 }, f64x2, null },
        .{ "sse.min.ps", &.{ f32x4, f32x4 }, f32x4, null },
        .{ "sse.rcp.ps", &.{f32x4}, f32x4, null },
        .{ "sse4a.extrq", &.{ V(8, 2), bytes }, V(8, 2), null },
        .{ "sse.rcp.ss", &.{f32x4}, f32x4, null },
        .{ "sse.min.ss", &.{ f32x4, f32x4 }, f32x4, null },
        .{ "sse2.min.sd", &.{ f64x2, f64x2 }, f64x2, null },
        .{ "sha1rnds4", &.{ words, words, one_c }, words, null },
        .{ "pclmulqdq", &.{ V(8, 2), V(8, 2), one_c }, V(8, 2), null },
        .{ "aesni.aeskeygenassist", &.{ bytes, one_c }, bytes, null },
        .{ "avx2.pshuf.b", &.{ wide, wide }, wide, .{ .vex256_66_0f38, 0x00, false, 2 } },
        .{ "aesni.aesenc.256", &.{ wide, wide }, wide, .{ .vex256_66_0f38, 0xdc, false, 2 } },
        .{ "avx2.permd", &.{ V(4, 8), V(4, 8) }, V(4, 8), .{ .vex256_66_0f38, 0x36, false, 2 } },
        .{ "avx2.psllv.q.256", &.{ V(8, 4), V(8, 4) }, V(8, 4), .{ .vex256_66_0f38_w1, 0x47, false, 2 } },
        .{ "avx2.pmadd.wd", &.{ V(2, 16), V(2, 16) }, V(4, 8), .{ .vex256_66_0f, 0xf5, false, 2 } },
        .{ "avx.min.ps.256", &.{ V(4, 8), V(4, 8) }, V(4, 8), null },
        .{ "avx2.psll.d", &.{ V(4, 8), words }, V(4, 8), null },
        .{ "bmi.pext.32", &.{ i32_s, i32_s }, i32_s, null },
        .{ "sse41.ptestnzc", &.{ bytes, bytes }, i32_s, null },
        .{ "sse.comilt.ss", &.{ f32x4, f32x4 }, i32_s, null },
    }) |case| {
        const name, const args, const out, const want = case;
        errdefer std.debug.print("x86 vendor: {s}\n", .{name});
        for ([_]Target{ .sysv, .win64 }) |target| {
            const row = find(target, try mem.concat(a, u8, &.{ "llvm.x86.", name })) orelse return error.NoRow;
            try t.expect(row.x86.registerOnly());
            const found = try single(a, target, try row.call(a, args, &.{out}, false));
            if (want) |w| {
                const kind, const opcode, const onto, const count = w;
                const got = found orelse return error.StaysACall;
                try t.expectEqual(@as(?ssa.VectorOp, null), binaryVector(got));
                try t.expect(!got.words);
                try t.expectEqual(count, got.count);
                try t.expectEqual(onto, got.code.onto);
                const decoded = ssa.Encoded.X86.decode(got.code) orelse return error.InvalidEncoding;
                try t.expectEqual(kind, decoded.kind);
                try t.expectEqual(opcode, decoded.opcode);
                try t.expectEqual(onto, decoded.onto);
            } else try t.expectEqual(@as(?ssa.Machine.One, null), found);
        }
    }
}
