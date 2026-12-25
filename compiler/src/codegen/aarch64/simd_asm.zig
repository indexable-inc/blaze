//! The vector instructions that come in families: one encoding, and rows that say which sizes it has.
//! Their names are those of LLVM's NEON intrinsics too, which `vendor.zig` spells out as text.
const std = @import("std");
const arm = @import("asm.zig");
const asmr = @import("../assembler.zig");
const Error = asmr.Error;
const eql = std.mem.eql;
const need = arm.need;
const mem = std.mem;
const meta = std.meta;

const blanks = " \t";

/// Registers of one kind: a vector or a scalar in a vector register.
const Kind = struct { size: u2, scalar: bool, q: bool };
const Part = struct { n: u32, k: Kind };

fn part(s: []const u8) Error!Part {
    const r = arm.register(s) orelse return error.InvalidOperands;
    return switch (r.kind) {
        .vector => |v| .{ .n = r.n, .k = .{ .size = v.size, .scalar = false, .q = v.q } },
        .fp => |f| if (f == .q)
            error.InvalidOperands
        else
            .{ .n = r.n, .k = .{ .size = @intCast(@backingInt(f)), .scalar = true, .q = false } },
        else => error.InvalidOperands,
    };
}

/// The bits that tell a scalar form and a whole register.
fn form(k: Kind) u32 {
    return if (k.scalar) 0x50000000 else @as(u32, @intFromBool(k.q)) << 30;
}

/// Bit `n` of `sizes` allows vectors with elements of `1 << n` bytes, and of `scalars` a scalar.
const Row = struct { []const u8, u32, u4, u4 };

/// `op d, n, m`, all alike.
const three = [_]Row{
    .{ "shadd", 0x0e200400, 7, 0 },    .{ "uhadd", 0x2e200400, 7, 0 },    .{ "srhadd", 0x0e201400, 7, 0 },
    .{ "urhadd", 0x2e201400, 7, 0 },   .{ "shsub", 0x0e202400, 7, 0 },    .{ "uhsub", 0x2e202400, 7, 0 },
    .{ "sqadd", 0x0e200c00, 15, 15 },  .{ "uqadd", 0x2e200c00, 15, 15 },  .{ "sqsub", 0x0e202c00, 15, 15 },
    .{ "uqsub", 0x2e202c00, 15, 15 },  .{ "sshl", 0x0e204400, 15, 8 },    .{ "ushl", 0x2e204400, 15, 8 },
    .{ "sqshl", 0x0e204c00, 15, 15 },  .{ "uqshl", 0x2e204c00, 15, 15 },  .{ "srshl", 0x0e205400, 15, 8 },
    .{ "urshl", 0x2e205400, 15, 8 },   .{ "sqrshl", 0x0e205c00, 15, 15 }, .{ "uqrshl", 0x2e205c00, 15, 15 },
    .{ "sabd", 0x0e207400, 7, 0 },     .{ "uabd", 0x2e207400, 7, 0 },     .{ "saba", 0x0e207c00, 7, 0 },
    .{ "uaba", 0x2e207c00, 7, 0 },     .{ "smaxp", 0x0e20a400, 7, 0 },    .{ "sminp", 0x0e20ac00, 7, 0 },
    .{ "umaxp", 0x2e20a400, 7, 0 },    .{ "uminp", 0x2e20ac00, 7, 0 },    .{ "sqdmulh", 0x0e20b400, 6, 6 },
    .{ "sqrdmulh", 0x2e20b400, 6, 6 }, .{ "sqrdmlah", 0x2e008400, 6, 6 }, .{ "sqrdmlsh", 0x2e008c00, 6, 6 },
    .{ "pmul", 0x2e209c00, 1, 0 },     .{ "add", 0x0e208400, 15, 8 },     .{ "sub", 0x2e208400, 15, 8 },
    .{ "cmeq", 0x2e208c00, 15, 8 },    .{ "cmtst", 0x0e208c00, 15, 8 },   .{ "cmgt", 0x0e203400, 15, 8 },
    .{ "cmge", 0x0e203c00, 15, 8 },    .{ "cmhi", 0x2e203400, 15, 8 },    .{ "cmhs", 0x2e203c00, 15, 8 },
};
/// The same for floats. Halves have an encoding of their own, made from this one.
const threeFloats = [_]Row{
    .{ "fmulx", 0x0e20dc00, 14, 14 },  .{ "frecps", 0x0e20fc00, 14, 14 }, .{ "frsqrts", 0x0ea0fc00, 14, 14 },
    .{ "facge", 0x2e20ec00, 14, 14 },  .{ "facgt", 0x2ea0ec00, 14, 14 },  .{ "fabd", 0x2ea0d400, 14, 14 },
    .{ "fmaxnmp", 0x2e20c400, 14, 0 }, .{ "fminnmp", 0x2ea0c400, 14, 0 }, .{ "fmaxp", 0x2e20f400, 14, 0 },
    .{ "fminp", 0x2ea0f400, 14, 0 },   .{ "famax", 0x0ea0dc00, 14, 0 },   .{ "famin", 0x2ea0dc00, 14, 0 },
    .{ "fscale", 0x2ea0fc00, 14, 0 },  .{ "fcmeq", 0x0e20e400, 14, 14 },  .{ "fcmge", 0x2e20e400, 14, 14 },
    .{ "fcmgt", 0x2ea0e400, 14, 14 },
};
/// Names for a comparison with its sources in the other order.
const swapped = [_]struct { []const u8, []const u8 }{
    .{ "cmle", "cmge" },   .{ "cmlt", "cmgt" },   .{ "cmls", "cmhs" },   .{ "cmlo", "cmhi" },
    .{ "fcmle", "fcmge" }, .{ "fcmlt", "fcmgt" }, .{ "facle", "facge" }, .{ "faclt", "facgt" },
};
/// `op d, n, #0`, and `#0.0` for floats.
const zeros = [_]Row{
    .{ "cmgt", 0x0e208800, 15, 8 }, .{ "cmeq", 0x0e209800, 15, 8 }, .{ "cmlt", 0x0e20a800, 15, 8 },
    .{ "cmge", 0x2e208800, 15, 8 }, .{ "cmle", 0x2e209800, 15, 8 },
};
const zeroFloats = [_]Row{
    .{ "fcmgt", 0x0ea0c800, 14, 14 }, .{ "fcmeq", 0x0ea0d800, 14, 14 }, .{ "fcmlt", 0x0ea0e800, 14, 14 },
    .{ "fcmge", 0x2ea0c800, 14, 14 }, .{ "fcmle", 0x2ea0d800, 14, 14 },
};
/// `op d, n, m[i]`.
const byElement = [_]Row{
    .{ "fmla", 0x0f001000, 14, 0 },  .{ "fmls", 0x0f005000, 14, 0 }, .{ "fmul", 0x0f009000, 14, 0 },
    .{ "fmulx", 0x2f009000, 14, 0 }, .{ "mul", 0x0f008000, 6, 0 },   .{ "mla", 0x2f000000, 6, 0 },
    .{ "mls", 0x2f004000, 6, 0 },
};
/// `op d, n`, alike.
const two = [_]Row{
    .{ "cls", 0x0e204800, 7, 0 },      .{ "clz", 0x2e204800, 7, 0 },     .{ "suqadd", 0x0e203800, 15, 15 },
    .{ "usqadd", 0x2e203800, 15, 15 }, .{ "sqabs", 0x0e207800, 15, 15 }, .{ "sqneg", 0x2e207800, 15, 15 },
    .{ "abs", 0x0e20b800, 15, 8 },     .{ "neg", 0x2e20b800, 15, 8 },    .{ "urecpe", 0x0e21c800, 4, 0 },
    .{ "ursqrte", 0x2e21c800, 4, 0 },
};
const twoFloats = [_]Row{
    .{ "frecpe", 0x0ea1d800, 14, 14 },  .{ "frsqrte", 0x2ea1d800, 14, 14 }, .{ "frecpx", 0x0ea1f800, 0, 14 },
    .{ "fcvtns", 0x0e21a800, 14, 14 },  .{ "fcvtnu", 0x2e21a800, 14, 14 },  .{ "fcvtps", 0x0ea1a800, 14, 14 },
    .{ "fcvtpu", 0x2ea1a800, 14, 14 },  .{ "fcvtms", 0x0e21b800, 14, 14 },  .{ "fcvtmu", 0x2e21b800, 14, 14 },
    .{ "fcvtzs", 0x0ea1b800, 14, 14 },  .{ "fcvtzu", 0x2ea1b800, 14, 14 },  .{ "fcvtas", 0x0e21c800, 14, 14 },
    .{ "fcvtau", 0x2e21c800, 14, 14 },  .{ "scvtf", 0x0e21d800, 14, 14 },   .{ "ucvtf", 0x2e21d800, 14, 14 },
    .{ "frint32z", 0x0e21e800, 12, 0 }, .{ "frint32x", 0x2e21e800, 12, 0 }, .{ "frint64z", 0x0e21f800, 12, 0 },
    .{ "frint64x", 0x2e21f800, 12, 0 },
};
/// Scalar roundings to an integer that fits 32 or 64 bits.
const rounds = [_]struct { []const u8, u32 }{
    .{ "frint32z", 0x1e284000 },
    .{ "frint32x", 0x1e28c000 },
    .{ "frint64z", 0x1e294000 },
    .{ "frint64x", 0x1e29c000 },
};
/// Sums of neighbours in twice the size. The sizes are of the source.
const pairs = [_]Row{
    .{ "saddlp", 0x0e202800, 7, 0 }, .{ "uaddlp", 0x2e202800, 7, 0 }, .{ "sadalp", 0x0e206800, 7, 0 },
    .{ "uadalp", 0x2e206800, 7, 0 },
};
/// To half the size, which the sizes are of. With `2` after the name, into the upper half.
const narrows = [_]Row{
    .{ "xtn", 0x0e212800, 7, 0 },    .{ "sqxtn", 0x0e214800, 7, 7 },  .{ "uqxtn", 0x2e214800, 7, 7 },
    .{ "sqxtun", 0x2e212800, 7, 7 }, .{ "fcvtxn", 0x2e216800, 4, 4 },
};
const narrowPairs = [_]Row{
    .{ "addhn", 0x0e204000, 7, 0 },  .{ "raddhn", 0x2e204000, 7, 0 }, .{ "subhn", 0x0e206000, 7, 0 },
    .{ "rsubhn", 0x2e206000, 7, 0 },
};
const narrowShifts = [_]Row{
    .{ "shrn", 0x0f008400, 7, 0 },    .{ "rshrn", 0x0f008c00, 7, 0 },    .{ "sqshrn", 0x0f009400, 7, 7 },
    .{ "uqshrn", 0x2f009400, 7, 7 },  .{ "sqrshrn", 0x0f009c00, 7, 7 },  .{ "uqrshrn", 0x2f009c00, 7, 7 },
    .{ "sqshrun", 0x2f008400, 7, 7 }, .{ "sqrshrun", 0x2f008c00, 7, 7 },
};
/// Products in twice the size of the factors, which the sizes are of.
const widens = [_]Row{
    .{ "sqdmull", 0x0e20d000, 6, 6 }, .{ "sqdmlal", 0x0e209000, 6, 6 }, .{ "sqdmlsl", 0x0e20b000, 6, 6 },
    .{ "pmull", 0x0e20e000, 1, 0 },
};
/// Shifts by a constant. An encoding with bit 14 set, or of these names, counts up from the size.
const shifts = [_]struct { Row, enum { left, right } }{
    .{ .{ "shl", 0x0f005400, 15, 8 }, .left },
    .{ .{ "sli", 0x2f005400, 15, 8 }, .left },
    .{ .{ "sqshl", 0x0f007400, 15, 15 }, .left },
    .{ .{ "uqshl", 0x2f007400, 15, 15 }, .left },
    .{ .{ "sqshlu", 0x2f006400, 15, 15 }, .left },
    .{ .{ "sri", 0x2f004400, 15, 8 }, .right },
    .{ .{ "sshr", 0x0f000400, 15, 8 }, .right },
    .{ .{ "ushr", 0x2f000400, 15, 8 }, .right },
    .{ .{ "srshr", 0x0f002400, 15, 8 }, .right },
    .{ .{ "urshr", 0x2f002400, 15, 8 }, .right },
    .{ .{ "ssra", 0x0f001400, 15, 8 }, .right },
    .{ .{ "usra", 0x2f001400, 15, 8 }, .right },
    .{ .{ "srsra", 0x0f003400, 15, 8 }, .right },
    .{ .{ "ursra", 0x2f003400, 15, 8 }, .right },
    .{ .{ "fcvtzs", 0x0f00fc00, 14, 14 }, .right },
    .{ .{ "fcvtzu", 0x2f00fc00, 14, 14 }, .right },
    .{ .{ "scvtf", 0x0f00e400, 14, 14 }, .right },
    .{ .{ "ucvtf", 0x2f00e400, 14, 14 }, .right },
};
/// Between a general register and a number with so many bits after the point.
const fixed = [_]struct { []const u8, u32 }{
    .{ "fcvtzs", 0x1e180000 },
    .{ "fcvtzu", 0x1e190000 },
    .{ "scvtf", 0x1e020000 },
    .{ "ucvtf", 0x1e030000 },
};
/// A whole vector to a scalar of its elements' size, or of twice that.
const across = [_]struct { Row, u1 }{
    .{ .{ "saddlv", 0x0e303800, 7, 0 }, 1 }, .{ .{ "uaddlv", 0x2e303800, 7, 0 }, 1 },
    .{ .{ "smaxv", 0x0e30a800, 7, 0 }, 0 },  .{ .{ "umaxv", 0x2e30a800, 7, 0 }, 0 },
    .{ .{ "sminv", 0x0e31a800, 7, 0 }, 0 },  .{ .{ "uminv", 0x2e31a800, 7, 0 }, 0 },
    .{ .{ "addv", 0x0e31b800, 7, 0 }, 0 },
};
/// The float ones have halves or four singles; of two elements there are the pairwise forms below.
const acrossFloats = [_]struct { []const u8, u32 }{
    .{ "fmaxnmv", 0x0e30c800 },
    .{ "fminnmv", 0x0eb0c800 },
    .{ "fmaxv", 0x0e30f800 },
    .{ "fminv", 0x0eb0f800 },
};
const pairFloats = [_]struct { []const u8, u32 }{
    .{ "faddp", 0x7e30d800 },   .{ "fmaxp", 0x7e30f800 }, .{ "fmaxnmp", 0x7e30c800 }, .{ "fminp", 0x7eb0f800 },
    .{ "fminnmp", 0x7eb0c800 },
};
/// Four bytes, or for the matrix ones eight, to each 32-bit element.
const dots = [_]struct { []const u8, u32, bool }{
    .{ "sdot", 0x0e809400, false }, .{ "udot", 0x2e809400, false }, .{ "usdot", 0x0e809c00, false },
    .{ "smmla", 0x0e80a400, true }, .{ "ummla", 0x2e80a400, true }, .{ "usmmla", 0x0e80ac00, true },
};
const mixes = [_]struct { []const u8, u32 }{
    .{ "sm3tt1a", 0xce408000 },
    .{ "sm3tt1b", 0xce408400 },
    .{ "sm3tt2a", 0xce408800 },
    .{ "sm3tt2b", 0xce408c00 },
};

fn allowed(x: Row, k: Kind) Error!void {
    try need((if (k.scalar) x[3] else x[2]) >> k.size & 1 != 0 and (k.scalar or k.size != 3 or k.q));
}

/// The float encoding of a size.
fn sized(base: u32, k: Kind, comptime operands: enum { two, three }) u32 {
    if (k.size == 1) return if (operands == .two) base | 0x00580000 else base & ~@as(u32, 0x0020c000) | 0x00400000;
    return base | @as(u32, k.size & 1) << 22;
}

fn same(ops: []const []const u8, count: usize) Error![3]Part {
    try need(ops.len == count);
    var r: [3]Part = undefined;
    for (ops, r[0..count]) |s, *p| {
        p.* = try part(s);
        try need(meta.eql(p.k, r[0].k));
    }
    return r;
}

/// Half as many elements of twice the size.
fn doubled(small: Kind, large: Kind) bool {
    if (small.size == 3 or large.size != small.size + 1 or small.scalar != large.scalar) return false;
    return small.scalar or large.q;
}

pub fn encode(name: []const u8, ops: []const []const u8) Error!?u32 {
    if (ops[0].len > 2 and ops[0][0] == '{') return structures(name, ops);
    const first = arm.register(ops[0]) orelse return null;
    if (first.kind == .gp) {
        if (eql(u8, name, "fjcvtzs")) {
            try need(ops.len == 2 and first.kind.gp == .w);
            const n = try part(ops[1]);
            try need(n.k.scalar and n.k.size == 3);
            return 0x1e7e0000 | n.n << 5 | first.n;
        }
        if (ops.len == 3 and mem.startsWith(u8, name, "fcvtz")) return point(name, first, ops[1], ops[2], first);
        return null;
    }
    if (first.kind != .vector and first.kind != .fp) return null;
    if (first.kind == .fp and first.kind.fp == .q) return null;
    if (ops.len == 3 and first.kind == .fp and mem.endsWith(u8, name, "cvtf")) {
        if (arm.register(ops[1])) |s| if (s.kind == .gp) return point(name, first, ops[0], ops[2], s);
    }
    const immediate = ops.len == 3 and arm.register(ops[2]) == null;

    if (ops.len == 3 and !immediate) {
        const last = arm.register(ops[2]).?;
        for (swapped) |x| {
            if (eql(u8, name, x[0])) {
                // LLVM has no such name for a single half.
                try need(first.kind != .fp or first.kind.fp != .h);
                return encode(x[1], &.{ ops[0], ops[2], ops[1] });
            }
        }
        if (last.kind == .part) {
            for (byElement) |x| {
                if (eql(u8, name, x[0])) {
                    const r = try same(ops[0..2], 2);
                    const k = r[0].k;
                    try need(!k.scalar and k.size == last.kind.part.size and (k.size != 3 or k.q));
                    try allowed(x, k);
                    const i: u32 = last.kind.part.index;
                    // Four bits name the register of a half.
                    try need(k.size != 1 or last.n < 16);
                    const at = switch (k.size) {
                        0 => unreachable,
                        1 => (i >> 2) << 11 | (i & 3) << 20,
                        2 => (i >> 1) << 11 | (i & 1) << 21,
                        3 => i << 11,
                    };
                    const size: u32 = if (name[0] == 'f' and k.size == 1) 0 else k.size;
                    return x[1] | form(k) | size << 22 | at | @as(u32, last.n) << 16 | r[1].n << 5 | r[0].n;
                }
            }
        }
        for (three) |x| {
            if (eql(u8, name, x[0])) {
                const r = try same(ops, 3);
                try allowed(x, r[0].k);
                return x[1] | form(r[0].k) | @as(u32, r[0].k.size) << 22 | r[2].n << 16 | r[1].n << 5 | r[0].n;
            }
        }
        for (threeFloats) |x| {
            if (eql(u8, name, x[0])) {
                const r = try same(ops, 3);
                try allowed(x, r[0].k);
                return sized(x[1], r[0].k, .three) | form(r[0].k) | r[2].n << 16 | r[1].n << 5 | r[0].n;
            }
        }
        for (dots) |x| {
            if (eql(u8, name, x[0])) {
                const d = try part(ops[0]);
                const n = try part(ops[1]);
                const m = try part(ops[2]);
                const bytes: Kind = .{ .size = 0, .scalar = false, .q = d.k.q };
                try need(!d.k.scalar and
                    d.k.size == 2 and
                    (d.k.q or !x[2]) and
                    meta.eql(n.k, bytes) and
                    meta.eql(m.k, bytes));
                return x[1] | form(d.k) | m.n << 16 | n.n << 5 | d.n;
            }
        }
        for (mixes) |x| {
            if (eql(u8, name, x[0])) {
                const d = try part(ops[0]);
                const n = try part(ops[1]);
                const m = arm.register(ops[2]).?;
                const words: Kind = .{ .size = 2, .scalar = false, .q = true };
                try need(meta.eql(d.k, words) and meta.eql(n.k, words) and m.kind == .part and m.kind.part.size == 2);
                return x[1] | @as(u32, m.n) << 16 | @as(u32, m.kind.part.index) << 12 | n.n << 5 | d.n;
            }
        }
        if (try wide(name, ops)) |w| return w;
        if (eql(u8, name, "tbl") or eql(u8, name, "tbx")) return try table(ops, name[2] == 'x');
    }
    if (ops.len == 2) {
        for (rounds) |x| {
            if (first.kind == .fp and eql(u8, name, x[0])) {
                const r = try same(ops, 2);
                try need(r[0].k.size >= 2);
                return x[1] | @as(u32, r[0].k.size & 1) << 22 | r[1].n << 5 | r[0].n;
            }
        }
        for (two) |x| {
            if (eql(u8, name, x[0])) {
                const r = try same(ops, 2);
                try allowed(x, r[0].k);
                return x[1] | form(r[0].k) | @as(u32, r[0].k.size) << 22 | r[1].n << 5 | r[0].n;
            }
        }
        for (twoFloats) |x| {
            if (eql(u8, name, x[0])) {
                // A conversion with a general register is another instruction.
                const source = arm.register(ops[1]) orelse return error.InvalidOperands;
                if (source.kind == .gp) return null;
                const r = try same(ops, 2);
                try allowed(x, r[0].k);
                return sized(x[1], r[0].k, .two) | form(r[0].k) | r[1].n << 5 | r[0].n;
            }
        }
        for (pairs) |x| {
            if (eql(u8, name, x[0])) {
                const d = try part(ops[0]);
                const n = try part(ops[1]);
                try allowed(x, n.k);
                try need(!d.k.scalar and d.k.size == n.k.size + 1 and d.k.q == n.k.q);
                return x[1] | form(n.k) | @as(u32, n.k.size) << 22 | n.n << 5 | d.n;
            }
        }
        for (across) |x| {
            if (eql(u8, name, x[0][0])) {
                const d = try part(ops[0]);
                const n = try part(ops[1]);
                try allowed(x[0], n.k);
                try need(d.k.scalar and !n.k.scalar and d.k.size == n.k.size + x[1] and (n.k.size != 2 or n.k.q));
                return x[0][1] | form(n.k) | @as(u32, n.k.size) << 22 | n.n << 5 | d.n;
            }
        }
        for (acrossFloats) |x| {
            if (eql(u8, name, x[0])) {
                const d = try part(ops[0]);
                const n = try part(ops[1]);
                try need(d.k.scalar and
                    !n.k.scalar and
                    d.k.size == n.k.size and
                    (n.k.size == 1 or (n.k.size == 2 and n.k.q)));
                return x[1] | form(n.k) | @as(u32, @intFromBool(n.k.size == 2)) << 29 | n.n << 5 | d.n;
            }
        }
        for (pairFloats) |x| {
            if (first.kind == .fp and eql(u8, name, x[0])) {
                const d = try part(ops[0]);
                const n = try part(ops[1]);
                try need(!n.k.scalar and d.k.size == n.k.size and n.k.size >= 2 and n.k.q == (n.k.size == 3));
                return x[1] | @as(u32, n.k.size & 1) << 22 | n.n << 5 | d.n;
            }
        }
        if (first.kind == .fp and eql(u8, name, "addp")) {
            const d = try part(ops[0]);
            const n = try part(ops[1]);
            try need(d.k.size == 3 and meta.eql(n.k, Kind{ .size = 3, .scalar = false, .q = true }));
            return 0x5ef1b800 | n.n << 5 | d.n;
        }
    }
    if (try narrow(name, ops, immediate)) |w| return w;
    if (immediate) {
        for (zeros) |x| {
            if (eql(u8, name, x[0])) {
                const r = try same(ops[0..2], 2);
                try allowed(x, r[0].k);
                try need(try arm.number(ops[2]) == 0);
                return x[1] | form(r[0].k) | @as(u32, r[0].k.size) << 22 | r[1].n << 5 | r[0].n;
            }
        }
        for (zeroFloats) |x| {
            if (eql(u8, name, x[0])) {
                const r = try same(ops[0..2], 2);
                try allowed(x, r[0].k);
                try need(arm.isZero(ops[2]));
                return sized(x[1], r[0].k, .two) | form(r[0].k) | r[1].n << 5 | r[0].n;
            }
        }
    }
    if (immediate) {
        for (shifts) |entry| {
            const x = entry[0];
            if (!eql(u8, name, x[0])) continue;
            const d = try part(ops[0]);
            const n = try part(ops[1]);
            try need(meta.eql(d.k, n.k));
            try allowed(x, d.k);
            const bits = @as(u32, 8) << d.k.size;
            const v = try arm.unsigned(ops[2], 7);
            try need(if (entry[1] == .left) v < bits else v >= 1 and v <= bits);
            return x[1] | form(d.k) | (if (entry[1] == .left) bits + v else 2 * bits - v) << 16 | n.n << 5 | d.n;
        }
    }
    const turn = eql(u8, name, "fcmla");
    if (turn or eql(u8, name, "fcadd")) {
        try need(ops.len == 4);
        const r = try same(ops[0..3], 3);
        try need(!r[0].k.scalar and r[0].k.size != 0 and (r[0].k.size != 3 or r[0].k.q));
        const degrees = try arm.unsigned(ops[3], 9);
        try need(degrees % 90 == 0 and degrees < 360 and (turn or degrees % 180 == 90));
        const base: u32 = if (turn) 0x2e00c400 | degrees / 90 << 11 else 0x2e00e400 | degrees / 180 << 12;
        return base | form(r[0].k) | @as(u32, r[0].k.size) << 22 | r[2].n << 16 | r[1].n << 5 | r[0].n;
    }
    const xar = eql(u8, name, "xar");
    if (xar or eql(u8, name, "sm3ss1")) {
        try need(ops.len == 4);
        const r = try same(ops[0..3], 3);
        try need(!r[0].k.scalar and r[0].k.q and r[0].k.size == @as(u2, if (xar) 3 else 2));
        const last = if (xar) try arm.unsigned(ops[3], 6) else (try same(&.{ ops[0], ops[3] }, 2))[1].n;
        return @as(u32, if (xar) 0xce800000 else 0xce400000) | r[2].n << 16 | last << 10 | r[1].n << 5 | r[0].n;
    }
    return null;
}

/// `w0, s1, #n` and `s0, w1, #n`.
fn point(name: []const u8, first: arm.Reg, float: []const u8, bits: []const u8, int: arm.Reg) Error!?u32 {
    for (fixed) |x| {
        if (eql(u8, name, x[0])) {
            const f = arm.register(float) orelse return error.InvalidOperands;
            const wide_ = int.kind.gp == .x;
            const n = try arm.unsigned(bits, 7);
            try need(n >= 1 and n <= @as(u32, if (wide_) 64 else 32));
            const source = if (first.kind == .gp) f else int;
            return x[1] |
                @as(u32, @intFromBool(wide_)) << 31 |
                try arm.precision(f) << 22 |
                (64 - n) << 10 |
                @as(u32, source.n) << 5 |
                first.n;
        }
    }
    return null;
}

/// Each factor half as large as the result.
fn wide(name: []const u8, ops: []const []const u8) Error!?u32 {
    if (eql(u8, name, "pmull") and mem.endsWith(u8, ops[0], ".1q")) {
        const n = try same(ops[1..], 2);
        const d = arm.register(ops[0][0 .. ops[0].len - 3]) orelse return error.InvalidOperands;
        try need(d.kind == .whole and meta.eql(n[0].k, Kind{ .size = 3, .scalar = false, .q = false }));
        return 0x0ee0e000 | n[1].n << 16 | n[0].n << 5 | d.n;
    }
    for (widens) |x| {
        const upper = mem.endsWith(u8, name, "2");
        if (!eql(u8, name[0 .. name.len - @intFromBool(upper)], x[0])) continue;
        const d = try part(ops[0]);
        const n = try same(ops[1..], 2);
        try allowed(x, n[0].k);
        try need(doubled(n[0].k, d.k) and n[0].k.q == upper);
        return x[1] | form(n[0].k) | @as(u32, n[0].k.size) << 22 | n[1].n << 16 | n[0].n << 5 | d.n;
    }
    return null;
}

fn narrow(whole: []const u8, ops: []const []const u8, immediate: bool) Error!?u32 {
    const upper = mem.endsWith(u8, whole, "2");
    const name = whole[0 .. whole.len - @intFromBool(upper)];
    const rows: []const Row = if (immediate) &narrowShifts else if (ops.len == 2) &narrows else &narrowPairs;
    for (rows) |x| {
        if (eql(u8, name, x[0])) {
            try need(ops.len >= 2);
            const d = try part(ops[0]);
            const n = try part(ops[1]);
            try allowed(x, d.k);
            try need(doubled(d.k, n.k) and d.k.q == upper);
            const base = x[1] | form(d.k) | n.n << 5 | d.n;
            if (immediate) {
                const bits = @as(u32, 8) << d.k.size;
                const v = try arm.unsigned(ops[2], 6);
                try need(v >= 1 and v <= bits);
                return base | (2 * bits - v) << 16;
            }
            // The one float among them says which of its two sizes it narrows.
            const size = if (x[1] == 0x2e216800) @as(u32, 1) else d.k.size;
            if (ops.len == 2) return base | size << 22;
            const m = try part(ops[2]);
            try need(meta.eql(m.k, n.k));
            return base | size << 22 | m.n << 16;
        }
    }
    return null;
}

/// The registers between braces, one after another.
const List = struct { first: arm.Reg, count: u32 };

fn list(s: []const u8) Error!List {
    try need(s.len > 2 and s[0] == '{' and s[s.len - 1] == '}');
    const inner = mem.trim(u8, s[1 .. s.len - 1], blanks);
    var buffer: [5][]const u8 = undefined;
    if (mem.findScalar(u8, inner, '-')) |i| {
        const from = arm.register(mem.trim(u8, inner[0..i], blanks)) orelse return error.InvalidOperands;
        const to = arm.register(mem.trim(u8, inner[i + 1 ..], blanks)) orelse return error.InvalidOperands;
        const count = (@as(u32, to.n) + 32 - from.n & 31) + 1;
        try need(meta.eql(from.kind, to.kind) and count <= 4);
        return .{ .first = from, .count = count };
    }
    const all = try asmr.split(inner, &buffer);
    try need(all.len >= 1 and all.len <= 4);
    const first = arm.register(all[0]) orelse return error.InvalidOperands;
    for (all, 0..) |x, i| {
        const r = arm.register(x) orelse return error.InvalidOperands;
        try need(meta.eql(r.kind, first.kind) and r.n == (@as(usize, first.n) + i) & 31);
    }
    return .{ .first = first, .count = @intCast(all.len) };
}

fn table(ops: []const []const u8, keep: bool) Error!u32 {
    const d = try part(ops[0]);
    const m = try part(ops[2]);
    const l = try list(ops[1]);
    try need(!d.k.scalar and
        d.k.size == 0 and
        meta.eql(d.k, m.k) and
        l.first.kind == .vector and
        meta.eql(l.first.kind.vector, arm.Shape{ .size = 0, .q = true }));
    return 0x0e000000 |
        form(d.k) |
        m.n << 16 |
        (l.count - 1) << 13 |
        @as(u32, @intFromBool(keep)) << 12 |
        @as(u32, l.first.n) << 5 |
        d.n;
}

/// `ld2r {v0.4s, v1.4s}, [x0]` and `st2 {v0.s, v1.s}[1], [x0]`. Whole registers are the caller's.
fn structures(name: []const u8, ops: []const []const u8) Error!?u32 {
    if (name.len < 3 or name.len > 4) return null;
    const load = eql(u8, name[0..2], "ld");
    if (!load and !eql(u8, name[0..2], "st")) return null;
    const each = std.math.sub(u8, name[2], '0') catch return null;
    if (each < 1 or each > 4) return null;
    // Two and four go in pairs, and three and four have a bit of their own.
    const count = @as(u32, @intFromBool(each % 2 == 0)) << 21 | @as(u32, @intFromBool(each > 2)) << 13;
    if (name.len == 4) {
        if (!load or name[3] != 'r') return null;
        const l = try list(ops[0]);
        try need(l.first.kind == .vector and l.count == each);
        const v = l.first.kind.vector;
        return 0x0d40c000 |
            count |
            @as(u32, @intFromBool(v.q)) << 30 |
            @as(u32, v.size) << 10 |
            try arm.bare(ops[1..]) << 5 |
            l.first.n;
    }
    const open = mem.findScalarLast(u8, ops[0], '[') orelse return null;
    try need(ops[0][ops[0].len - 1] == ']');
    var registers = mem.trim(u8, ops[0][0..open], blanks);
    try need(registers.len > 2 and registers[registers.len - 1] == '}');
    registers = mem.trim(u8, registers[1 .. registers.len - 1], blanks);
    var buffer: [5][]const u8 = undefined;
    const all = try asmr.split(registers, &buffer);
    try need(all.len == each);
    var first: u32 = 0;
    const size: u2 = for (all, 0..) |s, i| {
        // An element is only a part of its register with a number after it.
        try need(s.len > 2 and s[s.len - 2] == '.' and s[s.len - 1] == all[0][all[0].len - 1]);
        const r = arm.register(s[0 .. s.len - 2]) orelse return error.InvalidOperands;
        try need(r.kind == .whole);
        if (i == 0) first = r.n else try need(r.n == first + i & 31);
        if (i + 1 == all.len) {
            break @intCast(mem.findScalar(u8, "bhsd", s[s.len - 1]) orelse return error.InvalidOperands);
        }
    } else unreachable;
    const index = try arm.unsigned(ops[0][open + 1 .. ops[0].len - 1], 4);
    try need(index < @as(u32, 16) >> size);
    // The number fills Q, S and the size bits from the top; what is left of the size tells a doubleword.
    const place = index << size;
    const opcode: u32 = switch (size) {
        0 => 0,
        1 => 0x4000,
        2 => 0x8000,
        3 => 0x8400,
    };
    return 0x0d000000 |
        opcode |
        count |
        @as(u32, @intFromBool(load)) << 22 |
        (place >> 3) << 30 |
        (place & 7) << 10 |
        try arm.bare(ops[1..]) << 5 |
        first;
}
