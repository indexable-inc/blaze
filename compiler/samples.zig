//! What the operations of the IR and the rules of the optimizer give for many values, one record a line, in hex.
//! `packages/proofs/BlazeIr/Compare.lean` reads it and checks that the meanings, under which Lean proves the rules,
//! are the meanings that the compiler has. `zig run samples.zig` here; `packages/proofs/formal-verification.md` has
//! the whole command.
//!
//! - `commutative OP` and `boolean OP`: what the matcher relies on.
//! - `op WIDTH OP b r..`: `a OP b` for 256 values of a, `-` where the operation is not allowed. At 8 bits these are
//!   all bytes. Wider they are `words WIDTH a..`, which stands before.
//! - `rule WIDTH LINE`, then `x y z A B C no`, or `x y z A B C left right` where the condition holds.
//! - `vectors`: from here on the operations are those on vectors and the words are their lanes.
const std = @import("std");
const ssa = @import("src/ir/ssa/mod.zig");
const rules = @import("src/ir/opt/rules.zig");
const vectors = @import("src/ir/opt/vector_rules.zig");
const Op = ssa.Op;
const Random = std.Random;
const math = std.math;

/// Every operation on two words that a rule may name. `ror32` reads half a word whatever the width, and no rule has it.
const words = blk: {
    var out: []const Op = &.{};
    for (std.enums.values(Op)) |op| {
        if (op.isBinary() and op != .ror32 and @tagName(op)[0] != 'f') out = out ++ .{op};
    }
    break :blk out;
};

const tries = 400;
/// A rule that its condition admits less often than this is not compared well, so the choice of values below is wrong.
const admitted_min = 12;

pub fn main(init: std.process.Init) !void {
    var buffer: [1 << 16]u8 = undefined;
    var file = std.Io.File.stdout().writer(init.io, &buffer);
    const out = &file.interface;
    @setEvalBranchQuota(1_000_000);
    inline for (words) |op| {
        if (op.isCommutative()) try out.print("commutative {t}\n", .{op});
        // The mask 1 beside `and` is a constant, about which `nothing` says nothing.
        if (op != .bit_and and rules.isBool(&nothing, op, 0, 0)) try out.print("boolean {t}\n", .{op});
    }
    inline for (.{ u8, u32, u64 }) |T| {
        const all = rules.samples(T);
        try out.print("words {d}", .{@bitSizeOf(T)});
        for (all) |a| try out.print(" {x}", .{a});
        try out.writeByte('\n');
        inline for (words) |op| {
            for (all) |b| {
                try out.print("op {d} {t} {x}", .{ @bitSizeOf(T), op, b });
                for (all) |a| if (binary(T, op, a, b)) |r| try out.print(" {x}", .{r}) else try out.writeAll(" -");
                try out.writeByte('\n');
            }
        }
    }
    var prng = Random.DefaultPrng.init(1);
    inline for (.{ u8, u32, u64 }) |T| {
        inline for (rules.rules) |rule| try compare(T, rule, prng.random(), out);
    }
    try out.writeAll("vectors\n");
    inline for (.{ u8, u16, u32, u64 }) |T| {
        const all = rules.samples(T);
        try out.print("words {d}", .{@bitSizeOf(T)});
        for (all) |a| try out.print(" {x}", .{a});
        try out.writeByte('\n');
        inline for (comptime std.enums.values(vectors.Head)) |head| {
            if (comptime exists(head, @bitSizeOf(T))) {
                for (all) |b| {
                    try out.print("op {d} {t} {x}", .{ @bitSizeOf(T), head, b });
                    // Different lanes beside each other, as an operation could mix them up.
                    const lanes = 16 / @sizeOf(T);
                    for (0..all.len / lanes) |i| {
                        const some = vectors.operate(
                            T,
                            head,
                            @bitCast(all[i * lanes ..][0..lanes].*),
                            vectors.splat(T, b),
                        );
                        for (0..lanes) |k| {
                            if (some) |r| {
                                try out.print(" {x}", .{@as([lanes]T, @bitCast(r))[k]});
                            } else {
                                try out.writeAll(" -");
                            }
                        }
                    }
                    try out.writeByte('\n');
                }
            }
        }
    }
    inline for (.{ u8, u16, u32, u64 }) |T| {
        inline for (vectors.rules ++ vectors.inverted_forms) |rule| {
            if (comptime spelled(rule.lhs, @bitSizeOf(T)) and spelled(rule.rhs, @bitSizeOf(T))) {
                try compareLanes(T, rule, prng.random(), out);
            }
        }
    }
    try out.writeAll("end\n");
    try out.flush();
}

/// At 64 bits the function that the interpreter and the folder call. It refuses what narrower words leave to the
/// caller.
fn binary(comptime T: type, comptime op: Op, a: T, b: T) ?T {
    if (T == u64) return ssa.meaning.binary(op, a, b);
    const least = @as(T, 1) << @bitSizeOf(T) - 1;
    switch (op) {
        .udiv, .urem => if (b == 0) return null,
        .sdiv => if (b == 0 or (a == least and b == math.maxInt(T))) return null,
        else => {},
    }
    return ssa.meaning.lanes(T, 1, op, .{a}, .{b})[0];
}

/// No machine compares lanes of 64 bits here, and `not` is not an operation.
fn exists(comptime head: vectors.Head, comptime bits: u8) bool {
    return head != .not and (head.numbers() or vectors.spelling(head, bits) != null);
}

fn spelled(comptime t: anytype, comptime bits: u8) bool {
    if (t == .leaf) return true;
    for (t.node.args) |arg| if (!spelled(arg, bits)) return false;
    return t.node.head == .not or exists(t.node.head, bits);
}

fn compare(comptime T: type, comptime rule: anytype, random: Random, out: *std.Io.Writer) !void {
    const V = @Vector(256, T);
    const w = @bitSizeOf(T);
    try out.print("rule {d} {s}\n", .{ w, rule.text });
    const all = rules.samples(T);
    var admitted: u32 = 0;
    for (0..tries) |_| {
        const x = pick(T, random, &all) & if (comptime rules.uses(rule.lhs, .f)) 1 else ~@as(T, 0);
        const y = pick(T, random, &all);
        const z = pick(T, random, &all);
        // Also a mask that has all bits but a few at one end.
        const end = random.uintLessThan(math.Log2Int(T), w - 1);
        const some = pick(T, random, &all) | switch (random.uintLessThan(u8, 4)) {
            0 => @as(T, math.maxInt(T)) << end,
            1 => @as(T, math.maxInt(T)) >> end,
            else => 0,
        };
        const a = field(T, comptime rules.isField(rule.lhs, .A), some);
        // Often the count that makes a whole turn together with A.
        const other = switch (random.uintLessThan(u8, 8)) {
            0...3 => w -% a,
            4 => end,
            else => pick(T, random, &all),
        };
        const b = field(T, comptime rules.isField(rule.lhs, .B), other);
        const c = field(T, comptime rules.isField(rule.lhs, .C), pick(T, random, &all));
        try out.print("{x} {x} {x} {x} {x} {x}", .{ x, y, z, a, b, c });
        if (rules.allowed(T, rule.when, a, b, c)) {
            admitted += 1;
            const l = rules.eval(T, rule.lhs, @as(V, @splat(x)), @splat(y), @splat(z), a, b, c);
            const r = rules.eval(T, rule.rhs, @as(V, @splat(x)), @splat(y), @splat(z), a, b, c);
            try out.print(" {x} {x}\n", .{ l[0], r[0] });
        } else try out.writeAll(" no\n");
    }
    if (admitted < admitted_min) std.debug.panic("only {d} values meet the condition of {s}", .{ admitted, rule.text });
}

fn compareLanes(comptime T: type, comptime rule: anytype, random: Random, out: *std.Io.Writer) !void {
    const w = @bitSizeOf(T);
    try out.print("rule {d} {s}\n", .{ w, rule.text });
    const all = rules.samples(T);
    var admitted: u32 = 0;
    for (0..tries) |_| {
        const x = if (comptime vectors.uses(rule.lhs, .m)) @as(T, 0) -% random.int(u1) else pick(T, random, &all);
        const y = pick(T, random, &all);
        const a = pick(T, random, &all);
        const b = switch (random.uintLessThan(u8, 4)) {
            0, 1 => w -% a,
            2 => a | pick(T, random, &all),
            else => pick(T, random, &all),
        };
        try out.print("{x} {x} 0 {x} {x} 0", .{ x, y, a, b });
        if (vectors.allowed(rule.when, w, a, b)) {
            admitted += 1;
            const l = vectors.eval(T, rule.lhs, vectors.splat(T, x), vectors.splat(T, y), a, b);
            const r = vectors.eval(T, rule.rhs, vectors.splat(T, x), vectors.splat(T, y), a, b);
            for ([_]?[2]u64{ l, r }) |side| {
                if (side) |v| try out.print(" {x}", .{@as(T, @truncate(v[0]))}) else try out.writeAll(" -");
            }
            try out.writeByte('\n');
        } else try out.writeAll(" no\n");
    }
    if (admitted < admitted_min) std.debug.panic("only {d} values meet the condition of {s}", .{ admitted, rule.text });
}

/// A count of a shift, a small number, a power of two or its neighbours, or any word.
fn pick(comptime T: type, random: Random, all: *const [256]T) T {
    const w = @bitSizeOf(T);
    return switch (random.uintLessThan(u8, 8)) {
        0, 1 => random.uintLessThan(T, w),
        2 => w - 1,
        3 => random.uintLessThan(T, 4),
        4 => @as(T, 1) << random.int(math.Log2Int(T)),
        5 => random.int(T),
        else => all[random.int(u8)],
    };
}

fn field(comptime T: type, comptime is: bool, v: T) T {
    return if (is) v & math.maxInt(@Int(.unsigned, @bitSizeOf(T) / 2)) else v;
}

const none = @FieldType(rules.Facts, "is_const"){ .words = &.{}, .bit_len = 0 };
const nothing = rules.Facts{
    .ops = &.{},
    .tys = &.{},
    .lhs = &.{},
    .rhs = &.{},
    .aux = &.{},
    .is_const = none,
    .is_bool = none,
    .values = &.{},
};
