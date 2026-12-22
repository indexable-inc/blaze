//! Every algebraic rewrite of the scalar pass, one per line. The left side is
//! the matcher and the right side is the builder, so a rewrite that is not in
//! this table has no code. The test below evaluates both sides of each line.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const l1 = @import("../../l1_frontier.zig");
const Op = ssa.Op;
const Id = ssa.ValueId;
const NONE = ssa.NONE;

/// `x y` any value, `f` a value known to be 0 or 1, `A B` constants. Lower
/// lines see what an upper line left. Guards name the words' width W.
const table = .{
    .{ "(sub x x)", "0" },
    .{ "(subs_b x x)", "0" },
    .{ "(bit_xor x x)", "0" },
    .{ "(bit_and x x)", "x" },
    .{ "(bit_or x x)", "x" },
    .{ "(add (shl x A) (shl x A))", "(shl x A+1)", "A+1<W" },
    .{ "(add x x)", "(shl x 1)" },

    .{ "(add x 0)", "x" },
    .{ "(sub x 0)", "x" },
    .{ "(bit_or x 0)", "x" },
    .{ "(bit_xor x 0)", "x" },
    .{ "(shl x 0)", "x" },
    .{ "(lsr x 0)", "x" },
    .{ "(asr x 0)", "x" },
    .{ "(bit_and x 0)", "0" },
    .{ "(bit_and x ones)", "x" },
    .{ "(mul x 0)", "0" },
    .{ "(mul x 1)", "x" },
    .{ "(mul x A)", "(shl x log2A)", "pow2(A)" },
    .{ "(udiv x 1)", "x" },
    .{ "(udiv x A)", "(lsr x log2A)", "pow2(A)" },
    .{ "(sdiv x 1)", "x" },
    .{ "(urem x 1)", "0" },
    .{ "(urem x A)", "(bit_and x A-1)", "pow2(A)" },

    .{ "(bit_and (bit_and x A) B)", "(bit_and x A&B)" },
    .{ "(shl (shl x A) B)", "(shl x A+B)", "A+B<W" },
    .{ "(lsr (lsr x A) B)", "(lsr x A+B)", "A+B<W" },
    .{ "(shl (shl x A) B)", "0", "A,B<W<=A+B" },
    .{ "(lsr (lsr x A) B)", "0", "A,B<W<=A+B" },
    // Opposite rotations.
    .{ "(bit_or (shl (bit_or (shl x A) (lsr x B)) B) (lsr (bit_or (shl x A) (lsr x B)) A))", "x", "A+B=W" },

    // A test of the top bit is a signed comparison with zero.
    .{ "(cmp_ne (bit_and x sign) 0)", "(cmp_lt x 0)" },
    .{ "(cmp_eq (bit_and x sign) 0)", "(cmp_le 0 x)" },
    // Every set bit of x & A also occurs in A.
    .{ "(cmp_ult (bit_and x A) B)", "1", "A<B" },
    .{ "(cmp_ule (bit_and x A) B)", "1", "A<=B" },
    .{ "(cmp_ult x 0)", "0" },
    .{ "(cmp_ule 0 x)", "1" },
    .{ "(cmp_ult 0 x)", "(cmp_ne x 0)" },
    .{ "(cmp_ule x 0)", "(cmp_eq x 0)" },
    .{ "(cmp_eq f 1)", "f" },
    .{ "(cmp_ne f 0)", "f" },
    // Floating-point comparisons have no such complements: NaN.
    .{ "(cmp_eq (cmp_eq x y) 0)", "(cmp_ne x y)" },
    .{ "(cmp_eq (cmp_ne x y) 0)", "(cmp_eq x y)" },
    .{ "(cmp_eq (cmp_lt x y) 0)", "(cmp_le y x)" },
    .{ "(cmp_eq (cmp_le x y) 0)", "(cmp_lt y x)" },
    .{ "(cmp_eq (cmp_ult x y) 0)", "(cmp_ule y x)" },
    .{ "(cmp_eq (cmp_ule x y) 0)", "(cmp_ult y x)" },
    .{ "(cmp_ne (cmp_eq x y) 1)", "(cmp_ne x y)" },
    .{ "(cmp_ne (cmp_ne x y) 1)", "(cmp_eq x y)" },
    .{ "(cmp_ne (cmp_lt x y) 1)", "(cmp_le y x)" },
    .{ "(cmp_ne (cmp_le x y) 1)", "(cmp_lt y x)" },
    .{ "(cmp_ne (cmp_ult x y) 1)", "(cmp_ule y x)" },
    .{ "(cmp_ne (cmp_ule x y) 1)", "(cmp_ult y x)" },
    .{ "(cmp_eq x x)", "1" },
    .{ "(cmp_le x x)", "1" },
    .{ "(cmp_ule x x)", "1" },
    .{ "(cmp_ne x x)", "0" },
    .{ "(cmp_lt x x)", "0" },
    .{ "(cmp_ult x x)", "0" },
};

const Leaf = enum { x, y, f, A, B, @"0", @"1", ones, sign, log2A, @"A-1", @"A+1", @"A+B", @"A&B" };
const Guard = enum { always, @"pow2(A)", @"A+1<W", @"A+B<W", @"A,B<W<=A+B", @"A+B=W", @"A<B", @"A<=B" };
const Term = union(enum) { leaf: Leaf, op: struct { op: Op, l: *const Term, r: *const Term } };
const Rule = struct { text: []const u8, lhs: Term, rhs: Term, when: Guard };

const rules = blk: {
    @setEvalBranchQuota(200_000);
    var out: [table.len]Rule = undefined;
    for (&out, table) |*r, line| {
        r.* = .{ .text = line[0], .lhs = parse(line[0]), .rhs = parse(line[1]), .when = if (line.len == 3) @field(Guard, line[2]) else .always };
        if (r.rhs == .op and (r.rhs.op.l.* != .leaf or r.rhs.op.r.* != .leaf)) @compileError("one instruction replaces one: " ++ line[1]);
    }
    break :blk out;
};

fn parse(comptime text: []const u8) Term {
    comptime {
        var at: usize = 0;
        const term = parseAt(text, &at);
        if (at != text.len) @compileError("trailing text: " ++ text);
        return term;
    }
}

fn parseAt(comptime text: []const u8, comptime at: *usize) Term {
    comptime {
        const nested = text[at.*] == '(';
        if (nested) at.* += 1;
        const start = at.*;
        while (at.* < text.len and text[at.*] != ' ' and text[at.*] != ')') at.* += 1;
        const word = text[start..at.*];
        if (!nested) return .{ .leaf = @field(Leaf, word) };
        at.* += 1;
        const l = parseAt(text, at);
        at.* += 1;
        const r = parseAt(text, at);
        if (text[at.*] != ')') @compileError("expected ): " ++ text);
        at.* += 1;
        return .{ .op = .{ .op = @field(Op, word), .l = &l, .r = &r } };
    }
}

/// Constants of a match at word type T.
fn constant(comptime T: type, comptime leaf: Leaf, a: T, b: T) T {
    return switch (leaf) {
        .@"0" => 0,
        .@"1" => 1,
        .ones => std.math.maxInt(T),
        .sign => @as(T, 1) << @bitSizeOf(T) - 1,
        .A => a,
        .B => b,
        .log2A => @ctz(a),
        .@"A-1" => a - 1,
        .@"A+1" => a + 1,
        .@"A+B" => a + b,
        .@"A&B" => a & b,
        .x, .y, .f => comptime unreachable,
    };
}

fn allowed(comptime T: type, when: Guard, a: T, b: T) bool {
    const w = @bitSizeOf(T);
    return switch (when) {
        .always => true,
        .@"pow2(A)" => @popCount(a) == 1,
        .@"A+1<W" => a < w - 1,
        .@"A+B<W" => a < w and b < w and a + b < w,
        .@"A,B<W<=A+B" => a < w and b < w and a + b >= w,
        .@"A+B=W" => a < w and b < w and a + b == w,
        .@"A<B" => a < b,
        .@"A<=B" => a <= b,
    };
}

/// What a binary integer operation means on each lane of words of type T.
/// Shift counts wrap at the width. A zero divisor is the caller's to refuse.
pub fn value(comptime T: type, comptime n: usize, comptime op: Op, a: @Vector(n, T), b: @Vector(n, T)) @Vector(n, T) {
    const w = @bitSizeOf(T);
    const V = @Vector(n, T);
    const S = @Vector(n, @Int(.signed, w));
    const count: @Vector(n, std.math.Log2Int(T)) = @truncate(b);
    const yes: V = @splat(1);
    const no: V = @splat(0);
    const sa: S = @bitCast(a);
    const sb: S = @bitCast(b);
    return switch (op) {
        .add => a +% b,
        .sub => a -% b,
        .mul => a *% b,
        .umulh => blk: {
            const D = @Vector(n, @Int(.unsigned, 2 * w));
            break :blk @truncate((@as(D, a) * @as(D, b)) >> @splat(w));
        },
        .adds_c => @select(T, a +% b < a, yes, no),
        .subs_b, .cmp_ult => @select(T, a < b, yes, no),
        .udiv => a / b,
        .sdiv => @bitCast(@divTrunc(sa, sb)),
        .urem => a % b,
        .bit_and => a & b,
        .bit_or => a | b,
        .bit_xor => a ^ b,
        .shl => a << count,
        .lsr => a >> count,
        .asr => @bitCast(sa >> count),
        .cmp_eq => @select(T, a == b, yes, no),
        .cmp_ne => @select(T, a != b, yes, no),
        .cmp_lt => @select(T, sa < sb, yes, no),
        .cmp_le => @select(T, sa <= sb, yes, no),
        .cmp_ule => @select(T, a <= b, yes, no),
        else => @compileError("no integer meaning: " ++ @tagName(op)),
    };
}

pub const Replacement = union(enum) {
    value: Id,
    constant: u64,
    op: struct { op: Op, l: Operand, r: Operand },
    /// An existing value, or a constant that the pass must materialise.
    pub const Operand = union(enum) { value: Id, constant: u64 };
};

/// What the pass knows about the function it reads.
pub const Facts = struct {
    ops: []const Op,
    tys: []const ssa.IrType,
    lhs: []const Id,
    rhs: []const Id,
    is_const: l1.DenseBitset,
    is_bool: l1.DenseBitset,
    values: []const u64,
};

const Match = struct {
    facts: *const Facts,
    x: Id = NONE,
    y: Id = NONE,
    a: Id = NONE,
    b: Id = NONE,

    fn bind(slot: *Id, id: Id) bool {
        if (slot.* == NONE) slot.* = id;
        return slot.* == id;
    }

    fn bindConstant(m: *const Match, slot: *Id, id: Id) bool {
        if (!m.facts.is_const.get(id)) return false;
        if (slot.* == NONE) slot.* = id;
        return m.facts.values[slot.*] == m.facts.values[id];
    }

    fn term(m: *Match, comptime t: Term, id: Id) bool {
        switch (t) {
            .leaf => |leaf| return switch (leaf) {
                .x => bind(&m.x, id),
                .y => bind(&m.y, id),
                .f => m.facts.is_bool.get(id) and bind(&m.x, id),
                .A => m.bindConstant(&m.a, id),
                .B => m.bindConstant(&m.b, id),
                .@"0", .@"1", .ones, .sign => m.facts.is_const.get(id) and m.facts.values[id] == comptime constant(u64, leaf, 0, 0),
                else => comptime unreachable,
            },
            .op => |node| {
                if (id >= m.facts.ops.len or m.facts.ops[id] != node.op) return false;
                if (comptime !node.op.isCompare()) if (m.facts.tys[id] != .u64) return false;
                return m.operands(node.op, node.l.*, node.r.*, m.facts.lhs[id], m.facts.rhs[id]);
            },
        }
    }

    fn operands(m: *Match, comptime op: Op, comptime l: Term, comptime r: Term, a: Id, b: Id) bool {
        const start = m.*;
        if (m.term(l, a) and m.term(r, b)) return true;
        // Constants already stand on the right.
        if (comptime op.isCommutative() and l == .op and r == .op) {
            m.* = start;
            return m.term(l, b) and m.term(r, a);
        }
        return false;
    }

    fn known(m: *const Match, id: Id) u64 {
        return if (id == NONE) 0 else m.facts.values[id];
    }

    fn result(m: *const Match, comptime leaf: Leaf, a: Id, b: Id) Replacement.Operand {
        switch (leaf) {
            .x, .f => return .{ .value = m.x },
            .y => return .{ .value = m.y },
            else => {},
        }
        const v = constant(u64, leaf, m.known(m.a), m.known(m.b));
        for ([_]Id{ a, b, m.a, m.b }) |id| {
            if (id != NONE and m.facts.is_const.get(id) and m.facts.values[id] == v) return .{ .value = id };
        }
        return .{ .constant = v };
    }
};

/// The first rule whose left side matches `op a b`.
pub fn apply(facts: *const Facts, op: Op, a: Id, b: Id) ?Replacement {
    @setEvalBranchQuota(20_000);
    switch (op) {
        inline else => |root| {
            inline for (rules) |rule| {
                if (comptime rule.lhs.op.op != root) continue;
                var m = Match{ .facts = facts };
                if (m.operands(root, rule.lhs.op.l.*, rule.lhs.op.r.*, a, b) and allowed(u64, rule.when, m.known(m.a), m.known(m.b))) {
                    switch (rule.rhs) {
                        .leaf => |leaf| return switch (m.result(leaf, a, b)) {
                            .value => |id| if (facts.is_const.get(id)) .{ .constant = facts.values[id] } else .{ .value = id },
                            .constant => |v| .{ .constant = v },
                        },
                        .op => |to| return .{ .op = .{ .op = to.op, .l = m.result(to.l.leaf, a, b), .r = m.result(to.r.leaf, a, b) } },
                    }
                }
            }
            return null;
        },
    }
}

fn uses(comptime t: Term, comptime leaf: Leaf) bool {
    return switch (t) {
        .leaf => |l| l == leaf,
        .op => |node| uses(node.l.*, leaf) or uses(node.r.*, leaf),
    };
}

/// Both sides agree for every x of `lanes`, with y, A and B from `words`.
fn agrees(comptime T: type, comptime rule: Rule, words: *const [256]T) bool {
    const V = @Vector(256, T);
    const Side = struct {
        fn eval(comptime t: Term, x: V, y: V, a: T, b: T) V {
            return switch (t) {
                .leaf => |leaf| switch (leaf) {
                    .x => x,
                    .f => x & @as(V, @splat(1)),
                    .y => y,
                    else => @splat(constant(T, leaf, a, b)),
                },
                .op => |node| value(T, 256, node.op, eval(node.l.*, x, y, a, b), eval(node.r.*, x, y, a, b)),
            };
        }
    };
    const one = [_]T{0};
    const ys: []const T = if (comptime uses(rule.lhs, .y)) words else &one;
    const as: []const T = if (comptime uses(rule.lhs, .A)) words else &one;
    const bs: []const T = if (comptime uses(rule.lhs, .B)) words else &one;
    for (as) |a| for (bs) |b| {
        if (!allowed(T, rule.when, a, b)) continue;
        for (ys) |y| {
            const l = Side.eval(rule.lhs, words.*, @splat(y), a, b);
            const r = Side.eval(rule.rhs, words.*, @splat(y), a, b);
            if (!@reduce(.And, l == r)) return false;
        }
    };
    return true;
}

/// All bytes, or words around every power of two and its complement.
fn samples(comptime T: type) [256]T {
    var out: [256]T = undefined;
    const w = @bitSizeOf(T);
    for (&out, 0..) |*x, i| {
        if (w == 8) {
            x.* = @intCast(i);
            continue;
        }
        const k = i / 4;
        const p = @as(T, 1) << @intCast(k % w);
        const base = if (k < w) p else p *% 0x5bd1e995 +% @as(T, @intCast(k));
        x.* = switch (i % 4) {
            0 => base,
            1 => base -% 1,
            2 => base +% 1,
            else => ~base,
        };
    }
    return out;
}

fn holds(comptime rule: Rule) bool {
    inline for (.{ u8, u32, u64 }) |T| {
        const words = samples(T);
        if (!agrees(T, rule, &words)) return false;
    }
    return true;
}

test "every scalar rewrite rule means the same on both sides" {
    inline for (rules) |rule| {
        errdefer std.debug.print("rule {s}\n", .{rule.text});
        try std.testing.expect(holds(rule));
    }
}

test "a wrong right side or guard of a rewrite rule is refused" {
    inline for (.{
        .{ "(mul x A)", "(shl x A-1)", .@"pow2(A)" },
        .{ "(udiv x A)", "(lsr x A)", .@"pow2(A)" },
        .{ "(shl (shl x A) B)", "(shl x A+B)", .always },
        .{ "(shl (shl x A) B)", "0", .@"A+B<W" },
        .{ "(add x x)", "(shl x 0)", .always },
        .{ "(urem x A)", "(bit_and x A)", .@"pow2(A)" },
        .{ "(cmp_eq (cmp_lt x y) 0)", "(cmp_lt y x)", .always },
        .{ "(cmp_eq (bit_and x sign) 0)", "(cmp_lt 0 x)", .always },
        .{ "(cmp_ult (bit_and x A) B)", "1", .@"A<=B" },
        .{ "(cmp_eq x 1)", "x", .always },
        .{ "(bit_or (shl (bit_or (shl x A) (lsr x B)) B) (lsr (bit_or (shl x A) (lsr x B)) A))", "x", .@"A+B<W" },
    }) |bad| {
        errdefer std.debug.print("accepted {s} -> {s}\n", .{ bad[0], bad[1] });
        try std.testing.expect(!holds(.{ .text = bad[0], .lhs = comptime parse(bad[0]), .rhs = comptime parse(bad[1]), .when = bad[2] }));
    }
}
