//! Algebra on vectors of 16 bytes. What it is for is the mask: a vector that a comparison made, each of whose lanes is
//! zero or all ones. Such a lane is not zero exactly where it is all ones, so asking a mask what it holds gives the
//! mask again. The library asks that at every comparison (`Mask` checks its lanes, a choice tests them), and each
//! rule here takes one of these questions away because the answer is known, not because somebody promised it.
//!
//! A shift by lanes becomes one by a number where all the lanes are that number, and two that together go round
//! become one rotation.
//!
//! The rewrites are the lines of `learned/vectors.rules`. `ssa.meaning.packet` says what the operations mean, and the
//! test compares each line with it. Lean reads the same lines and proves each for all values of a lane
//! (`packages/proofs/BlazeIr`), as it does for words.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const words = @import("rules.zig");
const Facts = words.Facts;
const rule_text = @import("rule_text.zig");
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const VectorOp = ssa.VectorOp;

const file = @embedFile("../../learned/vectors.rules");
pub const rules = parsed(rule_text.lines(file, .rule));
/// What `(not x)` on the left of a rule matches.
pub const inverted_forms = parsed(rule_text.lines(file, .inverse));

const Leaf = enum { x, y, m, A, B, @"0", ones, @"A%W", @"A+B", @"W-1" };
pub const Head = enum {
    @"and",
    @"or",
    xor,
    not,
    eq,
    gt,
    shl,
    shr,
    sar,
    shli,
    shri,
    sari,
    roli,

    pub fn parse(comptime word: []const u8) Head {
        return @field(Head, word);
    }

    pub fn arity(h: Head) usize {
        return if (h == .not) 1 else 2;
    }

    fn commutes(h: Head) bool {
        return switch (h) {
            .@"and", .@"or", .xor, .eq => true,
            else => false,
        };
    }

    /// The second operand counts bits.
    fn counts(h: Head) bool {
        return switch (h) {
            .shl, .shr, .sar, .shli, .shri, .sari, .roli => true,
            else => false,
        };
    }

    /// The same shift by a number in the instruction.
    fn numbered(h: Head) Head {
        return switch (h) {
            .shl => .shli,
            .shr => .shri,
            .sar => .sari,
            else => unreachable,
        };
    }

    /// The number stands in the instruction.
    pub fn numbers(h: Head) bool {
        return switch (h) {
            .shli, .shri, .sari, .roli => true,
            else => false,
        };
    }

    fn operation(h: Head) VectorOp {
        return switch (h) {
            .shli => .vshli,
            .shri => .vshri,
            .sari => .vsari,
            .roli => .vroli,
            else => unreachable,
        };
    }
};
const text = rule_text.Text(Leaf, Head);
pub const uses = text.uses;
const Rule = struct { text: []const u8, lhs: text.Term, rhs: text.Term, when: ?words.Term };

fn parsed(comptime lines: []const rule_text.Line) [lines.len]Rule {
    @setEvalBranchQuota(100_000);
    var out: [lines.len]Rule = undefined;
    for (&out, lines) |*r, line| {
        r.* = .{
            .text = line.text,
            .lhs = text.parse(line.lhs),
            .rhs = text.parse(line.rhs),
            .when = if (line.when) |when| words.parse(when) else null,
        };
    }
    return out;
}

/// An operation of a rule, and the bits of its lanes: 0 for one that works on bits, whose lanes are what the others
/// say.
const Shape = struct { head: Head, width: u8 };

fn shape(aux: u32) ?Shape {
    const op = VectorOp.decode(aux) orelse return null;
    const head: Head = switch (op) {
        .vand128 => .@"and",
        .vor128 => .@"or",
        .vxor128 => .xor,
        .veq_u8x16, .veq_u16x8, .veq_u32x4 => .eq,
        .vgt_i8x16, .vgt_i16x8, .vgt_i32x4 => .gt,
        .vshl_u8x16, .vshl_u16x8, .vshl_u32x4, .vshl_u64x2 => .shl,
        .vshr_u8x16, .vshr_u16x8, .vshr_u32x4, .vshr_u64x2 => .shr,
        .vshr_i8x16, .vshr_i16x8, .vshr_i32x4, .vshr_i64x2 => .sar,
        .vshli => .shli,
        .vshri => .shri,
        .vsari => .sari,
        .vroli => .roli,
        else => return null,
    };
    if (op.immediate()) return .{ .head = head, .width = VectorOp.turn(aux).?.width };
    const bytes = if (op.shifts()) |n| n else if (width(op)) |n| n else 0;
    return .{ .head = head, .width = 8 * bytes };
}

pub const Found = union(enum) {
    /// The same as another value.
    value: Id,
    /// A vector of zeros or of ones. `spelled` gives an operation for it that needs no constant.
    zeros,
    ones,
    /// A general register.
    word: u64,
    /// Every lane of `of` by one number. `aux` is the operation with that number.
    turned: struct { of: Id, aux: u32 },
    /// Two shifts by numbers in sequence: `aux` of `first` of `of`.
    turned_twice: struct { of: Id, first: u32, aux: u32 },
    /// Another operation on two vectors.
    joined: struct { op: VectorOp, x: Id, y: Id },
};

/// `x ^ x`, or `x == x`.
pub fn spelled(found: Found) VectorOp {
    return if (found == .zeros) .vxor128 else .veq_u8x16;
}

const full = std.math.maxInt(u64);
/// Expressions share their parts, so a walk without a limit could take long.
const reach = 4;
/// Far enough for a few sets of bytes, each asked at its own place, that are joined.
const mask_reach = 8;

fn operation(f: *const Facts, id: Id) ?VectorOp {
    return if (id < f.ops.len and f.ops[id] == .v128) VectorOp.decode(f.aux[id]) else null;
}

/// Both words of a vector that is known, where they are the same.
fn constant(f: *const Facts, id: Id, depth: u8) ?u64 {
    const op = operation(f, id) orelse return null;
    const l = f.lhs[id];
    const r = f.rhs[id];
    switch (op) {
        .vsplat64 => return if (f.is_const.get(l)) f.values[l] else null,
        .vwords => return if (f.is_const.get(l) and f.is_const.get(r) and f.values[l] == f.values[r])
            f.values[l]
        else
            null,
        .vxor128 => if (l == r) return 0,
        .veq_u8x16, .veq_u16x8, .veq_u32x4 => if (l == r) return full,
        else => {},
    }
    if (depth == 0 or !within(op)) return null;
    const x = constant(f, l, depth - 1) orelse return null;
    const y = constant(f, r, depth - 1) orelse return null;
    const both = ssa.meaning.packet(f.aux[id], @splat(x), @splat(y)) orelse return null;
    return if (both[0] == both[1]) both[0] else null;
}

/// Two operands, and each half of the result comes from the same half of both.
fn within(op: VectorOp) bool {
    return switch (op) {
        .vand128, .vor128, .vxor128 => true,
        .vadd_u8x16, .vadd_u16x8, .vadd_u32x4, .vadd_u64x2, .vsub_u8x16, .vsub_u16x8, .vsub_u32x4, .vsub_u64x2 => true,
        .veq_u8x16, .veq_u16x8, .veq_u32x4, .vgt_i8x16, .vgt_i16x8, .vgt_i32x4 => true,
        .vqadd_u8x16,
        .vqadd_u16x8,
        .vqadd_i8x16,
        .vqadd_i16x8,
        .vqsub_u8x16,
        .vqsub_u16x8,
        .vqsub_i8x16,
        .vqsub_i16x8,
        => true,
        else => false,
    };
}

/// The bytes of the widest lanes that are all zero or all ones, or 0. So are all lanes that are shorter.
fn mask(f: *const Facts, id: Id, depth: u8) u8 {
    if (constant(f, id, 1)) |word| {
        inline for (.{ u64, u32, u16, u8 }) |T| {
            const lanes: [8 / @sizeOf(T)]T = @bitCast(word);
            for (lanes) |lane| {
                if (lane != 0 and lane != std.math.maxInt(T)) break;
            } else return @sizeOf(T);
        }
        return 0;
    }
    const op = operation(f, id) orelse return 0;
    if (width(op)) |w| return w;
    return switch (op) {
        .vand128, .vor128, .vxor128 => if (depth == 0)
            0
        else
            @min(mask(f, f.lhs[id], depth - 1), mask(f, f.rhs[id], depth - 1)),
        // Nothing but copies of the sign.
        .vsari => if (VectorOp.turn(f.aux[id])) |t| (if (t.by == t.width - 1) t.width / 8 else 0) else 0,
        else => 0,
    };
}

/// The bytes of the lanes that a comparison compares.
fn width(op: VectorOp) ?u8 {
    return switch (op) {
        .veq_u8x16, .vgt_i8x16 => 1,
        .veq_u16x8, .vgt_i16x8 => 2,
        .veq_u32x4, .vgt_i32x4 => 4,
        else => null,
    };
}

/// What `id` has the other way round.
fn inverted(f: *const Facts, id: Id) ?Id {
    if (id >= f.ops.len or f.ops[id] != .v128) return null;
    const as = shape(f.aux[id]) orelse return null;
    inline for (inverted_forms) |rule| {
        var m = Match{ .f = f, .width = as.width };
        if (rule.lhs.node.head == as.head and m.pair(rule.lhs.node, null, f.lhs[id], f.rhs[id])) return m.x;
    }
    return null;
}

const Known = struct { value: u64, id: Id = NONE };

const Match = struct {
    f: *const Facts,
    width: u8,
    x: Id = NONE,
    y: Id = NONE,
    a: Known = .{ .value = 0 },
    b: Known = .{ .value = 0 },

    fn bind(slot: *Id, id: Id) bool {
        if (slot.* == NONE) slot.* = id;
        return slot.* == id;
    }

    fn term(m: *Match, comptime t: text.Term, comptime when: ?words.Term, id: Id) bool {
        switch (t) {
            .word, .width => comptime unreachable,
            .leaf => |leaf| switch (leaf) {
                .x => return bind(&m.x, id),
                .y => return bind(&m.y, id),
                .m => return 8 * mask(m.f, id, mask_reach) >= m.width and bind(&m.x, id),
                .@"0" => return constant(m.f, id, reach) == 0,
                .ones => return constant(m.f, id, reach) == full,
                .A, .B => {
                    m.know(leaf, .{ .value = constant(m.f, id, reach) orelse return false, .id = id });
                    return true;
                },
                else => comptime unreachable,
            },
            .node => |node| {
                if (comptime node.head == .not) {
                    return m.term(node.args[0], when, inverted(m.f, id) orelse return false);
                }
                if (id >= m.f.ops.len or m.f.ops[id] != .v128) return false;
                const aux = m.f.aux[id];
                const as = shape(aux) orelse return false;
                if (as.head != node.head) return false;
                if (comptime !node.head.counts()) return m.pair(node, when, m.f.lhs[id], m.f.rhs[id]);
                if (m.width != 0 and m.width != as.width) return false;
                m.width = as.width;
                m.know(node.args[1].leaf, .{ .value = VectorOp.turn(aux).?.by });
                return m.term(node.args[0], null, m.f.lhs[id]);
            },
        }
    }

    fn know(m: *Match, comptime leaf: Leaf, k: Known) void {
        if (leaf == .A) m.a = k else m.b = k;
    }

    fn pair(m: *Match, comptime node: anytype, comptime when: ?words.Term, x: Id, y: Id) bool {
        const start = m.*;
        if (m.each(node, null, x, y) and allowed(when, m.width, m.a.value, m.b.value)) return true;
        if (comptime !node.head.commutes()) return false;
        m.* = start;
        return m.each(node, null, y, x) and allowed(when, m.width, m.a.value, m.b.value);
    }

    fn each(m: *Match, comptime node: anytype, comptime when: ?words.Term, x: Id, y: Id) bool {
        return m.term(node.args[0], when, x) and m.term(node.args[1], when, y);
    }

    fn result(m: *const Match, comptime t: text.Term) Found {
        return switch (t) {
            .word, .width => comptime unreachable,
            .leaf => |leaf| switch (leaf) {
                .x, .m => .{ .value = m.x },
                .y => .{ .value = m.y },
                .A => .{ .value = m.a.id },
                .@"0" => .zeros,
                .ones => .ones,
                else => comptime unreachable,
            },
            .node => |node| blk: {
                const aux = (VectorOp.Turn{
                    .width = m.width,
                    .by = @intCast(number(node.args[1].leaf, m.width, m.a.value, m.b.value)),
                }).encode(node.head.operation());
                break :blk switch (node.args[0]) {
                    .leaf => .{ .turned = .{ .of = m.x, .aux = aux } },
                    .node => |inner| .{ .turned_twice = .{
                        .of = m.x,
                        .first = (VectorOp.Turn{
                            .width = m.width,
                            .by = @intCast(number(inner.args[1].leaf, m.width, m.a.value, m.b.value)),
                        }).encode(inner.head.operation()),
                        .aux = aux,
                    } },
                    .word, .width => comptime unreachable,
                };
            },
        };
    }
};

/// The number of bits that a rule names. Lean's meaning of the name is compared with it, and with `allowed`.
pub fn number(leaf: Leaf, w: u64, a: u64, b: u64) u64 {
    return switch (leaf) {
        .A => a,
        .B => b,
        .@"A%W" => a % w,
        .@"A+B" => a + b,
        .@"W-1" => w - 1,
        else => unreachable,
    };
}

pub fn allowed(comptime when: ?words.Term, w: u64, a: u64, b: u64) bool {
    return if (when) |term| words.constantAt(u64, term, w, a, b, 0) != 0 else true;
}

/// The first rule for `x head y`. A shift has the number of its bits in place of y.
fn first(f: *const Facts, head: Head, bits: u8, x: Id, y: union(enum) { id: Id, count: u64 }) ?Found {
    @setEvalBranchQuota(10_000);
    inline for (rules) |rule| {
        if (rule.lhs.node.head == head) {
            const node = rule.lhs.node;
            // The condition decides too which operand is which.
            for (0..if (node.head.commutes()) 2 else 1) |order| {
                var m = Match{ .f = f, .width = bits };
                const hit = if (comptime node.head.counts()) counted: {
                    m.know(node.args[1].leaf, .{ .value = y.count });
                    break :counted m.term(node.args[0], rule.when, x);
                } else if (order == 0) m.each(node, null, x, y.id) else m.each(node, null, y.id, x);
                if (hit and allowed(rule.when, m.width, m.a.value, m.b.value)) return m.result(rule.rhs);
            }
        }
    }
    return null;
}

/// Whether each byte is zero or all ones.
pub fn isMask(f: *const Facts, id: Id) bool {
    return mask(f, id, mask_reach) != 0;
}

/// The operands of `id = ~mask | other`, for a mask of bytes.
pub fn outside(f: *const Facts, id: Id) ?struct { mask: Id, other: Id } {
    if (operation(f, id) != .vor128) return null;
    for ([2][2]Id{ .{ f.lhs[id], f.rhs[id] }, .{ f.rhs[id], f.lhs[id] } }) |pair| {
        const m = inverted(f, pair[0]) orelse continue;
        if (isMask(f, m)) return .{ .mask = m, .other = pair[1] };
    }
    return null;
}

/// The number that all lanes have modulo their width.
fn countOf(f: *const Facts, id: Id, bits: u8) ?u64 {
    const word = constant(f, id, reach) orelse return null;
    const by = word & (bits - 1);
    var at: u7 = 0;
    while (at < 64) : (at += @intCast(bits)) if (word >> @intCast(at) & (bits - 1) != by) return null;
    return by;
}

/// Bits that may occur in any byte. A lookup returns a table byte or zero,
/// and an interleave only rearranges bytes. Unknown inputs permit every bit.
fn possibleBits(f: *const Facts, id: Id, depth: u8) u8 {
    if (depth == 0) return 0xff;
    const op = operation(f, id) orelse return 0xff;
    const x = f.lhs[id];
    const y = f.rhs[id];
    const word = switch (op) {
        .vsplat64 => if (f.is_const.get(x)) f.values[x] else return 0xff,
        .vwords => if (f.is_const.get(x) and f.is_const.get(y)) f.values[x] | f.values[y] else return 0xff,
        .tbl => return possibleBits(f, x, depth - 1),
        .vlow_u8x16, .vhigh_u8x16, .vor128, .vxor128 => return possibleBits(f, x, depth - 1) |
            possibleBits(f, y, depth - 1),
        .vand128 => return possibleBits(f, x, depth - 1) & possibleBits(f, y, depth - 1),
        else => return 0xff,
    };
    return @reduce(.Or, @as(@Vector(8, u8), @bitCast(word)));
}

fn keepsBits(f: *const Facts, value: Id, filter: Id) bool {
    const bits = constant(f, filter, reach) orelse return false;
    const needed = possibleBits(f, value, 4);
    return needed != 0xff and splat(u8, needed)[0] & ~bits == 0;
}

/// `y` is NONE, or the same as `x`, where the operation has one operand.
pub fn rewrite(f: *const Facts, aux: u32, x: Id, y: Id) ?Found {
    const op = VectorOp.decode(aux) orelse return null;
    if (op.shifts() != null) {
        const as = shape(aux).?;
        const found = first(f, as.head, as.width, x, .{ .count = countOf(f, y, as.width) orelse return null }) orelse
            return null;
        if (found != .turned) return found;
        return first(f, as.head.numbered(), as.width, x, .{ .count = VectorOp.turn(found.turned.aux).?.by }) orelse
            found;
    }
    if (op.immediate()) {
        const as = shape(aux) orelse return null;
        if (as.head == .roli) return null;
        return first(f, as.head, as.width, x, .{ .count = VectorOp.turn(aux).?.by });
    }
    switch (op) {
        // That is how zeros and ones are spelled.
        .vxor128, .veq_u8x16, .veq_u16x8, .veq_u32x4 => if (x == y) return null,
        .max, .min, .vmask_u8x16, .vword0, .vword1 => if (constant(f, x, reach)) |word| {
            return .{ .word = (ssa.meaning.packet(aux, @splat(word), @splat(0)) orelse return null)[0] };
        } else return null,
        .vand128, .vor128, .vgt_i8x16, .vgt_i16x8, .vgt_i32x4 => {},
        .vadd_u8x16 => return pairs(f, x, y, .veven_u8x16, .vodd_u8x16, .vpairs_u8x16),
        .vadd_u16x8 => return pairs(f, x, y, .veven_u16x8, .vodd_u16x8, .vpairs_u16x8),
        .vadd_u32x4 => return pairs(f, x, y, .veven_u32x4, .vodd_u32x4, .vpairs_u32x4),
        else => return null,
    }
    const as = shape(aux).?;
    if (first(f, as.head, as.width, x, .{ .id = y })) |found| return found;
    if (op == .vand128) {
        if (keepsBits(f, x, y)) return .{ .value = x };
        if (keepsBits(f, y, x)) return .{ .value = y };
    }
    return null;
}

/// The even lanes of two vectors plus their odd lanes. The table cannot say it: its rules speak of one lane.
fn pairs(f: *const Facts, a: Id, b: Id, even: VectorOp, odd: VectorOp, both: VectorOp) ?Found {
    const x, const y = if (operation(f, a) == even) .{ a, b } else .{ b, a };
    if (operation(f, x) != even or operation(f, y) != odd or f.lhs[x] != f.lhs[y] or f.rhs[x] != f.rhs[y]) return null;
    return .{ .joined = .{ .op = both, .x = f.lhs[x], .y = f.rhs[x] } };
}

/// What a side of a rule gives for lanes of type T, or null where the numbers do not fit an instruction. In `A B` each
/// lane has that value. Only tests and `samples.zig` ask.
pub fn eval(comptime T: type, comptime t: text.Term, x: [2]u64, y: [2]u64, a: T, b: T) ?[2]u64 {
    const bits = @bitSizeOf(T);
    switch (t) {
        .word, .width => comptime unreachable,
        .leaf => |leaf| return switch (leaf) {
            .x, .m => x,
            .y => y,
            .@"0" => @splat(0),
            .ones => @splat(full),
            else => splat(T, @intCast(number(leaf, bits, a, b))),
        },
        .node => |node| {
            const l = eval(T, node.args[0], x, y, a, b) orelse return null;
            if (node.head == .not) return ssa.meaning.packet(VectorOp.vxor128.encode(), l, @splat(full));
            const r = eval(T, node.args[1], x, y, a, b) orelse return null;
            return operate(T, node.head, l, r);
        },
    }
}

pub fn splat(comptime T: type, v: T) [2]u64 {
    return @bitCast(@as(@Vector(16 / @sizeOf(T), T), @splat(v)));
}

/// `x head y` for lanes of type T. A shift by a number takes it from the lanes of y.
pub fn operate(comptime T: type, comptime head: Head, x: [2]u64, y: [2]u64) ?[2]u64 {
    const bits = @bitSizeOf(T);
    if (comptime head.numbers()) {
        const by: T = @truncate(y[0]);
        if (by == 0 or by >= bits) return null;
        return ssa.meaning.packet((VectorOp.Turn{ .width = bits, .by = @intCast(by) }).encode(head.operation()), x, x);
    }
    return ssa.meaning.packet(comptime spelling(head, bits).?.encode(), x, y);
}

/// The operation without a number that a rule calls `head`, for lanes of so many bits. Null where there is none.
pub fn spelling(comptime head: Head, comptime bits: u8) ?VectorOp {
    @setEvalBranchQuota(100_000);
    inline for (comptime std.enums.values(VectorOp)) |op| {
        if (comptime !op.immediate()) {
            const as = comptime shape(op.encode()) orelse continue;
            if (comptime as.head == head and (as.width == 0 or as.width == bits)) return op;
        }
    }
    return null;
}

/// Whether both sides agree on every byte, and on chosen numbers.
fn holds(comptime rule: Rule) bool {
    var xs: [16]u8 = undefined;
    for (0..256) |i| {
        for (&xs, 0..) |*x, lane| x.* = @truncate(i + 17 * lane);
        // A mask has only two values in a lane.
        if (comptime uses(rule.lhs, .m)) {
            for (&xs, 0..) |*x, lane| {
                x.* = if (i >> @intCast(lane % 8) & 1 == 0) 0 else 255;
            }
        }
        for (0..16) |k| {
            for (0..17) |a| {
                for (0..17) |b| {
                    const values = [2]u8{ @truncate(if (a == 16) i else a), @truncate(if (b == 16) k * 17 else b) };
                    if (!allowed(rule.when, 8, values[0], values[1])) continue;
                    const y = splat(u8, @intCast(k * 17));
                    const l = eval(u8, rule.lhs, @bitCast(xs), y, values[0], values[1]) orelse continue;
                    const r = eval(u8, rule.rhs, @bitCast(xs), y, values[0], values[1]) orelse return false;
                    if (!std.mem.eql(u64, &l, &r)) return false;
                }
            }
        }
    }
    return true;
}

const testing = std.testing;

test "every rewrite rule of vectors means the same on both sides" {
    inline for (comptime rules ++ inverted_forms) |rule| {
        errdefer std.debug.print("rule {s}\n", .{rule.text});
        try testing.expect(holds(rule));
    }
}

test "a wrong rewrite rule of vectors is refused" {
    inline for (comptime parsed(rule_text.lines(file, .wrong))) |rule| {
        errdefer std.debug.print("accepted {s}\n", .{rule.text});
        try testing.expect(!holds(rule));
    }
}

/// An expression over a few leaves, as the arrays that `Facts` reads.
const Sheet = struct {
    const most = 32;
    ops: [most]ssa.Op = @splat(.v128),
    tys: [most]ssa.IrType = @splat(.u8x16),
    lhs: [most]Id = @splat(NONE),
    rhs: [most]Id = @splat(NONE),
    aux: [most]Id = @splat(0),
    known: [1]u64 = .{0},
    values: [most]u64 = @splat(0),
    len: u32 = 0,

    fn leaf(s: *Sheet) void {
        s.ops[s.len] = .load128;
        s.len += 1;
    }

    fn word(s: *Sheet, v: u64) void {
        s.ops[s.len] = .const_u64;
        s.tys[s.len] = .u64;
        s.values[s.len] = v;
        s.known[0] |= @as(u64, 1) << @intCast(s.len);
        s.len += 1;
        s.push(.vsplat64, s.len - 1, s.len - 1);
    }

    fn push(s: *Sheet, op: VectorOp, x: Id, y: Id) void {
        s.encoded(op.encode(), x, y);
    }

    fn encoded(s: *Sheet, aux: u32, x: Id, y: Id) void {
        s.lhs[s.len] = x;
        s.rhs[s.len] = y;
        s.aux[s.len] = aux;
        s.len += 1;
    }

    fn facts(s: *Sheet) Facts {
        const n = s.len;
        return .{
            .ops = s.ops[0..n],
            .tys = s.tys[0..n],
            .lhs = s.lhs[0..n],
            .rhs = s.rhs[0..n],
            .aux = s.aux[0..n],
            .is_const = .{ .words = &s.known, .bit_len = most },
            .is_bool = .{ .words = &.{}, .bit_len = 0 },
            .values = s.values[0..n],
        };
    }
};

test "a rewrite of vectors gives what the operation gives, and the question whether a mask is one is answered" {
    var prng = std.Random.DefaultPrng.init(39);
    const r = prng.random();
    const ops = [_]VectorOp{
        .vxor128,    .vand128,    .vor128,      .veq_u8x16,  .veq_u16x8,  .veq_u32x4,  .vgt_i8x16,  .vgt_i16x8,
        .vgt_i32x4,  .vadd_u8x16, .vqsub_u8x16, .vshl_u8x16, .vshl_u32x4, .vshr_u16x8, .vshr_u32x4, .vshr_u64x2,
        .vshr_i8x16, .vshr_i32x4, .vadd_u16x8,  .vadd_u32x4,
    };
    const ends = [_]VectorOp{ .max, .min, .vmask_u8x16, .vword0, .vword1 };
    var seen = std.EnumArray(std.meta.Tag(Found), u32).initFill(0);
    for (0..40000) |_| {
        var s: Sheet = .{};
        s.leaf();
        s.leaf();
        for ([_]u64{
            0,                     full,           0xffff_0000_ffff_0000, 0x00ff_ffff_0000_ff01,
            0x0303_0303_0303_0303, 0x1000_0000_10,
        }) |v| {
            s.word(v);
        }
        const made = s.len;
        // Lanes that are often equal, often zero and often all ones.
        var values: [Sheet.most][2]u64 = undefined;
        for (values[0..2]) |*v| {
            var lanes: [16]u8 = undefined;
            for (&lanes) |*lane| lane.* = ([_]u8{ 0, 0, 255, 255, 1, 128 })[r.uintLessThan(usize, 6)];
            v.* = @bitCast(lanes);
        }
        var at: u32 = 2;
        while (at < s.len) : (at += 2) {
            values[at] = .{ s.values[at], 0 };
            values[at + 1] = @splat(s.values[at]);
        }
        while (s.len < Sheet.most) {
            // The vectors so far: the leaves, the constants and what was made of them.
            const pick = struct {
                fn one(rng: std.Random, from: u32, len: u32) Id {
                    const id = rng.uintLessThan(u32, len);
                    return if (id < 2 or id >= from or (id - 2) % 2 == 1) id else id + 1;
                }
            }.one;
            const last = s.len + 1 == Sheet.most;
            const op = if (last) ends[r.uintLessThan(usize, ends.len)] else ops[r.uintLessThan(usize, ops.len)];
            const x = pick(r, made, s.len);
            const y = if (last) x else pick(r, made, s.len);
            const want = ssa.meaning.packet(op.encode(), values[x], values[y]).?;
            var next: struct { u32, Id, Id } = .{ op.encode(), x, y };
            if (rewrite(&s.facts(), op.encode(), x, y)) |found| {
                seen.getPtr(found).* += 1;
                const got: [2]u64 = switch (found) {
                    .value => |id| values[id],
                    .zeros, .ones => ssa.meaning.packet(spelled(found).encode(), values[x], values[x]).?,
                    .word => |v| .{ v, 0 },
                    .joined => |j| joined: {
                        next = .{ j.op.encode(), j.x, j.y };
                        break :joined ssa.meaning.packet(next[0], values[j.x], values[j.y]).?;
                    },
                    .turned => |t| turned: {
                        next = .{ t.aux, t.of, t.of };
                        break :turned ssa.meaning.packet(t.aux, values[t.of], values[t.of]).?;
                    },
                    .turned_twice => |tt| turned_twice: {
                        const mid = ssa.meaning.packet(tt.first, values[tt.of], values[tt.of]).?;
                        break :turned_twice ssa.meaning.packet(tt.aux, mid, mid).?;
                    },
                };
                errdefer std.debug.print("{t} of {d} and {d} became {any}\n", .{ op, x, y, found });
                try testing.expectEqual(want, got);
            }
            values[s.len] = want;
            s.encoded(next[0], next[1], next[2]);
        }
    }
    for (std.enums.values(std.meta.Tag(Found))) |tag| {
        try testing.expect(tag == .joined or tag == .turned_twice or seen.get(tag) > 100);
    }

    // Even lanes and odd ones, in either order, of the same two vectors.
    for ([_][3]VectorOp{
        .{ .veven_u8x16, .vodd_u8x16, .vadd_u8x16 },
        .{ .veven_u16x8, .vodd_u16x8, .vadd_u16x8 },
        .{ .veven_u32x4, .vodd_u32x4, .vadd_u32x4 },
    }) |ops_| {
        for (0..8) |way| {
            var s: Sheet = .{};
            s.leaf();
            s.leaf();
            s.push(ops_[0], 0, 1);
            s.push(ops_[@intFromBool(way & 4 == 0)], @intFromBool(way & 2 != 0), 1);
            const l: Id = if (way & 1 == 0) 2 else 3;
            const found = rewrite(&s.facts(), ops_[2].encode(), l, 5 - l);
            try testing.expectEqual(way < 2, found != null);
            const j = (found orelse continue).joined;
            const in = [2][2]u64{ .{ r.int(u64), r.int(u64) }, .{ r.int(u64), r.int(u64) } };
            const parts = [2][2]u64{
                ssa.meaning.packet(ops_[0].encode(), in[0], in[1]).?,
                ssa.meaning.packet(ops_[1].encode(), in[0], in[1]).?,
            };
            try testing.expectEqual(
                ssa.meaning.packet(ops_[2].encode(), parts[0], parts[1]).?,
                ssa.meaning.packet(j.op.encode(), in[j.x], in[j.y]).?,
            );
        }
    }

    // `Mask` asks whether each lane is zero or all ones, for each of its widths, and `all` whether that holds.
    for ([_][2]VectorOp{
        .{ .veq_u8x16, .vgt_i8x16 },
        .{ .veq_u16x8, .vgt_i16x8 },
        .{ .veq_u32x4, .vgt_i32x4 },
    }) |pair| {
        var s: Sheet = .{};
        s.leaf();
        s.leaf();
        s.word(0);
        s.word(full);
        const zero = 3;
        const one = 5;
        s.push(pair[1], 0, 1);
        const m = s.len - 1;
        s.push(pair[0], m, zero);
        try testing.expectEqual(Found{ .value = m }, rewrite(&s.facts(), VectorOp.vxor128.encode(), s.len - 1, one).?);
        try testing.expectEqual(Found{ .value = m }, rewrite(&s.facts(), pair[0].encode(), m, one).?);
        try testing.expectEqual(Found{ .ones = {} }, rewrite(&s.facts(), VectorOp.vor128.encode(), s.len - 1, m).?);
        s.push(.veq_u8x16, m, m);
        try testing.expectEqual(
            Found{ .word = 255 },
            rewrite(&s.facts(), VectorOp.min.encode(), s.len - 1, s.len - 1).?,
        );
        // A vector from memory may hold anything.
        try testing.expectEqual(null, rewrite(&s.facts(), pair[0].encode(), 0, one));
    }
    // A mask of bytes is none of words.
    var s: Sheet = .{};
    s.leaf();
    s.word(full);
    s.push(.veq_u8x16, 0, 2);
    try testing.expectEqual(null, rewrite(&s.facts(), VectorOp.veq_u16x8.encode(), 3, 2));
}

test "two shifts that go round are one rotation, whatever number the library wrote them with" {
    const kinds = [_]struct { u8, VectorOp, VectorOp }{
        .{ 8, .vshl_u8x16, .vshr_u8x16 },  .{ 16, .vshl_u16x8, .vshr_u16x8 }, .{ 32, .vshl_u32x4, .vshr_u32x4 },
        .{ 64, .vshl_u64x2, .vshr_u64x2 },
    };
    const value = [2]u64{ 0x8123_4567_89ab_cdef, 0x0f1e_2d3c_4b5a_6978 };
    for (kinds) |kind| {
        const bits, const left, const right = kind;
        const lane = full / (@as(u64, full) >> @intCast(64 - @as(u7, @intCast(bits))));
        for (1..bits) |by| {
            for ([_]VectorOp{ .vor128, .vxor128 }) |join| {
                for ([_]bool{ false, true }) |swapped| {
                    var s: Sheet = .{};
                    s.leaf();
                    s.word(by * lane);
                    s.word((bits - by) * lane);
                    s.word((bits - 1) * lane);
                    // The number modulo the width is the number.
                    const down = rewrite(&s.facts(), VectorOp.vand128.encode(), 4, 6).?;
                    try testing.expectEqual(Found{ .value = 4 }, down);
                    for ([_]VectorOp{ left, right }, [_]Id{ 2, 4 }) |op, n| {
                        const one = rewrite(&s.facts(), op.encode(), 0, n).?.turned;
                        try testing.expectEqual(0, one.of);
                        s.encoded(one.aux, 0, 0);
                    }
                    const got = rewrite(
                        &s.facts(),
                        join.encode(),
                        if (swapped) 8 else 7,
                        if (swapped) 7 else 8,
                    ).?.turned;
                    try testing.expectEqual(VectorOp.vroli, VectorOp.decode(got.aux).?);
                    const a = ssa.meaning.packet(left.encode(), value, @splat(by * lane)).?;
                    const b = ssa.meaning.packet(right.encode(), value, @splat((bits - by) * lane)).?;
                    try testing.expectEqual(
                        ssa.meaning.packet(VectorOp.vor128.encode(), a, b).?,
                        ssa.meaning.packet(got.aux, value, value).?,
                    );
                }
            }
        }
    }
}

test "vector masks keep every possible bit after a lookup and interleave" {
    var s: Sheet = .{};
    s.leaf();
    s.word(0x0402_2122_2820_0220);
    s.word(0x1000_0041_0101_0400);
    s.push(.vwords, 1, 3);
    s.push(.tbl, 5, 0);
    s.push(.tbl, 2, 0);
    s.word(0x7f7f_7f7f_7f7f_7f7f);
    s.push(.vlow_u8x16, 6, 7);
    s.push(.vhigh_u8x16, 7, 6);
    s.push(.vlow_u8x16, 0, 7);
    const op = VectorOp.vand128.encode();
    for ([_]Id{ 6, 10, 11 }) |value| {
        try testing.expectEqual(
            Found{ .value = value },
            rewrite(&s.facts(), op, value, 9) orelse return error.MissedMask,
        );
        try testing.expectEqual(
            Found{ .value = value },
            rewrite(&s.facts(), op, 9, value) orelse return error.MissedMask,
        );
    }
    try testing.expect(rewrite(&s.facts(), op, 12, 9) == null);
    // Even the last entry can be selected into any byte.
    s.values[3] |= 1 << 63;
    try testing.expect(rewrite(&s.facts(), op, 10, 9) == null);
    try testing.expect(rewrite(&s.facts(), op, 9, 11) == null);
}

test "outer shifts drop dead shifted-in operands across or, xor, and left rotation" {
    const x_val = [2]u64{ 0x8123_4567_89ab_cdef, 0x0f1e_2d3c_4b5a_6978 };
    const y_val = [2]u64{ 0xfedc_ba98_7654_3210, 0x1122_3344_5566_7788 };
    for ([_]u8{ 8, 16, 32, 64 }) |bits| {
        const inner_drop = bits - 3;
        const inner_keep = 2;
        const outer_by = 4;
        for ([_]VectorOp{ .vor128, .vxor128 }) |join| {
            for ([_]VectorOp{ .vshri, .vshli }) |shift| {
                for ([_]bool{ false, true }) |swapped| {
                    var s: Sheet = .{};
                    s.leaf();
                    s.leaf();
                    const drop_aux = (VectorOp.Turn{ .width = bits, .by = inner_drop }).encode(shift);
                    const keep_aux = (VectorOp.Turn{ .width = bits, .by = inner_keep }).encode(shift);
                    const outer_aux = (VectorOp.Turn{ .width = bits, .by = outer_by }).encode(shift);
                    s.encoded(drop_aux, 1, 1);
                    s.encoded(keep_aux, 0, 0);
                    // One side drops completely while the other side stays.
                    s.push(join, if (swapped) 2 else 3, if (swapped) 3 else 2);
                    const found = rewrite(&s.facts(), outer_aux, 4, 4).?.turned;
                    try testing.expectEqual(@as(Id, 3), found.of);
                    try testing.expectEqual(outer_aux, found.aux);
                    const d = ssa.meaning.packet(drop_aux, y_val, y_val).?;
                    const k = ssa.meaning.packet(keep_aux, x_val, x_val).?;
                    const j = ssa.meaning.packet(join.encode(), if (swapped) d else k, if (swapped) k else d).?;
                    try testing.expectEqual(
                        ssa.meaning.packet(outer_aux, j, j).?,
                        ssa.meaning.packet(found.aux, k, k).?,
                    );
                }
            }
        }
        // Shifting a left rotation right by B >= A drops the rotated-in low bits; B < A does not.
        var s: Sheet = .{};
        s.leaf();
        const rot_by = bits / 4;
        const rot_aux = (VectorOp.Turn{ .width = bits, .by = rot_by }).encode(.vroli);
        s.encoded(rot_aux, 0, 0);
        const eq_aux = (VectorOp.Turn{ .width = bits, .by = rot_by }).encode(.vshri);
        const gt_aux = (VectorOp.Turn{ .width = bits, .by = rot_by + 1 }).encode(.vshri);
        const lt_aux = (VectorOp.Turn{ .width = bits, .by = rot_by - 1 }).encode(.vshri);
        const shl_aux = (VectorOp.Turn{ .width = bits, .by = rot_by }).encode(.vshli);
        for ([_]u32{ eq_aux, gt_aux }) |outer_aux| {
            const found = rewrite(&s.facts(), outer_aux, 1, 1).?.turned_twice;
            try testing.expectEqual(@as(Id, 0), found.of);
            try testing.expectEqual(shl_aux, found.first);
            try testing.expectEqual(outer_aux, found.aux);
            const rot = ssa.meaning.packet(rot_aux, x_val, x_val).?;
            const mid = ssa.meaning.packet(found.first, x_val, x_val).?;
            try testing.expectEqual(
                ssa.meaning.packet(outer_aux, rot, rot).?,
                ssa.meaning.packet(found.aux, mid, mid).?,
            );
        }
        try testing.expectEqual(null, rewrite(&s.facts(), lt_aux, 1, 1));
    }
}
