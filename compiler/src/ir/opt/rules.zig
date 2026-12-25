//! The matcher and the builder of every algebraic rewrite of the scalar pass, made from the lines of `learned/words.rules`.
//! The test below evaluates both sides of each line for many values. Lean reads the same lines and proves them for all
//! values (`packages/proofs/BlazeIr`, `lake build BlazeIr`): a line without a proof fails there.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const rule_text = @import("rule_text.zig");
const tried = @import("tried.zig");
const Op = ssa.Op;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const value = ssa.meaning.lanes;
const math = std.math;

const file = @embedFile("../../learned/words.rules");
pub const rules = made(rule_text.lines(file, .rule));

pub const Leaf = enum { x, y, z, f, A, B, C, ones, sign, smax, log2A };

pub const Head = union(enum) {
    op: Op,
    address,
    low8,
    low16,
    low32,
    low64,

    pub fn parse(comptime word: []const u8) Head {
        return if (@hasField(Op, word)) .{ .op = @field(Op, word) } else @field(std.meta.Tag(Head), word);
    }

    pub fn arity(h: Head) usize {
        return switch (h) {
            .op => |op| if (op == .select or op == .gep) 3 else 2,
            .address => 2,
            .low8, .low16, .low32, .low64 => 1,
        };
    }

    /// Which argument is a field of the instruction in place of a value.
    pub fn field(h: Head) ?usize {
        return switch (h) {
            .op => |op| if (op == .gep) 2 else null,
            .address => 1,
            .low8, .low16, .low32, .low64 => null,
        };
    }
};
const text = rule_text.Text(Leaf, Head);
pub const Term = text.Term;
pub const parse = text.parse;
pub const uses = text.uses;
const Rule = struct { text: []const u8, lhs: Term, rhs: Term, when: ?Term };

fn made(comptime lines: []const rule_text.Line) [lines.len]Rule {
    @setEvalBranchQuota(200_000);
    var out: [lines.len]Rule = undefined;
    for (&out, lines) |*r, line| {
        r.* = .{
            .text = line.text,
            .lhs = parse(line.lhs),
            .rhs = parse(line.rhs),
            .when = if (line.when) |when| parse(when) else null,
        };
        if (r.when) |when| if (!isConstant(when)) @compileError("a condition is about constants: " ++ line.text);
        if (isConstant(r.rhs) or r.rhs != .node) continue;
        var inner = 0;
        for (r.rhs.node.args) |arg| {
            if (arg == .node and !isConstant(arg)) {
                const plain = for (arg.node.args) |leaf| {
                    if (leaf != .leaf and !isConstant(leaf)) break false;
                } else arg.node.head == .op and arg.node.args.len == 2;
                if (!plain or r.rhs.node.head != .op) {
                    @compileError("the inner instruction reads two values that are there: " ++ line.rhs);
                }
                inner += 1;
            }
        }
        if (inner > 1) @compileError("two instructions at most replace what is there: " ++ line.rhs);
    }
    return out;
}

/// The place of a value among the three, if the leaf is one.
pub fn place(leaf: Leaf) ?usize {
    return switch (leaf) {
        .x, .f => 0,
        .y => 1,
        .z => 2,
        else => null,
    };
}

/// No value of the program is in it.
pub fn isConstant(t: Term) bool {
    return switch (t) {
        .leaf => |leaf| place(leaf) == null,
        .word, .width => true,
        .node => |node| for (node.args) |arg| {
            if (!isConstant(arg)) break false;
        } else true,
    };
}

/// A constant of a match, on words of type T that count as `width` bits wide.
pub fn constantAt(comptime T: type, comptime t: Term, width: T, a: T, b: T, c: T) T {
    return switch (t) {
        .word => |word| @truncate(word),
        .width => width,
        .leaf => |leaf| switch (leaf) {
            .A => a,
            .B => b,
            .C => c,
            .ones => math.maxInt(T),
            .sign => @as(T, 1) << @bitSizeOf(T) - 1,
            .smax => math.maxInt(T) >> 1,
            .log2A => @ctz(a),
            .x, .y, .z, .f => comptime unreachable,
        },
        .node => |node| blk: {
            if (node.head != .op) @compileError("only an operation makes a constant of constants");
            // A quotient by 0 would stop the compiler.
            switch (node.head.op) {
                .udiv, .sdiv, .urem => if (node.args[1] != .width) @compileError("a constant is divided by W alone"),
                else => {},
            }
            break :blk value(T, 1, node.head.op, .{constantAt(
                T,
                node.args[0],
                width,
                a,
                b,
                c,
            )}, .{constantAt(T, node.args[1], width, a, b, c)})[0];
        },
    };
}

fn constant(comptime T: type, comptime t: Term, a: T, b: T, c: T) T {
    return constantAt(T, t, @bitSizeOf(T), a, b, c);
}

pub fn allowed(comptime T: type, comptime when: ?Term, a: T, b: T, c: T) bool {
    return if (when) |term| constant(T, term, a, b, c) != 0 else true;
}

pub const Replacement = union(enum) {
    value: Id,
    constant: u64,
    /// `third` is the last value of a select.
    op: struct {
        op: Op,
        l: Operand,
        r: Operand,
        third: ?Operand = null,
        /// The instructions among the operands of the old one, which it needs no more. An inner instruction is worth it
        /// only if one of them goes.
        freed: [2]Id = @splat(NONE),
    },
    address: struct { base: Id, disp: u32 },

    /// An existing value, or a constant that the pass must materialise.
    pub const Plain = union(enum) { value: Id, constant: u64 };
    pub const Operand = union(enum) {
        value: Id,
        constant: u64,
        /// One that the pass has to put before the instruction that reads it.
        inner: Inner,

        pub fn of(plain: Plain) Operand {
            return switch (plain) {
                inline else => |v, tag| @unionInit(Operand, @tagName(tag), v),
            };
        }
    };
    pub const Inner = struct { op: Op, l: Plain, r: Plain };
};

/// What the pass knows about the function it reads.
pub const Facts = struct {
    ops: []const Op,
    tys: []const ssa.IrType,
    lhs: []const Id,
    rhs: []const Id,
    aux: []const Id,
    is_const: Bitset,
    is_bool: Bitset,
    values: []const u64,

    /// For a function that no pass walks. Only constants are known.
    pub fn of(a: std.mem.Allocator, f: *const ssa.Function) !Facts {
        const n = f.insts.len;
        var facts: Facts = .{
            .ops = f.insts.items(.op),
            .tys = f.insts.items(.ty),
            .lhs = f.insts.items(.lhs),
            .rhs = f.insts.items(.rhs),
            .aux = f.insts.items(.aux),
            .is_const = try Bitset.init(a, n),
            .is_bool = .{ .words = &.{}, .bit_len = 0 },
            .values = &.{},
        };
        const values = try a.alloc(u64, n);
        for (facts.ops, values, 0..) |op, *v, i| {
            if (op == .const_u64) {
                facts.is_const.set(i);
                v.* = f.constValueAt(@intCast(i));
            }
        }
        facts.values = values;
        return facts;
    }

    /// Limit the walk on shared expressions. Saturation can lose precision
    /// but never wraps an upper bound into a smaller value.
    fn upper(f: *const Facts, id: Id, depth: u8) u64 {
        const full = math.maxInt(u64);
        if (f.is_const.get(id)) return f.values[id];
        if (id < f.is_bool.bit_len and f.is_bool.get(id)) return 1;
        if (depth == 0 or id >= f.ops.len or f.tys[id] != .u64) return full;
        const l = f.lhs[id];
        const r = f.rhs[id];
        if (f.ops[id] == .urem and f.is_const.get(r) and f.values[r] != 0) return f.values[r] - 1;
        return switch (f.ops[id]) {
            .bit_and => if (f.is_const.get(r)) f.values[r] else full,
            .mul => f.upper(l, depth - 1) *| f.upper(r, depth - 1),
            .add => f.upper(l, depth - 1) +| f.upper(r, depth - 1),
            .bit_or, .bit_xor => blk: {
                const bits = f.upper(l, depth - 1) | f.upper(r, depth - 1);
                break :blk if (bits == 0) 0 else @as(u64, full) >> @intCast(@clz(bits));
            },
            else => full,
        };
    }

    pub fn below(f: *const Facts, id: Id, limit: u64) bool {
        return f.upper(id, 3) < limit;
    }

    pub fn fitsMask(f: *const Facts, id: Id, mask: u64) bool {
        return mask & (mask +% 1) == 0 and f.upper(id, 3) <= mask;
    }
};

pub const Known = struct { value: u64, id: Id = NONE };

const Match = struct {
    facts: *const Facts,
    x: Id = NONE,
    y: Id = NONE,
    z: Id = NONE,
    a: ?Known = null,
    b: ?Known = null,
    c: ?Known = null,

    fn bind(slot: *Id, id: Id) bool {
        if (slot.* == NONE) slot.* = id;
        return slot.* == id;
    }

    fn know(m: *Match, comptime leaf: Leaf, k: Known) bool {
        const slot = switch (leaf) {
            .A => &m.a,
            .B => &m.b,
            .C => &m.c,
            .ones, .sign, .smax => return k.value == comptime constant(u64, .{ .leaf = leaf }, 0, 0, 0),
            else => comptime unreachable,
        };
        if (slot.* == null) slot.* = k;
        return slot.*.?.value == k.value;
    }

    fn term(m: *Match, comptime t: Term, id: Id) bool {
        switch (t) {
            .word => |number| return m.facts.is_const.get(id) and m.facts.values[id] == number,
            .width => comptime unreachable,
            .leaf => |leaf| return switch (leaf) {
                .x => bind(&m.x, id),
                .y => bind(&m.y, id),
                .z => bind(&m.z, id),
                .f => id < m.facts.is_bool.bit_len and m.facts.is_bool.get(id) and bind(&m.x, id),
                else => m.facts.is_const.get(id) and m.know(leaf, .{ .value = m.facts.values[id], .id = id }),
            },
            .node => |node| {
                const op = node.head.op;
                if (id >= m.facts.ops.len or m.facts.ops[id] != op) return false;
                if (comptime !op.isCompare() and op != .gep) if (m.facts.tys[id] != .u64) return false;
                return m.arguments(node, .{ m.facts.lhs[id], m.facts.rhs[id], m.facts.aux[id] });
            },
        }
    }

    fn each(m: *Match, comptime node: anytype, args: [3]u32) bool {
        inline for (node.args, 0..) |arg, i| {
            if (comptime node.head.field() == i) {
                if (!m.know(arg.leaf, .{ .value = args[i] })) return false;
            } else if (!m.term(arg, args[i])) return false;
        }
        return true;
    }

    fn arguments(m: *Match, comptime node: anytype, args: [3]u32) bool {
        const start = m.*;
        if (m.each(node, args)) return true;
        // Constants already stand on the right.
        if (comptime node.head == .op and
            node.head.op.isCommutative() and
            node.args[0] == .node and
            node.args[1] == .node)
        {
            m.* = start;
            return m.each(node, .{ args[1], args[0], args[2] });
        }
        return false;
    }

    fn found(m: *const Match, comptime leaf: Leaf) Id {
        return switch (place(leaf).?) {
            0 => m.x,
            1 => m.y,
            else => m.z,
        };
    }

    fn word(m: *const Match, comptime t: Term) u64 {
        return constant(u64, t, known(m.a), known(m.b), known(m.c));
    }

    fn known(k: ?Known) u64 {
        return if (k) |v| v.value else 0;
    }

    fn result(m: *const Match, comptime t: Term, comptime arity: usize, args: [3]u32) Replacement.Plain {
        if (comptime !isConstant(t)) return .{ .value = m.found(t.leaf) };
        const v = m.word(t);
        for (args[0..arity]) |id| {
            if (m.facts.is_const.get(id) and m.facts.values[id] == v) return .{ .value = id };
        }
        for ([_]?Known{ m.a, m.b }) |k| {
            if (k) |old| {
                if (old.id != NONE and old.value == v) return .{ .value = old.id };
            }
        }
        return .{ .constant = v };
    }

    fn operand(m: *const Match, comptime t: Term, comptime arity: usize, args: [3]u32) Replacement.Operand {
        if (comptime isConstant(t) or t == .leaf) return .of(m.result(t, arity, args));
        return .{ .inner = .{
            .op = t.node.head.op,
            .l = m.result(t.node.args[0], arity, args),
            .r = m.result(t.node.args[1], arity, args),
        } };
    }
};

/// The first rule whose left side matches `op a b`.
pub fn apply(facts: *const Facts, op: Op, a: Id, b: Id) ?Replacement {
    return applyWith(facts, op, a, b, {});
}

pub fn applyWith(facts: *const Facts, op: Op, a: Id, b: Id, proof: anytype) ?Replacement {
    switch (op) {
        inline else => |root| return rewriteWith(facts, .{ .op = root }, .{ a, b, NONE }, proof),
    }
}

/// The first rule whose left side matches this head over these arguments.
pub fn rewrite(facts: *const Facts, comptime head: Head, args: [3]u32) ?Replacement {
    return rewriteWith(facts, head, args, {});
}

pub fn rewriteWith(facts: *const Facts, comptime head: Head, args: [3]u32, proof: anytype) ?Replacement {
    @setEvalBranchQuota(20_000);
    inline for (rules) |rule| {
        if (comptime !std.meta.eql(rule.lhs.node.head, head)) continue;
        var m = Match{ .facts = facts };
        if (m.arguments(rule.lhs.node, args) and
            allowed(u64, rule.when, Match.known(m.a), Match.known(m.b), Match.known(m.c)))
        {
            if (@TypeOf(proof) != void) proof.* = .{
                .text = rule.text,
                .x = m.x,
                .y = m.y,
                .flag = comptime uses(rule.lhs, .f),
                .a = if (m.a) |k| k.value else null,
                .b = if (m.b) |k| k.value else null,
                .c = if (m.c) |k| k.value else null,
            };
            if (comptime isConstant(rule.rhs)) return .{ .constant = m.word(rule.rhs) };
            switch (rule.rhs) {
                .word, .width => comptime unreachable,
                .leaf => |leaf| return .{ .value = m.found(leaf) },
                .node => |to| return switch (to.head) {
                    .op => |op| .{ .op = .{
                        .op = op,
                        .l = m.operand(to.args[0], head.arity(), args),
                        .r = m.operand(to.args[1], head.arity(), args),
                        .third = if (op == .select) m.operand(to.args[2], head.arity(), args) else null,
                        .freed = if (comptime head.arity() < 2) @splat(NONE) else .{
                            if (comptime rule.lhs.node.args[0] == .node) args[0] else NONE,
                            if (comptime rule.lhs.node.args[1] == .node) args[1] else NONE,
                        },
                    } },
                    .address => .{ .address = .{
                        .base = m.x,
                        .disp = @intCast(m.word(to.args[1])),
                    } },
                    else => comptime unreachable,
                },
            }
        }
    }
    return if (tried.rules.items.len != 0) tried.rewrite(facts, head, args) else null;
}

/// Whether the result is 0 or 1, which is what `f` in a rule relies on.
pub fn isBool(facts: *const Facts, op: Op, b: Id, c: Id) bool {
    return switch (op) {
        .adds_c, .subs_b => true,
        .bit_and => facts.is_const.get(b) and facts.values[b] == 1,
        .select => atMostOne(facts, b) and atMostOne(facts, c),
        else => op.isCompare(),
    };
}

pub fn atMostOne(facts: *const Facts, id: Id) bool {
    return facts.is_bool.get(id) or (facts.is_const.get(id) and facts.values[id] <= 1);
}

/// The leaf stands only for a field of an instruction.
pub fn isField(comptime t: Term, comptime leaf: Leaf) bool {
    if (t != .node) return false;
    for (t.node.args, 0..) |arg, i| {
        if (t.node.head.field() == i and uses(arg, leaf)) return true;
        if (isField(arg, leaf)) return true;
    }
    return false;
}

/// What a side of a rule gives for 256 values of x. The Lean proofs are compared with it too (`samples.zig`).
pub fn eval(
    comptime T: type,
    comptime t: Term,
    x: @Vector(256, T),
    y: @Vector(256, T),
    z: @Vector(256, T),
    a: T,
    b: T,
    c: T,
) @Vector(256, T) {
    const w = @bitSizeOf(T);
    const V = @Vector(256, T);
    if (t == .leaf) return switch (t.leaf) {
        .x => x,
        .f => x & @as(V, @splat(1)),
        .y => y,
        .z => z,
        else => @splat(constant(T, t, a, b, c)),
    };
    if (t != .node) return @splat(constant(T, t, a, b, c));
    var args: [3]V = undefined;
    inline for (t.node.args, 0..) |arg, i| args[i] = eval(T, arg, x, y, z, a, b, c);
    return switch (t.node.head) {
        .op => |op| switch (op) {
            .select => @select(T, args[0] != @as(V, @splat(0)), args[1], args[2]),
            .gep => args[0] +% args[1] *% args[2],
            else => value(T, 256, op, args[0], args[1]),
        },
        // The field holds half a word; what does not fit is lost.
        .address => args[0] +% low(T, w / 2, args[1]),
        .low8 => low(T, 8, args[0]),
        .low16 => low(T, 16, args[0]),
        .low32 => low(T, 32, args[0]),
        .low64 => low(T, 64, args[0]),
    };
}

fn low(comptime T: type, comptime bits: u16, x: @Vector(256, T)) @Vector(256, T) {
    return @as(@Vector(256, @Int(.unsigned, @min(@bitSizeOf(T), bits))), @truncate(x));
}

/// Both sides agree for every x of `lanes`, with the other leaves from `words`.
fn agrees(comptime T: type, comptime rule: Rule, words: *const [256]T) bool {
    const one = [_]T{0};
    const halves = fields(T);
    const ys: []const T = if (comptime uses(rule.lhs, .y)) words else &one;
    const zs: []const T = if (comptime uses(rule.lhs, .z)) words else &one;
    const as: []const T = if (comptime isField(rule.lhs, .A))
        &halves
    else if (comptime uses(rule.lhs, .A))
        words
    else
        &one;
    const bs: []const T = if (comptime isField(rule.lhs, .B))
        &halves
    else if (comptime uses(rule.lhs, .B))
        words
    else
        &one;
    const cs: []const T = if (comptime uses(rule.lhs, .C)) &halves else &one;
    // Five is coprime to the four kinds of sample, so every kind stays.
    const stride = if (T != u8 and comptime uses(rule.lhs, .C)) 5 else 1;
    const z_stride = if (comptime uses(rule.lhs, .z)) 8 else 1;
    for (as, 0..) |a, i| {
        for (bs) |b| {
            for (cs) |c| {
                if (i % stride != 0 or !allowed(T, rule.when, a, b, c)) continue;
                for (ys, 0..) |y, yi| {
                    if (yi % z_stride != 0) continue;
                    for (zs, 0..) |z, zi| {
                        if (zi % z_stride != 0) continue;
                        const l = eval(T, rule.lhs, words.*, @splat(y), @splat(z), a, b, c);
                        const r = eval(T, rule.rhs, words.*, @splat(y), @splat(z), a, b, c);
                        if (!@reduce(.And, l == r)) return false;
                    }
                }
            }
        }
    }
    return true;
}

/// Every half byte, or half words of k ones and powers of two.
fn fields(comptime T: type) [16]T {
    var out: [16]T = undefined;
    const half = @bitSizeOf(T) / 2;
    for (&out, 0..) |*x, i| {
        const k: math.Log2Int(T) = @intCast(i / 2 * half / 8);
        x.* = if (T == u8) @intCast(i) else if (i % 2 == 0) @as(T, 1) << k else (@as(T, 1) << half - 1 - k) - 1;
    }
    return out;
}

/// All bytes, or words around every power of two and its complement.
pub fn samples(comptime T: type) [256]T {
    var out: [256]T = undefined;
    const w = @bitSizeOf(T);
    for (&out, 0..) |*x, i| {
        if (w == 8) {
            x.* = @intCast(i);
            continue;
        }
        const k = i / 4;
        const p = @as(T, 1) << @intCast(k % w);
        const base = if (k < w) p else p *% @as(T, @truncate(0x5bd1e995)) +% @as(T, @intCast(k));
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

/// Every eighth rule: all of them in one test take 86 s in a build without optimisation.
fn Eighth(comptime part: usize) type {
    return struct {
        test "every scalar rewrite rule means the same on both sides" {
            @setEvalBranchQuota(10_000);
            inline for (rules, 0..) |rule, i| {
                if (comptime i % 8 == part) {
                    errdefer std.debug.print("rule {s}\n", .{rule.text});
                    try std.testing.expect(holds(rule));
                }
            }
        }
    };
}

test {
    inline for (0..8) |part| _ = Eighth(part);
}

test "what counts as a boolean is 0 or 1 for every pair of bytes" {
    const facts = Facts{
        .ops = &.{},
        .tys = &.{},
        .lhs = &.{},
        .rhs = &.{},
        .aux = &.{},
        .is_const = .{ .words = &.{}, .bit_len = 0 },
        .is_bool = .{ .words = &.{}, .bit_len = 0 },
        .values = &.{},
    };
    inline for (.{
        .add, .sub,    .mul,    .umulh,  .smulh,  .adds_c,  .subs_b,  .bit_or, .bit_xor, .shl, .lsr,
        .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule,
    }) |op| {
        const all = samples(u8);
        var most: u8 = 0;
        for (all) |b| most = @max(most, @reduce(.Max, value(u8, 256, op, all, @splat(b))));
        try std.testing.expectEqual(most <= 1, isBool(&facts, op, 0, 0));
    }
}

test "a wrong right side or condition of a rewrite rule is refused" {
    inline for (comptime made(rule_text.lines(file, .wrong))) |bad| {
        errdefer std.debug.print("accepted {s}\n", .{bad.text});
        try std.testing.expect(!holds(bad));
    }
}
