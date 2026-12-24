//! Every algebraic rewrite of the scalar pass, one per line. The left side is
//! the matcher and the right side is the builder, so a rewrite that is not in
//! this table has no code. The test below evaluates both sides of each line for many values. Lean reads the same
//! lines and proves them for all values (`packages/proofs/BlazeIr`, `lake build BlazeIr`): a line without a proof fails there.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const tried = @import("tried.zig");
const Op = ssa.Op;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const value = ssa.meaning.lanes;

/// `x y` any value, `f` an `x` known to be 0 or 1, `A B C` constants. Lower
/// lines see what an upper line left. Guards name the words' width W.
/// `(gep p i S)` is p + i * S. Two forms are no instruction of their own:
/// `(address p D)` is where a load or store at displacement D goes, and
/// `(low8 x)` is what an 8-bit load reads back after a store of x.
/// The scale S and the displacement D are fields of half a word, not values.
pub const table = .{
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
    .{ "(smulh x 0)", "0" },
    .{ "(umulh x 0)", "0" },
    .{ "(umulh x 1)", "0" },
    .{ "(mul x 1)", "x" },
    .{ "(mul x A)", "(shl x log2A)", "pow2(A)" },
    .{ "(udiv x 1)", "x" },
    .{ "(udiv x A)", "(lsr x log2A)", "pow2(A)" },
    .{ "(sdiv x 1)", "x" },
    .{ "(urem x 1)", "0" },
    .{ "(urem x A)", "(bit_and x A-1)", "pow2(A)" },

    .{ "(bit_and (bit_and x A) B)", "(bit_and x A&B)" },
    .{ "(add (add x A) B)", "(add x A+B)" },
    .{ "(sub (sub x A) B)", "(sub x A+B)" },
    .{ "(sub (sub A x) B)", "(sub A-B x)" },
    .{ "(sub (add x A) B)", "(add x A-B)" },
    .{ "(add (sub x A) B)", "(sub x A-B)" },
    .{ "(add (sub A x) B)", "(sub A+B x)" },
    // The number comes last: accesses at several distances from x + y then share that sum, and it goes into each of them.
    .{ "(add y (add x A))", "(add (add x y) A)" },
    .{ "(add (add x A) y)", "(add (add x y) A)" },
    // Ring cancellation for wrapping addition and subtraction.
    .{ "(add (sub x y) y)", "x" },
    .{ "(add y (sub x y))", "x" },
    .{ "(sub (add x y) y)", "x" },
    .{ "(sub (add y x) y)", "x" },
    .{ "(sub x (sub x y))", "y" },
    .{ "(add (sub x y) (add y z))", "(add x z)" },
    .{ "(add (sub x y) (add z y))", "(add x z)" },
    .{ "(shl (shl x A) B)", "(shl x A+B)", "A+B<W" },
    .{ "(lsr (lsr x A) B)", "(lsr x A+B)", "A+B<W" },
    .{ "(shl (shl x A) B)", "0", "A,B<W<=A+B" },
    .{ "(lsr (lsr x A) B)", "0", "A,B<W<=A+B" },
    // Hardware shifts wrap the count modulo the word width.
    .{ "(shl x (bit_and y A))", "(shl x y)", "A=W-1" },
    .{ "(lsr x (bit_and y A))", "(lsr x y)", "A=W-1" },
    .{ "(asr x (bit_and y A))", "(asr x y)", "A=W-1" },
    // Opposite rotations.
    .{ "(bit_or (shl (bit_or (shl x A) (lsr x B)) B) (lsr (bit_or (shl x A) (lsr x B)) A))", "x", "A+B=W" },
    // A shift there and back is a mask, and two masks of one value are one.
    .{ "(lsr (shl x A) A)", "(bit_and x ones>>A)", "A<W" },
    .{ "(shl (lsr x A) A)", "(bit_and x ones<<A)", "A<W" },
    // A field that is taken out and put back where it was.
    .{ "(shl (bit_and (lsr x A) B) A)", "(bit_and x B<<A)", "A<W" },
    .{ "(bit_or (bit_and x A) (bit_and x B))", "(bit_and x A|B)" },
    .{ "(sub x (bit_and x A))", "(bit_and x ~A)" },
    // A mask of bits that the shift drops anyway.
    .{ "(lsr (bit_and x A) B)", "(lsr x B)", "B<W,A>>B=ones>>B" },
    .{ "(shl (bit_and x A) B)", "(shl x B)", "B<W,A<<B=ones<<B" },
    // Bits that a sign was not copied to.
    .{ "(bit_and (asr (shl x A) A) B)", "(bit_and x B)", "A<W,B<=ones>>A" },

    // A test of the top bit is a signed comparison with zero.
    .{ "(cmp_ne (bit_and x sign) 0)", "(cmp_lt x 0)" },
    .{ "(cmp_eq (bit_and x sign) 0)", "(cmp_le 0 x)" },
    // Arithmetic right shift by W-1 yields 0 or all-ones (sign extension).
    .{ "(cmp_eq (asr x A) ones)", "(cmp_lt x 0)", "A=W-1" },
    .{ "(cmp_eq (asr x A) 0)", "(cmp_le 0 x)", "A=W-1" },
    .{ "(cmp_lt (asr x A) ones)", "0", "A=W-1" },
    .{ "(cmp_lt 0 (asr x A))", "0", "A=W-1" },
    .{ "(cmp_ult x sign)", "(cmp_le 0 x)" },
    .{ "(cmp_ult smax x)", "(cmp_lt x 0)" },
    // Every set bit of x & A also occurs in A.
    .{ "(cmp_ult (bit_and x A) B)", "1", "A<B" },
    .{ "(cmp_ule (bit_and x A) B)", "1", "A<=B" },
    .{ "(cmp_ult x 0)", "0" },
    .{ "(cmp_ule 0 x)", "1" },
    .{ "(cmp_ult 0 x)", "(cmp_ne x 0)" },
    .{ "(cmp_ule x 0)", "(cmp_eq x 0)" },
    .{ "(cmp_eq f 1)", "f" },
    .{ "(cmp_ne f 0)", "f" },
    .{ "(bit_xor f 1)", "(cmp_eq f 0)" },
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
    .{ "(cmp_eq (bit_xor x y) 0)", "(cmp_eq x y)" },
    .{ "(cmp_ne (bit_xor x y) 0)", "(cmp_ne x y)" },
    .{ "(cmp_eq x x)", "1" },
    // A distance other than zero leads to another word, however the sum wraps.
    .{ "(cmp_eq (add x A) x)", "0", "A!=0" },
    .{ "(cmp_eq x (add x A))", "0", "A!=0" },
    .{ "(cmp_ne (add x A) x)", "1", "A!=0" },
    .{ "(cmp_ne x (add x A))", "1", "A!=0" },
    .{ "(cmp_le x x)", "1" },
    .{ "(cmp_ule x x)", "1" },
    .{ "(cmp_ne x x)", "0" },
    .{ "(cmp_lt x x)", "0" },
    .{ "(cmp_ult x x)", "0" },
    // From B to A, both included. Below B the difference wraps to more than A-B.
    .{ "(bit_and (cmp_ule B x) (cmp_ule x A))", "(cmp_ule (sub x B) A-B)", "B<=A" },
    .{ "(bit_or (cmp_ult x B) (cmp_ult A x))", "(cmp_ult A-B (sub x B))", "B<=A" },

    // All or nothing of a value, as a sum or a difference that saturates is written.
    .{ "(bit_or y (sub 0 f))", "(select f ones y)" },
    .{ "(bit_or (sub 0 f) y)", "(select f ones y)" },
    .{ "(bit_and y (sub 0 f))", "(select f y 0)" },
    .{ "(bit_and (sub 0 f) y)", "(select f y 0)" },
    .{ "(bit_and y (sub f 1))", "(select f 0 y)" },
    .{ "(bit_and (sub f 1) y)", "(select f 0 y)" },
    .{ "(select 0 x y)", "y" },
    .{ "(select A x y)", "x", "A!=0" },
    .{ "(select x y y)", "y" },
    .{ "(select f 1 0)", "f" },
    .{ "(select f 0 1)", "(cmp_eq f 0)" },
    .{ "(select f (add y 1) y)", "(add y f)" },
    .{ "(select f (sub y 1) y)", "(sub y f)" },
    .{ "(select (cmp_lt x 0) (cmp_le 0 x) 0)", "0" },
    .{ "(select (cmp_le 0 x) (cmp_lt x 0) 0)", "0" },
    .{ "(gep x 0 A)", "x" },
    .{ "(address (gep x A B) C)", "(address x A*B+C)", "A*B+C<2^(W/2)" },
    .{ "(address (add x A) C)", "(address x A+C)", "A+C<2^(W/2)" },
    .{ "(low8 x)", "(bit_and x 0xff)" },
    .{ "(low16 x)", "(bit_and x 0xffff)" },
    .{ "(low32 x)", "(bit_and x 0xffffffff)" },
    .{ "(low64 x)", "x" },
};

pub const Leaf = enum { x, y, z, f, A, B, C, @"0", @"1", ones, sign, smax, @"0xff", @"0xffff", @"0xffffffff", log2A, @"A-1", @"A+1", @"A+B", @"A-B", @"~A", @"A&B", @"A|B", @"ones>>A", @"ones<<A", @"B<<A", @"A*B+C", @"A+C" };
pub const Guard = enum { always, @"pow2(A)", @"A+1<W", @"A+B<W", @"A,B<W<=A+B", @"A+B=W", @"A=W-1", @"A<W", @"A<=B<W", @"A<B", @"A<=B", @"B<=A", @"A!=0", @"A*B+C<2^(W/2)", @"A+C<2^(W/2)", @"B<W,A>>B=ones>>B", @"B<W,A<<B=ones<<B", @"A<W,B<=ones>>A" };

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
const text = @import("rule_text.zig").Text(Leaf, Head);
pub const Term = text.Term;
const parse = text.parse;
pub const uses = text.uses;
const Rule = struct { text: []const u8, lhs: Term, rhs: Term, when: Guard };

pub const rules = blk: {
    @setEvalBranchQuota(200_000);
    var out: [table.len]Rule = undefined;
    for (&out, table) |*r, line| {
        r.* = .{ .text = line[0], .lhs = parse(line[0]), .rhs = parse(line[1]), .when = if (line.len == 3) @field(Guard, line[2]) else .always };
        if (r.rhs != .node) continue;
        var inner = 0;
        for (r.rhs.node.args) |arg| if (arg == .node) {
            const plain = for (arg.node.args) |leaf| {
                if (leaf != .leaf) break false;
            } else arg.node.head == .op and arg.node.args.len == 2;
            if (!plain or r.rhs.node.head != .op) @compileError("the inner instruction reads two values that are there: " ++ line[1]);
            inner += 1;
        };
        if (inner > 1) @compileError("two instructions at most replace what is there: " ++ line[1]);
    }
    break :blk out;
};

/// Constants of a match at word type T.
pub fn constant(comptime T: type, comptime leaf: Leaf, a: T, b: T, c: T) T {
    return switch (leaf) {
        .@"0" => 0,
        .@"1" => 1,
        .ones => std.math.maxInt(T),
        .sign => @as(T, 1) << @bitSizeOf(T) - 1,
        .smax => (@as(T, 1) << @bitSizeOf(T) - 1) - 1,
        .@"0xff", .@"0xffff", .@"0xffffffff" => @truncate(comptime std.fmt.parseInt(u64, @tagName(leaf), 0) catch unreachable),
        .A => a,
        .B => b,
        .C => c,
        .log2A => @ctz(a),
        .@"A-1" => a -% 1,
        .@"A+1" => a +% 1,
        .@"A+B" => a +% b,
        .@"A-B" => a -% b,
        .@"~A" => ~a,
        .@"A&B" => a & b,
        .@"A|B" => a | b,
        .@"ones>>A" => std.math.shr(T, std.math.maxInt(T), a),
        .@"ones<<A" => std.math.shl(T, std.math.maxInt(T), a),
        .@"B<<A" => std.math.shl(T, b, a),
        .@"A*B+C" => a *% b +% c,
        .@"A+C" => a +% c,
        .x, .y, .z, .f => comptime unreachable,
    };
}

pub fn allowed(comptime T: type, when: Guard, a: T, b: T, c: T) bool {
    const w = @bitSizeOf(T);
    return switch (when) {
        .always => true,
        .@"pow2(A)" => @popCount(a) == 1,
        .@"A+1<W" => a < w - 1,
        .@"A+B<W" => a < w and b < w and a + b < w,
        .@"A,B<W<=A+B" => a < w and b < w and a + b >= w,
        .@"A+B=W" => a < w and b < w and a + b == w,
        .@"A=W-1" => a == w - 1,
        .@"A<W" => a < w,
        .@"A<=B<W" => a <= b and b < w,
        .@"A<B" => a < b,
        .@"A<=B" => a <= b,
        .@"B<=A" => b <= a,
        .@"A!=0" => a != 0,
        .@"B<W,A>>B=ones>>B" => b < w and std.math.shr(T, ~a, b) == 0,
        .@"B<W,A<<B=ones<<B" => b < w and std.math.shl(T, ~a, b) == 0,
        .@"A<W,B<=ones>>A" => a < w and b <= std.math.shr(T, std.math.maxInt(T), a),
        // B and C are half words, so this cannot wrap at twice the width.
        .@"A*B+C<2^(W/2)" => (@as(@Int(.unsigned, 2 * w), a) * b + c) >> w / 2 == 0,
        .@"A+C<2^(W/2)" => (@as(@Int(.unsigned, 2 * w), a) + c) >> w / 2 == 0,
    };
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
        for (facts.ops, values, 0..) |op, *v, i| if (op == .const_u64) {
            facts.is_const.set(i);
            v.* = f.constValueAt(@intCast(i));
        };
        facts.values = values;
        return facts;
    }

    /// Limit the walk on shared expressions. Saturation can lose precision
    /// but never wraps an upper bound into a smaller value.
    fn upper(f: *const Facts, id: Id, depth: u8) u64 {
        const full = std.math.maxInt(u64);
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
            .@"0", .@"1", .ones, .sign, .smax => return k.value == comptime constant(u64, leaf, 0, 0, 0),
            else => comptime unreachable,
        };
        if (slot.* == null) slot.* = k;
        return slot.*.?.value == k.value;
    }

    fn term(m: *Match, comptime t: Term, id: Id) bool {
        switch (t) {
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
        if (comptime node.head == .op and node.head.op.isCommutative() and node.args[0] == .node and node.args[1] == .node) {
            m.* = start;
            return m.each(node, .{ args[1], args[0], args[2] });
        }
        return false;
    }

    fn known(k: ?Known) u64 {
        return if (k) |v| v.value else 0;
    }

    fn result(m: *const Match, comptime leaf: Leaf, comptime arity: usize, args: [3]u32) Replacement.Plain {
        switch (leaf) {
            .x, .f => return .{ .value = m.x },
            .y => return .{ .value = m.y },
            .z => return .{ .value = m.z },
            else => {},
        }
        const v = constant(u64, leaf, known(m.a), known(m.b), known(m.c));
        for (args[0..arity]) |id| {
            if (m.facts.is_const.get(id) and m.facts.values[id] == v) return .{ .value = id };
        }
        for ([_]?Known{ m.a, m.b }) |k| if (k) |old| {
            if (old.id != NONE and old.value == v) return .{ .value = old.id };
        };
        return .{ .constant = v };
    }

    fn operand(m: *const Match, comptime t: Term, comptime arity: usize, args: [3]u32) Replacement.Operand {
        return switch (t) {
            .leaf => |leaf| .of(m.result(leaf, arity, args)),
            .node => |node| .{ .inner = .{ .op = node.head.op, .l = m.result(node.args[0].leaf, arity, args), .r = m.result(node.args[1].leaf, arity, args) } },
        };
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
    inline for (rules, table) |rule, line| {
        if (comptime !std.meta.eql(rule.lhs.node.head, head)) continue;
        var m = Match{ .facts = facts };
        if (m.arguments(rule.lhs.node, args) and allowed(u64, rule.when, Match.known(m.a), Match.known(m.b), Match.known(m.c))) {
            if (@TypeOf(proof) != void) proof.* = .{
                .text = comptime ".{ \"" ++ line[0] ++ "\", \"" ++ line[1] ++ "\"" ++ (if (line.len == 3) ", \"" ++ line[2] ++ "\"" else "") ++ " },",
                .x = m.x,
                .y = m.y,
                .flag = comptime uses(rule.lhs, .f),
                .a = if (m.a) |k| k.value else null,
                .b = if (m.b) |k| k.value else null,
                .c = if (m.c) |k| k.value else null,
            };
            switch (rule.rhs) {
                .leaf => |leaf| return switch (leaf) {
                    .x, .f => .{ .value = m.x },
                    .y => .{ .value = m.y },
                    .z => .{ .value = m.z },
                    else => .{ .constant = constant(u64, leaf, Match.known(m.a), Match.known(m.b), Match.known(m.c)) },
                },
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
                        .disp = @intCast(constant(u64, to.args[1].leaf, Match.known(m.a), Match.known(m.b), Match.known(m.c))),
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
    if (t == .leaf) return false;
    for (t.node.args, 0..) |arg, i| {
        if (t.node.head.field() == i and uses(arg, leaf)) return true;
        if (isField(arg, leaf)) return true;
    }
    return false;
}

/// What a side of a rule gives for 256 values of x. The Lean proofs are compared with it too (`samples.zig`).
pub fn eval(comptime T: type, comptime t: Term, x: @Vector(256, T), y: @Vector(256, T), z: @Vector(256, T), a: T, b: T, c: T) @Vector(256, T) {
    const w = @bitSizeOf(T);
    const V = @Vector(256, T);
    if (t == .leaf) return switch (t.leaf) {
        .x => x,
        .f => x & @as(V, @splat(1)),
        .y => y,
        .z => z,
        else => @splat(constant(T, t.leaf, a, b, c)),
    };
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
    const as: []const T = if (comptime isField(rule.lhs, .A)) &halves else if (comptime uses(rule.lhs, .A)) words else &one;
    const bs: []const T = if (comptime isField(rule.lhs, .B)) &halves else if (comptime uses(rule.lhs, .B)) words else &one;
    const cs: []const T = if (comptime uses(rule.lhs, .C)) &halves else &one;
    // Five is coprime to the four kinds of sample, so every kind stays.
    const stride = if (T != u8 and comptime uses(rule.lhs, .C)) 5 else 1;
    const z_stride = if (comptime uses(rule.lhs, .z)) 8 else 1;
    for (as, 0..) |a, i| for (bs) |b| for (cs) |c| {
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
    };
    return true;
}

/// Every half byte, or half words of k ones and powers of two.
fn fields(comptime T: type) [16]T {
    var out: [16]T = undefined;
    const half = @bitSizeOf(T) / 2;
    for (&out, 0..) |*x, i| {
        const k: std.math.Log2Int(T) = @intCast(i / 2 * half / 8);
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
            inline for (rules, 0..) |rule, i| if (comptime i % 8 == part) {
                errdefer std.debug.print("rule {s}\n", .{rule.text});
                try std.testing.expect(holds(rule));
            };
        }
    };
}
test {
    inline for (0..8) |part| _ = Eighth(part);
}

test "what counts as a boolean is 0 or 1 for every pair of bytes" {
    const facts = Facts{ .ops = &.{}, .tys = &.{}, .lhs = &.{}, .rhs = &.{}, .aux = &.{}, .is_const = .{ .words = &.{}, .bit_len = 0 }, .is_bool = .{ .words = &.{}, .bit_len = 0 }, .values = &.{} };
    inline for (.{ .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule }) |op| {
        const all = samples(u8);
        var most: u8 = 0;
        for (all) |b| most = @max(most, @reduce(.Max, value(u8, 256, op, all, @splat(b))));
        try std.testing.expectEqual(most <= 1, isBool(&facts, op, 0, 0));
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
        .{ "(select A x y)", "y", .@"A!=0" },
        .{ "(select A x y)", "x", .always },
        .{ "(select x (add y 1) y)", "(add y x)", .always },
        .{ "(gep x 1 A)", "x", .always },
        .{ "(address (gep x A B) C)", "(address x A*B+C)", .@"A!=0" },
        .{ "(low16 x)", "(bit_and x 0xff)", .always },
        .{ "(shl (bit_and (lsr x A) B) A)", "(bit_and x B)", .@"A<W" },
        .{ "(sub x (sub x y))", "x", .always },
        .{ "(low32 x)", "x", .always },
        .{ "(add y (add x A))", "(add (sub x y) A)", .always },
        .{ "(bit_and (asr (shl x A) A) B)", "(bit_and x B)", .@"A<W" },
        .{ "(bit_and (cmp_ule B x) (cmp_ule x A))", "(cmp_ule (sub x B) A-B)", .always },
        .{ "(bit_and (cmp_ule B x) (cmp_ule x A))", "(cmp_ult (sub x B) A-B)", .@"B<=A" },
        .{ "(bit_or (cmp_ult x B) (cmp_ult A x))", "(cmp_ule A-B (sub x B))", .@"B<=A" },
        .{ "(bit_and (cmp_ule B x) (cmp_ule x A))", "(cmp_ule (sub B x) A-B)", .@"B<=A" },
    }) |bad| {
        errdefer std.debug.print("accepted {s} -> {s}\n", .{ bad[0], bad[1] });
        try std.testing.expect(!holds(.{ .text = bad[0], .lhs = comptime parse(bad[0]), .rhs = comptime parse(bad[1]), .when = bad[2] }));
    }
}
