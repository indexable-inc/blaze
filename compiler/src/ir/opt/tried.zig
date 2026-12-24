//! Rewrite rules that a file of choices brings along (`choices.zig`), so that a new one is tried without a build. A line
//! says what a line of the table in `rules.zig` says:
//!
//!     rule (add (sub x y) y) => x
//!     rule (mul x A) => (shl x log2A) if pow2(A)
//!     rule (lsr (shl (lsr x A) A) B) => (lsr x (add A 3)) if (cmp_eq B (add A 3))
//!     rule (add (shl x A) (shl y A)) => (shl (add x y) A)
//!
//! Beyond the names of the table, a constant can be a number, `W` for the bits of a word, or a term of constants. As a
//! condition such a term must not be 0.
//! They come after the table. A rule that is worth it moves there, where the proofs read it.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const table = @import("rules.zig");
const A = std.mem.Allocator;
const Op = ssa.Op;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const Leaf = table.Leaf;
const Head = table.Head;
const Known = table.Known;
const Facts = table.Facts;
const Replacement = table.Replacement;

const Term = union(enum) { leaf: Leaf, word: u64, width, node: struct { head: Head, args: []const Term } };
const Guard = union(enum) { named: table.Guard, term: Term };
pub const Rule = struct { text: []const u8, lhs: Term, rhs: Term, when: Guard };

/// Before the first function is optimized, and not changed while workers run.
pub var rules: std.ArrayList(Rule) = .empty;

/// What stands behind `rule` on a line. The memory is never given back piece by piece: use an arena.
pub fn read(a: A, line: []const u8) error{ NoChoice, OutOfMemory }!Rule {
    const text = try a.dupe(u8, std.mem.trim(u8, line, " \t"));
    const arrow = std.mem.find(u8, text, " => ") orelse return error.NoChoice;
    const rest = text[arrow + 4 ..];
    const guard = std.mem.find(u8, rest, " if ");
    const rule: Rule = .{
        .text = text,
        .lhs = try whole(a, text[0..arrow]),
        .rhs = try whole(a, rest[0 .. guard orelse rest.len]),
        .when = if (guard) |at|
            if (std.meta.stringToEnum(table.Guard, rest[at + 4 ..])) |named| .{ .named = named } else .{ .term = try whole(a, rest[at + 4 ..]) }
        else
            .{ .named = .always },
    };
    if (rule.lhs != .node or !matches(rule.lhs, true)) return error.NoChoice;
    var bound: std.EnumSet(Leaf) = .empty;
    leaves(rule.lhs, &bound);
    // One or two instructions replace one, and they read what the left side has found.
    if (!isConstant(rule.rhs) and rule.rhs == .node) switch (rule.rhs.node.head) {
        .op => |op| if (op == .gep) return error.NoChoice,
        .address => if (rule.lhs.node.head != .address or rule.rhs.node.args[0] != .leaf or rule.rhs.node.args[0].leaf != .x) return error.NoChoice,
        else => return error.NoChoice,
    };
    var inner: usize = 0;
    for (operandsOf(&rule.rhs)) |arg| {
        if (!known(arg, bound)) return error.NoChoice;
        if (isConstant(arg) or arg == .leaf) continue;
        if (rule.rhs.node.head != .op or arg.node.head != .op or arg.node.args.len != 2) return error.NoChoice;
        for (arg.node.args) |plain| if (!isConstant(plain) and plain != .leaf) return error.NoChoice;
        inner += 1;
    }
    if (inner > 1) return error.NoChoice;
    switch (rule.when) {
        .named => |named| for ([_]Leaf{ .A, .B, .C }) |leaf| {
            if (named != .always and std.mem.findScalar(u8, @tagName(named), @tagName(leaf)[0]) != null and !bound.contains(leaf)) return error.NoChoice;
        },
        .term => |term| if (!isConstant(term) or !known(term, bound)) return error.NoChoice,
    }
    return rule;
}

/// The two that an instruction reads, or the one that stands for the result.
fn operandsOf(rhs: *const Term) []const Term {
    return if (rhs.* == .node and !isConstant(rhs.*)) rhs.node.args else rhs[0..1];
}

/// No value of the program is in it.
fn isConstant(t: Term) bool {
    return switch (t) {
        .leaf => |leaf| value(leaf) == null,
        .word, .width => true,
        .node => |node| for (node.args) |arg| {
            if (!isConstant(arg)) break false;
        } else true,
    };
}

fn known(t: Term, bound: std.EnumSet(Leaf)) bool {
    return switch (t) {
        .leaf => |leaf| for (needs(leaf)) |need| {
            if (!bound.contains(need)) break false;
        } else true,
        .word, .width => true,
        .node => |node| for (node.args) |arg| {
            if (!known(arg, bound)) break false;
        } else true,
    };
}

fn whole(a: A, text: []const u8) !Term {
    var at: usize = 0;
    const term = try part(a, text, &at, 0);
    return if (at == text.len) term else error.NoChoice;
}

fn part(a: A, text: []const u8, at: *usize, depth: u8) error{ NoChoice, OutOfMemory }!Term {
    if (depth > 8 or at.* == text.len) return error.NoChoice;
    const nested = text[at.*] == '(';
    at.* += @intFromBool(nested);
    const start = at.*;
    while (at.* < text.len and text[at.*] != ' ' and text[at.*] != ')') at.* += 1;
    const word = text[start..at.*];
    if (!nested) {
        if (std.meta.stringToEnum(Leaf, word)) |leaf| return .{ .leaf = leaf };
        return if (std.mem.eql(u8, word, "W")) .width else .{ .word = std.fmt.parseInt(u64, word, 0) catch return error.NoChoice };
    }
    const head: Head = if (std.meta.stringToEnum(Op, word)) |op|
        if (computes(op) or op == .select or op == .gep) .{ .op = op } else return error.NoChoice
    else switch (std.meta.stringToEnum(std.meta.Tag(Head), word) orelse return error.NoChoice) {
        .op => return error.NoChoice,
        inline else => |tag| tag,
    };
    const args = try a.alloc(Term, head.arity());
    for (args) |*arg| {
        if (at.* == text.len or text[at.*] != ' ') return error.NoChoice;
        at.* += 1;
        arg.* = try part(a, text, at, depth + 1);
    }
    if (at.* == text.len or text[at.*] != ')') return error.NoChoice;
    at.* += 1;
    return .{ .node = .{ .head = head, .args = args } };
}

/// The operations of two words, which `ssa.meaning` computes.
fn computes(op: Op) bool {
    return switch (op) {
        .add, .sub, .mul, .smulh, .umulh, .adds_c, .subs_b, .udiv, .sdiv, .urem, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => true,
        else => false,
    };
}

/// Whether a left side can have this: values, named constants and those that are the same in every match.
fn matches(t: Term, top: bool) bool {
    switch (t) {
        .leaf => |leaf| return switch (leaf) {
            .x, .y, .z, .f, .A, .B, .C, .@"0", .@"1", .ones, .sign, .smax => true,
            else => false,
        },
        .word => return true,
        .width => return false,
        .node => |node| {
            if (!top and node.head != .op) return false;
            for (node.args, 0..) |arg, i| {
                if (!matches(arg, false)) return false;
                if (node.head.field() == i and (arg == .node or !isConstant(arg))) return false;
            }
            return true;
        },
    }
}

fn leaves(t: Term, to: *std.EnumSet(Leaf)) void {
    switch (t) {
        .leaf => |leaf| to.insert(leaf),
        .word, .width => {},
        .node => |node| for (node.args) |arg| leaves(arg, to),
    }
}

/// The place of a value among the three, if the leaf is one.
fn value(leaf: Leaf) ?usize {
    return switch (leaf) {
        .x, .f => 0,
        .y => 1,
        .z => 2,
        else => null,
    };
}

/// What a match must have found for the leaf to be known.
fn needs(leaf: Leaf) []const Leaf {
    return switch (leaf) {
        .x => &.{.x},
        .f => &.{.f},
        .y => &.{.y},
        .z => &.{.z},
        .A, .log2A, .@"A-1", .@"A+1", .@"~A", .@"ones>>A", .@"ones<<A" => &.{.A},
        .B => &.{.B},
        .C => &.{.C},
        .@"A+B", .@"A-B", .@"A&B", .@"A|B", .@"B<<A" => &.{ .A, .B },
        .@"A*B+C" => &.{ .A, .B, .C },
        .@"A+C" => &.{ .A, .C },
        .@"0", .@"1", .ones, .sign, .smax, .@"0xff", .@"0xffff", .@"0xffffffff" => &.{},
    };
}

fn constant(comptime T: type, leaf: Leaf, k: [3]T) T {
    return switch (leaf) {
        .x, .y, .z, .f => unreachable,
        inline else => |same| table.constant(T, same, k[0], k[1], k[2]),
    };
}

const Match = struct {
    facts: *const Facts,
    v: [3]Id = @splat(NONE),
    k: [3]?Known = @splat(null),

    fn know(m: *Match, leaf: Leaf, found: Known) bool {
        const slot = switch (leaf) {
            .A => &m.k[0],
            .B => &m.k[1],
            .C => &m.k[2],
            else => return found.value == constant(u64, leaf, @splat(0)),
        };
        if (slot.* == null) slot.* = found;
        return slot.*.?.value == found.value;
    }

    fn term(m: *Match, t: Term, id: Id) bool {
        const f = m.facts;
        switch (t) {
            .word => |number| return f.is_const.get(id) and f.values[id] == number,
            .width => unreachable,
            .leaf => |leaf| {
                const at = value(leaf) orelse return f.is_const.get(id) and m.know(leaf, .{ .value = f.values[id], .id = id });
                if (leaf == .f and !(id < f.is_bool.bit_len and f.is_bool.get(id))) return false;
                if (m.v[at] == NONE) m.v[at] = id;
                return m.v[at] == id;
            },
            .node => |node| {
                const op = node.head.op;
                if (id >= f.ops.len or f.ops[id] != op) return false;
                if (!op.isCompare() and op != .gep and f.tys[id] != .u64) return false;
                return m.arguments(node.head, node.args, .{ f.lhs[id], f.rhs[id], f.aux[id] });
            },
        }
    }

    fn each(m: *Match, head: Head, terms: []const Term, args: [3]u32) bool {
        for (terms, args[0..terms.len], 0..) |t, id, i| {
            if (!(if (head.field() == i) (if (t == .word) t.word == id else m.know(t.leaf, .{ .value = id })) else m.term(t, id))) return false;
        }
        return true;
    }

    fn arguments(m: *Match, head: Head, terms: []const Term, args: [3]u32) bool {
        const start = m.*;
        if (m.each(head, terms, args)) return true;
        // Constants already stand on the right.
        if (head != .op or !head.op.isCommutative() or terms[0] != .node or terms[1] != .node) return false;
        m.* = start;
        return m.each(head, terms, .{ args[1], args[0], args[2] });
    }

    fn constants(m: *const Match) [3]u64 {
        var out: [3]u64 = undefined;
        for (&out, m.k) |*to, k| to.* = if (k) |found| found.value else 0;
        return out;
    }

    fn word(m: *const Match, t: Term) ?u64 {
        return eval(u64, t, @splat(0), m.constants());
    }

    fn operand(m: *const Match, t: Term) ?Replacement.Operand {
        if (isConstant(t) or t == .leaf) return .of(m.plain(t) orelse return null);
        return .{ .inner = .{ .op = t.node.head.op, .l = m.plain(t.node.args[0]) orelse return null, .r = m.plain(t.node.args[1]) orelse return null } };
    }

    fn plain(m: *const Match, t: Term) ?Replacement.Plain {
        if (t == .leaf) if (value(t.leaf)) |at| return .{ .value = m.v[at] };
        const result = m.word(t) orelse return null;
        for (m.k) |k| if (k) |old| if (old.id != NONE and old.value == result) return .{ .value = old.id };
        return .{ .constant = result };
    }
};

fn holds(comptime T: type, when: Guard, k: [3]T) bool {
    return switch (when) {
        .named => |named| table.allowed(T, named, k[0], k[1], k[2]),
        .term => |t| (eval(T, t, @splat(0), k) orelse 0) != 0,
    };
}

/// The first of these rules whose left side is this head over these arguments.
pub fn rewrite(facts: *const Facts, head: Head, args: [3]u32) ?Replacement {
    for (rules.items) |rule| {
        if (!std.meta.eql(rule.lhs.node.head, head)) continue;
        var m: Match = .{ .facts = facts };
        if (!m.arguments(head, rule.lhs.node.args, args)) continue;
        if (!holds(u64, rule.when, m.constants())) continue;
        if (isConstant(rule.rhs)) return .{ .constant = m.word(rule.rhs) orelse continue };
        const to = switch (rule.rhs) {
            .leaf => |leaf| return .{ .value = m.v[value(leaf).?] },
            .node => |to| to,
            else => unreachable,
        };
        return switch (to.head) {
            .op => |op| .{ .op = .{
                .op = op,
                .l = m.operand(to.args[0]) orelse continue,
                .r = m.operand(to.args[1]) orelse continue,
                .third = if (op == .select) m.operand(to.args[2]) orelse continue else null,
                .freed = .{ if (rule.lhs.node.args[0] == .node) args[0] else NONE, if (rule.lhs.node.args.len > 1 and rule.lhs.node.args[1] == .node) args[1] else NONE },
            } },
            .address => .{ .address = .{ .base = m.v[0], .disp = std.math.cast(u32, m.word(to.args[1]) orelse continue) orelse continue } },
            else => unreachable,
        };
    }
    return null;
}

/// Values for which the two sides differ.
pub const Wrong = struct { bits: u16, values: [3]u64, constants: [3]u64, left: u64, right: ?u64 };

/// Looks for a match that the rule gets wrong. None found is no proof: `packages/proofs/BlazeIr` has those.
pub fn wrong(rule: Rule, tries: usize) ?Wrong {
    var random: std.Random.DefaultPrng = .init(0x2026);
    var numbers: [8]u64 = undefined;
    var n: usize = 0;
    for ([_]Term{ rule.lhs, rule.rhs, if (rule.when == .term) rule.when.term else .width }) |t| inIt(t, &numbers, &n);
    inline for (.{ u8, u32, u64 }) |T| {
        // A number may be right for words of 64 bits only.
        for (0..if (T == u64 or n == 0) tries else 0) |_| {
            var v: [3]T = undefined;
            var k: [3]T = undefined;
            for (&v) |*x| x.* = pick(T, random.random());
            for (&k, [_]Leaf{ .A, .B, .C }) |*x, leaf| {
                x.* = pick(T, random.random());
                if (inField(rule.lhs, leaf)) x.* &= (1 << @bitSizeOf(T) / 2) - 1;
            }
            // Words that belong together are rare among random ones.
            switch (random.random().uintLessThan(u8, 8)) {
                0 => k[1] = @as(T, @bitSizeOf(T)) -% k[0],
                1 => k[1] = k[0],
                2 => v[1] = v[0],
                3 => v[0] = k[0],
                4 => v[1] = v[0] +% 1,
                else => {},
            }
            // What is special for a rule with numbers in it lies near them.
            if (T == u64 and n != 0) for ([_]*[3]u64{ &v, &k }) |set| for (set) |*x| {
                const near = numbers[random.random().uintLessThan(usize, n)] +% random.random().uintLessThan(u64, 3) -% 1;
                switch (random.random().uintLessThan(u8, 4)) {
                    0 => x.* = near,
                    1 => x.* = near | x.* << 32,
                    else => {},
                }
            };
            if (!holds(T, rule.when, k)) continue;
            // The left side stops the program: whatever comes after is as good.
            const left = eval(T, rule.lhs, v, k) orelse continue;
            const right = eval(T, rule.rhs, v, k);
            if (left != right) return .{ .bits = @bitSizeOf(T), .values = .{ v[0], v[1], v[2] }, .constants = .{ k[0], k[1], k[2] }, .left = left, .right = if (right) |x| x else null };
        }
    }
    return null;
}

fn inIt(t: Term, numbers: *[8]u64, n: *usize) void {
    switch (t) {
        .word => |word| if (word > 1 and n.* < numbers.len) {
            numbers[n.*] = word;
            n.* += 1;
        },
        .node => |node| for (node.args) |arg| inIt(arg, numbers, n),
        else => {},
    }
}

/// Small numbers, numbers around a power of two, runs of ones, and any.
fn pick(comptime T: type, random: std.Random) T {
    const some = random.int(T);
    const n = random.int(std.math.Log2Int(T));
    return switch (random.uintLessThan(u8, 6)) {
        0 => some & 3,
        1 => some % (@bitSizeOf(T) + 2),
        2 => (@as(T, 1) << n) +% (some & 3) -% 1,
        3 => @as(T, std.math.maxInt(T)) << n,
        4 => @as(T, std.math.maxInt(T)) >> n,
        else => some,
    };
}

fn inField(t: Term, leaf: Leaf) bool {
    if (t != .node) return false;
    for (t.node.args, 0..) |arg, i| if ((arg == .leaf and arg.leaf == leaf and t.node.head.field() == i) or inField(arg, leaf)) return true;
    return false;
}

/// Null if it stops the program.
fn eval(comptime T: type, t: Term, v: [3]T, k: [3]T) ?T {
    const w = @bitSizeOf(T);
    switch (t) {
        .leaf => |leaf| {
            const at = value(leaf) orelse return constant(T, leaf, k);
            return if (leaf == .f) v[at] & 1 else v[at];
        },
        .word => |word| return @truncate(word),
        .width => return w,
        .node => {},
    }
    var x: [3]T = @splat(0);
    for (t.node.args, 0..) |arg, i| x[i] = eval(T, arg, v, k) orelse return null;
    switch (t.node.head) {
        .op => |op| switch (op) {
            .select => return if (x[0] != 0) x[1] else x[2],
            .gep => return x[0] +% x[1] *% x[2],
            .udiv, .urem => if (x[1] == 0) return null,
            .sdiv => if (x[1] == 0 or (x[1] == std.math.maxInt(T) and x[0] == @as(T, 1) << w - 1)) return null,
            else => {},
        },
        // The field holds half a word.
        .address => return x[0] +% (x[1] & (1 << w / 2) - 1),
        .low8 => return x[0] & 0xff,
        .low16 => return if (w > 16) x[0] & 0xffff else x[0],
        .low32 => return if (w > 32) x[0] & 0xffff_ffff else x[0],
        .low64 => return x[0],
    }
    return switch (t.node.head.op) {
        inline .add, .sub, .mul, .smulh, .umulh, .adds_c, .subs_b, .udiv, .sdiv, .urem, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => |op| ssa.meaning.lanes(T, 1, op, .{x[0]}, .{x[1]})[0],
        else => unreachable,
    };
}

test "a rule from a file is read, matched and doubted like one of the table" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // The whole table can be written in this way, and none of it is found wrong.
    inline for (table.table) |line| {
        const text = comptime line[0] ++ " => " ++ line[1] ++ (if (line.len == 3) " if " ++ line[2] else "");
        errdefer std.debug.print("{s}\n", .{text});
        try t.expect(wrong(try read(a, text), 300) == null);
    }
    for ([_][]const u8{
        "(mul x A) => (shl x A-1) if pow2(A)",
        "(udiv x A) => (lsr x A) if pow2(A)",
        "(shl (shl x A) B) => (shl x A+B)",
        "(cmp_eq (cmp_lt x y) 0) => (cmp_lt y x)",
        "(cmp_ult (bit_and x A) B) => 1 if A<=B",
        "(cmp_eq x 1) => x",
        "(select A x y) => x",
        "(gep x 1 A) => x",
        "(low32 x) => x",
        "(sub x y) => (sub y x)",
        "(add x 0) => (udiv x x)",
        "(lsr (shl x A) A) => (bit_and x (lsr ones (add A 1))) if (cmp_ult A W)",
        "(cmp_ult (bit_and x 15) 15) => 1",
        "(add x 7) => (bit_or x 7) if (cmp_eq W 64)",
        "(add (shl x A) (lsr y A)) => (shl (add x y) A)",
        "(bit_and (cmp_ult B x) (cmp_ule x A)) => (cmp_ule (sub x B) A-B) if B<=A",
    }) |line| {
        errdefer std.debug.print("{s}\n", .{line});
        try t.expect(wrong(try read(a, line), 20_000) != null);
    }
    for ([_][]const u8{
        "(lsr (shl x A) A) => (bit_and x (lsr ones A)) if (cmp_ult A W)",
        "(add (bit_and x 0xf0) 7) => (bit_or (bit_and x 0xf0) 7)",
        "(cmp_ult (bit_and x 15) 16) => 1",
        "(shl (shl x A) B) => (shl x (add A B)) if (bit_and (cmp_ult A W) (cmp_ult B (sub W A)))",
        "(add (shl x A) (shl y A)) => (shl (add x y) A)",
        "(select (cmp_eq x 0) y (add y 1)) => (add y (cmp_ne x 0))",
    }) |line| {
        errdefer std.debug.print("{s}\n", .{line});
        try t.expect(wrong(try read(a, line), 20_000) == null);
    }
    for ([_][]const u8{ "", "x => x", "(add x W) => x", "(add x A) => x if x", "(add x A) => (add x B)", "(add x A) => (add x (add A B))", "(add x y)", "(add x) => x", "(add x y) => z", "(add x y) => A", "(add x y) => (add x (add x (add x y)))", "(add x y) => (add (sub x 1) (sub y 1))", "(add x y) => (add x (select x y 1))", "(add x y) => (add x (gep x y 1))", "(add x y) => x if pow2(A)", "(call x y) => x", "(add x y) => x if maybe", "(op x y) => x", "(add x y)) => x", "(gep x y z) => x", "(add (low8 x) y) => x", "(add x A+B) => x", "(add x y) => (gep x y 1)" }) |line| {
        errdefer std.debug.print("{s}\n", .{line});
        try t.expectError(error.NoChoice, read(a, line));
    }
}

test "a function is rewritten by a rule from a file" {
    const t = std.testing;
    const choices = @import("choices.zig");
    defer choices.forget(t.allocator);
    var bad: []const u8 = "";
    // The table has nothing for x ^ (x & y): only on some machines is x & ~y one instruction.
    for ([_]bool{ false, true }) |with| {
        if (with) try choices.read(t.allocator, "rule (bit_xor x (bit_and y z)) => (sub x z) if always # a remark\n", &bad);
        var b = try ssa.SsaBuilder.init(t.allocator, "f", &.{ .u64, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.bitXor(try b.param(0), try b.bitAnd(try b.param(1), try b.param(2))));
        var f = try b.finish();
        defer f.deinit(t.allocator);
        _ = try @import("pipeline.zig").optimizeFunc(t.allocator, &f);
        try t.expectEqual(with, std.mem.findScalar(Op, f.insts.items(.op), .sub) != null);
    }
}

test "a rule from a file puts one instruction before another" {
    const t = std.testing;
    const choices = @import("choices.zig");
    defer choices.forget(t.allocator);
    var bad: []const u8 = "";
    try choices.read(t.allocator, "rule (add (shl x A) (shl y A)) => (shl (add x y) A)\n", &bad);
    var b = try ssa.SsaBuilder.init(t.allocator, "f", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const three = try b.constU64(3);
    const x, const y = .{ try b.shl(try b.param(0), three), try b.shl(try b.param(1), three) };
    try b.ret(try b.add(x, y));
    var f = try b.finish();
    defer f.deinit(t.allocator);
    _ = try @import("pipeline.zig").optimizeFunc(t.allocator, &f);
    try ssa.validateFunc(t.allocator, &f, null);
    var count: std.EnumArray(Op, u32) = .initFill(0);
    for (f.insts.items(.op)) |op| count.getPtr(op).* += 1;
    try t.expectEqual([2]u32{ 1, 1 }, .{ count.get(.shl), count.get(.add) });
}

test "a rule from a file makes a select of a word and of another select" {
    const t = std.testing;
    const choices = @import("choices.zig");
    defer choices.forget(t.allocator);
    var bad: []const u8 = "";
    try choices.read(t.allocator, "rule (add x (sub 0 y)) => (select y x 3)\nrule (select (cmp_ult x y) z x) => (select x y z)\n", &bad);
    var b = try ssa.SsaBuilder.init(t.allocator, "f", &.{ .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x, const y, const z = .{ try b.param(0), try b.param(1), try b.param(2) };
    const sum = try b.add(x, try b.sub(try b.constU64(0), y));
    try b.ret(try b.mul(sum, try b.select(.u64, try b.cmp(.cmp_ult, x, y), z, x)));
    var f = try b.finish();
    defer f.deinit(t.allocator);
    _ = try @import("pipeline.zig").optimizeFunc(t.allocator, &f);
    var count: std.EnumArray(Op, u32) = .initFill(0);
    for (f.insts.items(.op)) |op| count.getPtr(op).* += 1;
    try t.expectEqual([4]u32{ 2, 0, 0, 0 }, .{ count.get(.select), count.get(.sub), count.get(.add), count.get(.cmp_ult) });
}
