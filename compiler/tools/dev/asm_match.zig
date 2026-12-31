//! Finds the parts of two programs that do the same, although names, inlining, order and registers differ.
//!
//! A part is a function or a loop. The loops that a compiler makes out of one, such as a vector loop and what handles
//! its rest, are one part. Each part has marks: constants, text and tables, functions outside, kinds of work, sizes of
//! memory access. As in BinDiff a mark says more the fewer parts have it, and sure pairs lead to others along calls.
//! Unlike there a loop is matched against all loops, wherever it stands, since inlining moves loops between functions.
//!
//! How sure a pair is comes from counting. A shared mark that one part in 2^n has is n bits for the pair, a mark that
//! one side lacks is evidence against. The chance of a pair is its evidence against that of every other partner and of
//! having none. Two equally good partners therefore give one half each, which is not reported as a match.
const std = @import("std");
const arm = @import("asm_arm64.zig");
const flow = @import("asm_flow.zig");
const S = []const u8;
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Function = flow.Function;
const Program = flow.Program;
const assert = std.debug.assert;
const mem = std.mem;
const testing = std.testing;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const StringHashMapUnmanaged = std.StringHashMapUnmanaged;
const enums = std.enums;
const math = std.math;

/// A pair is one from this chance on, in both directions.
pub const sure_min = 0.6;
/// Marks come in groups that say the same, so each bit counts for less.
const trust = 0.5;
/// A mark on one side only takes away this part of what it would give: compilers and inlining differ.
const missing = 0.3;
const same_name_bits = 24;
const same_last_name_bits = 14;
/// Both have a name and it differs. Two compilers may name one closure or one generic function in two ways.
const other_name_bits = -8;
/// For a pair of parts whose neighbours by calls or nesting are a pair.
const neighbour_bits = 5;
/// A mark that more parts than this have finds no partner by itself.
const common = 96;
const rounds = 4;
/// Instructions of a function that a compiler may well put inline.
const inlined_max = 100;

pub const Part = struct {
    function: u32,
    /// Empty: the function itself.
    loops: []const u32,
    marks: []const Mark,

    pub fn isLoop(part: Part) bool {
        return part.loops.len > 0;
    }
};

/// The hash of what a mark says, with its kind in the lowest bits.
pub const Mark = u64;
const Kind = enum(u3) { constant, small, data, import, work, access, shape };

/// All marks of a kind give at most so many bits. A function with a case for each of 40 numbers has those in common
/// with every other such function, so they are one fact and not 40.
const most_bits: enums.EnumArray(Kind, f32) = .init(.{
    .constant = 60,
    .small = 14,
    .data = 60,
    .import = 40,
    .work = 14,
    .access = 6,
    .shape = 5,
});

fn markOf(kind: Kind, value: anytype) Mark {
    var hash: std.hash.Wyhash = .init(@backingInt(kind));
    if (@TypeOf(value) == S) hash.update(value) else hash.update(mem.asBytes(&@as(u64, value)));
    return hash.final() & ~@as(u64, 7) | @backingInt(kind);
}

fn kindOf(mark: Mark) Kind {
    return @fromBackingInt(@as(u3, @truncate(mark)));
}

pub const Pair = struct { a: u32, b: u32, sure: f32 };

pub const Side = struct {
    p: *const Program,
    parts: []const Part,
    /// The part of each function, by function.
    whole: []const u32,

    pub fn init(a: Allocator, p: *const Program) !Side {
        var parts: ArrayList(Part) = .empty;
        const whole = try a.alloc(u32, p.functions.len);
        for (p.functions, whole, 0..) |function, *own, i| {
            own.* = @intCast(parts.items.len);
            try parts.append(a, .{
                .function = @intCast(i),
                .loops = &.{},
                .marks = try marks(a, p, function, null),
            });
            try families(a, p, @intCast(i), &parts);
        }
        return .{ .p = p, .parts = parts.items, .whole = whole };
    }

    /// The innermost part that holds the block, then the one around it.
    pub fn partOf(side: Side, function: u32, loop: ?u32) u32 {
        const own = side.whole[function];
        const wanted = loop orelse return own;
        for (side.parts[own + 1 ..], own + 1..) |part, i| {
            if (part.function != function) break;
            if (mem.findScalar(u32, part.loops, wanted) != null) return @intCast(i);
        }
        unreachable; // Each loop is in one family.
    }

    pub fn around(side: Side, part: u32) ?u32 {
        const one = side.parts[part];
        if (!one.isLoop()) return null;
        const function = side.p.functions[one.function];
        return side.partOf(one.function, function.loops[one.loops[0]].parent);
    }
};

/// The loops that a compiler makes out of one: a vector loop and the one for the items that remain, or an unrolled loop
/// and its rest. The one is right after the other, neither has loops inside.
fn sameLoop(p: *const Program, function: Function, a: u32, b: u32, work: []const []const Mark) bool {
    const x = function.loops[a];
    const y = function.loops[b];
    if (x.parent != y.parent or innerOf(function, &.{ a, b }) != 0) return false;
    if (!leadsTo(function, x, y) and !leadsTo(function, y, x)) return false;
    const wide = isWide(p, function, x) != isWide(p, function, y);
    return wide or work[a].len > 1 and likeness(work[a], work[b]) >= 0.6;
}

/// From an exit of the one to the head of the other in a few blocks, without another loop on the way.
fn leadsTo(function: Function, from: flow.Loop, to: flow.Loop) bool {
    const near = 6;
    var todo: [32]struct { block: u32, steps: u8 } = undefined;
    var count: usize = 0;
    for (from.blocks) |block| {
        for (function.blocks[block].next) |next| {
            if (from.holds(next) or count == todo.len) continue;
            todo[count] = .{ .block = next, .steps = 0 };
            count += 1;
        }
    }
    var at: usize = 0;
    // `todo` only grows to its size.
    while (at < count) : (at += 1) {
        const here = todo[at];
        if (here.block == to.head) return true;
        const block = function.blocks[here.block];
        if (here.steps == near or block.loop != from.parent) continue;
        for (block.next) |next| {
            if (count < todo.len) {
                todo[count] = .{ .block = next, .steps = here.steps + 1 };
                count += 1;
            }
        }
    }
    return false;
}

fn isWide(p: *const Program, function: Function, loop: flow.Loop) bool {
    for (loop.blocks) |block| {
        for (p.body(function.blocks[block])) |insn| {
            if (insn.isVector() and insn.kind == .plain and !insn.is("movi") and !insn.is("dup")) return true;
        }
    }
    return false;
}

fn families(a: Allocator, p: *const Program, at: u32, parts: *ArrayList(Part)) !void {
    const function = p.functions[at];
    const taken = try a.alloc(bool, function.loops.len);
    defer a.free(taken);
    @memset(taken, false);
    const work = try a.alloc([]const Mark, function.loops.len);
    for (work, function.loops) |*kinds, loop| kinds.* = try workOf(a, p, function, loop);
    for (function.loops, 0..) |loop, i| {
        if (taken[i]) continue;
        var members: ArrayList(u32) = .empty;
        try members.append(a, @intCast(i));
        for (function.loops[i + 1 ..], i + 1..) |other, j| {
            if (taken[j] or other.parent != loop.parent) continue;
            const joins = for (members.items) |member| {
                if (sameLoop(p, function, member, @intCast(j), work)) break true;
            } else false;
            if (!joins) continue;
            taken[j] = true;
            try members.append(a, @intCast(j));
        }
        try parts.append(a, .{
            .function = at,
            .loops = members.items,
            .marks = try marks(a, p, function, members.items),
        });
    }
}

/// Shared marks among all marks of two sorted lists.
fn likeness(a: []const Mark, b: []const Mark) f32 {
    if (a.len + b.len == 0) return 0;
    var shared: usize = 0;
    var i: usize = 0;
    var j: usize = 0;
    while (i < a.len and j < b.len) {
        if (a[i] == b[j]) {
            shared += 1;
            i += 1;
            j += 1;
        } else if (a[i] < b[j]) i += 1 else j += 1;
    }
    return @as(f32, @floatFromInt(shared)) / @as(f32, @floatFromInt(a.len + b.len - shared));
}

fn workOf(a: Allocator, p: *const Program, function: Function, loop: flow.Loop) ![]const Mark {
    var out: ArrayList(Mark) = .empty;
    for (loop.blocks) |block| {
        for (p.body(function.blocks[block])) |insn| {
            if (workName(insn)) |name| try out.append(a, markOf(.work, name));
        }
    }
    return sorted(out.items);
}

fn sorted(all: []Mark) []const Mark {
    mem.sort(Mark, all, {}, std.sort.asc(Mark));
    var n: usize = 0;
    for (all) |mark| {
        if (n > 0 and all[n - 1] == mark) continue;
        all[n] = mark;
        n += 1;
    }
    return all[0..n];
}

const names = std.StaticStringMap(S).initComptime(.{
    .{ "eor", "xor" },             .{ "eor3", "xor" },       .{ "mul", "multiply" },    .{ "madd", "multiply" },
    .{ "msub", "remainder" },      .{ "umulh", "high" },     .{ "umull", "multiply" },  .{ "smull", "multiply" },
    .{ "umaddl", "multiply" },     .{ "mla", "multiply" },   .{ "umlal", "multiply" },  .{ "umull2", "multiply" },
    .{ "sdiv", "divide" },         .{ "udiv", "divide" },    .{ "clz", "zeros" },       .{ "rbit", "zeros" },
    .{ "ctz", "zeros" },           .{ "cnt", "ones" },       .{ "rev", "reverse" },     .{ "rev32", "reverse" },
    .{ "rev16", "reverse" },       .{ "ror", "rotate" },     .{ "extr", "rotate" },     .{ "fadd", "float add" },
    .{ "fsub", "float add" },      .{ "fmul", "float mul" }, .{ "fmadd", "float mul" }, .{ "fmla", "float mul" },
    .{ "fmsub", "float mul" },     .{ "fdiv", "float div" }, .{ "fsqrt", "root" },      .{ "fcmp", "float compare" },
    .{ "fcmgt", "float compare" }, .{ "scvtf", "to float" }, .{ "ucvtf", "to float" },  .{ "fcvtzs", "from float" },
    .{ "fcvtzu", "from float" },   .{ "tbl", "table" },      .{ "aese", "aes" },        .{ "aesd", "aes" },
    .{ "sha256h", "sha256" },      .{ "sha512h", "sha512" }, .{ "pmull", "carryless" }, .{ "crc32x", "crc" },
    .{ "crc32cx", "crc" },         .{ "crc32b", "crc" },     .{ "crc32cb", "crc" },     .{ "umulh", "high" },
    .{ "svc", "system" },          .{ "bic", "and not" },    .{ "bics", "and not" },    .{ "and", "and" },
    .{ "ands", "and" },            .{ "tst", "and" },        .{ "orr", "or" },          .{ "orn", "or not" },
    .{ "bsl", "choose" },          .{ "umaxv", "largest" },  .{ "umax", "largest" },    .{ "umin", "smallest" },
    .{ "uminv", "smallest" },      .{ "smax", "largest" },   .{ "smin", "smallest" },   .{ "abs", "distance" },
    .{ "uabd", "distance" },       .{ "uabdl", "distance" },
});

/// The kind of work, the same for one value and for a vector. Null for what every loop does.
fn workName(insn: arm.Insn) ?S {
    // The highest bit moved to the lowest: of 64 bits, or of each byte in a vector.
    const shifts = [_]S{ "lsr", "asr", "ushr", "sshr", "usra", "ssra" };
    for (shifts) |op| {
        if (insn.is(op)) {
            const reg = insn.operand(0);
            const bits: i64 = if (insn.lane > 0)
                8 * @as(i64, insn.lane)
            else if (reg.len > 0 and reg[0] == 'w')
                32
            else
                64;
            return if (insn.constant == bits - 1) "top bit" else null;
        }
    }
    return names.get(insn.op);
}

fn marks(a: Allocator, p: *const Program, function: Function, members: ?[]const u32) ![]const Mark {
    var out: ArrayList(Mark) = .empty;
    if (members) |list| {
        for (list) |i| {
            for (function.loops[i].blocks) |block| try blockMarks(a, p, function, block, false, &out);
        }
        try out.append(a, markOf(.shape, @as(u64, innerOf(function, list))));
    } else {
        for (0..function.blocks.len) |block| try blockMarks(a, p, function, @intCast(block), false, &out);
        try out.append(a, markOf(.shape, 100 + @as(u64, function.loops.len)));
        for (function.calls) |call| if (p.importOf(call.to)) |name| try out.append(a, markOf(.import, name));
    }
    return sorted(out.items);
}

fn innerOf(function: Function, members: []const u32) usize {
    var n: usize = 0;
    for (function.loops) |loop| {
        const parent = loop.parent orelse continue;
        if (mem.findScalar(u32, members, parent) != null) n += 1;
    }
    return n;
}

fn calleeMarks(a: Allocator, p: *const Program, callee: Function, out: *ArrayList(Mark)) !void {
    if (callee.end - callee.first > inlined_max or callee.loops.len > 0) return;
    for (0..callee.blocks.len) |block| try blockMarks(a, p, callee, @intCast(block), true, out);
}

fn blockMarks(
    a: Allocator,
    p: *const Program,
    function: Function,
    at: u32,
    inner: bool,
    out: *ArrayList(Mark),
) Allocator.Error!void {
    const block = function.blocks[at];
    if (block.dominator == null) return;
    for (p.body(block), block.first..) |insn, i| {
        if (workName(insn)) |name| try out.append(a, markOf(.work, name));
        if (insn.mem) |access| {
            if (!arm.isStackBase(access.base) and access.size <= 8) {
                const kind: u64 = if (insn.kind == .store) 100 else 0;
                try out.append(a, markOf(.access, kind + access.each));
            }
        }
        switch (insn.kind) {
            .call, .call_register => if (p.callAt(function, @intCast(i))) |to| {
                if (p.importOf(to)) |name| try out.append(a, markOf(.import, name));
                // The other side may have a small function inline. Its own marks count for both that way.
                if (to == .function and !inner) try calleeMarks(a, p, p.functions[to.function], out);
            },
            .plain => try plainMarks(a, p, function, @intCast(i), insn, out),
            else => {},
        }
    }
}

fn plainMarks(
    a: Allocator,
    p: *const Program,
    function: Function,
    at: u32,
    insn: arm.Insn,
    out: *ArrayList(Mark),
) !void {
    // Distances in memory and room on the stack are the compiler's own.
    if (insn.reads.isSet(arm.sp) or insn.writes.isSet(arm.sp) or insn.is("adrp")) return;
    if (insn.constant) |given| {
        if (!insn.is("movk")) {
            try constantMarks(a, p, at, insn, given, out);
        }
    }
    if (!insn.is("add") and !insn.is("adr") and !insn.is("movk") or insn.lane != 0) {
        // What a register holds from before the loop: a wanted byte in all lanes, a multiplier.
        if (insn.is("mul") or
            insn.is("eor") or
            insn.is("cmeq") or
            insn.is("cmhi") or
            insn.is("and") or
            insn.is("udiv") or
            insn.is("sdiv"))
        {
            var it = insn.reads.iterator(.{});
            while (it.next()) |reg| {
                if (reg == arm.flags) continue;
                const value = flow.valueOf(p, function, at, @intCast(reg)) orelse continue;
                if (value != .number) continue;
                const number = value.number;
                // The other side may multiply instead, and then only the odd part shows.
                const odd = insn.is("udiv") or insn.is("sdiv");
                try numberMarks(a, if (odd and number != 0) number >> @intCast(@ctz(number)) else number, out);
            }
        }
        return;
    }
    const value = flow.valueOf(p, function, at + 1, insn.first() orelse return) orelse return;
    if (value != .number) return;
    if (p.image.constant(value.number, 8)) |bytes| {
        if (!mem.allEqual(u8, bytes, 0)) try out.append(a, markOf(.data, bytes));
    } else if (insn.is("movk")) try numberMarks(a, value.number, out);
}

/// A comparison with 9 or less is one with less than 10.
fn constantMarks(a: Allocator, p: *const Program, at: u32, insn: arm.Insn, given: i64, out: *ArrayList(Mark)) !void {
    var value: u64 = @bitCast(given);
    const compares = insn.is("cmp") or insn.is("subs") or insn.is("cmhi") or insn.is("cmgt");
    if (compares and at + 1 < p.insns.len) {
        const how = p.insns[at + 1].condition();
        for ([_]S{ "hi", "ls", "gt", "le" }) |one| {
            if (mem.eql(u8, how, one)) value +%= 1;
        }
    }
    // Shifts by whole bytes and steps of a counter say nothing.
    if (value < 3 and !insn.is("cmp") or insn.is("lsl") or insn.is("lsr") or insn.is("ubfx")) return;
    try numberMarks(a, value, out);
}

fn numberMarks(a: Allocator, value: u64, out: *ArrayList(Mark)) !void {
    var plain = value;
    // The same byte in each byte of a word is a search for that byte.
    const byte = value & 0xff;
    if (value > 0xffff and (value == byte * 0x0101010101010101 or value == byte * 0x01010101)) plain = byte;
    if (divisorOf(plain)) |divisor| plain = divisor;
    try out.append(a, markOf(if (plain < 256) .small else .constant, plain));
}

/// The number that a multiplication by `factor`, high half or shifted, divides by: ceil(2^k / d). Only its odd part,
/// 5 for 10 and 125 for 1000: the twos in it are a shift.
pub fn divisorOf(factor: u64) ?u64 {
    const bits: u7 = 64 - @clz(factor);
    // A short factor is near the quotient of too many pairs.
    if (bits < 27) return null;
    for (bits..bits + 17) |shift| {
        const power = @as(u128, 1) << @intCast(shift);
        const divisor = (power + factor / 2) / factor;
        if (divisor < 3 or divisor > 100_000 or math.isPowerOfTwo(divisor)) continue;
        if ((power + divisor - 1) / divisor == factor) return @intCast(divisor);
    }
    return null;
}

const Candidate = struct { b: u32, bits: f32 };

pub const Matches = struct {
    pairs: []const Pair,
    /// By part, the index of its pair.
    a: []const ?u32,
    b: []const ?u32,
    /// By part of A: the best partner that is not sure enough, for the reader to look at.
    near: []const ?Pair,
};

/// Of each part and what runs inside it, as a share of the time of its program.
pub const Heat = struct {
    a: []const f32,
    b: []const f32,
    /// The time of A over that of B.
    ratio: f32,
};
/// Parts with less than this are matched only by their marks.
const hot_min = 0.01;

pub const Options = struct {
    heat: ?Heat = null,
    /// Compare names too. A test of the rest leaves them out.
    use_names: bool = true,
};

pub fn match(gpa: Allocator, a: Side, b: Side, options: Options) !Matches {
    var m: Matcher = try .init(gpa, a, b, options);
    for (0..rounds) |_| if (!try m.round()) break;
    // The time of a program is in few parts. Among those alone less evidence tells one from the others.
    if (options.heat != null) {
        m.only_hot = true;
        for (0..rounds) |_| if (!try m.round()) break;
    }
    const near = try gpa.alloc(?Pair, a.parts.len);
    for (near, 0..) |*best, i| {
        best.* = null;
        if (m.of_a[i] != null) continue;
        const found = m.best(try m.candidates(.a, @intCast(i))) orelse continue;
        best.* = .{ .a = @intCast(i), .b = found.b, .sure = found.sure };
    }
    return .{ .pairs = m.pairs.items, .a = m.of_a, .b = m.of_b, .near = near };
}

const Which = enum { a, b };

const Matcher = struct {
    gpa: Allocator,
    a: Side,
    b: Side,
    options: Options,
    /// Parts of each side with a mark, for functions and loops apart.
    in_a: AutoHashMapUnmanaged(Mark, []const u32),
    in_b: AutoHashMapUnmanaged(Mark, []const u32),
    callers_a: []const []const u32,
    callers_b: []const []const u32,
    keys_a: []const Names,
    keys_b: []const Names,
    by_last_a: StringHashMapUnmanaged(ArrayList(u32)),
    by_last_b: StringHashMapUnmanaged(ArrayList(u32)),
    of_a: []?u32,
    of_b: []?u32,
    pairs: ArrayList(Pair) = .empty,
    only_hot: bool = false,

    fn init(gpa: Allocator, a: Side, b: Side, options: Options) !Matcher {
        const of_a = try gpa.alloc(?u32, a.parts.len);
        const of_b = try gpa.alloc(?u32, b.parts.len);
        @memset(of_a, null);
        @memset(of_b, null);
        const keys_a = try namesOf(gpa, a.p);
        const keys_b = try namesOf(gpa, b.p);
        var m: Matcher = .{
            .gpa = gpa,
            .a = a,
            .b = b,
            .options = options,
            .in_a = try index(gpa, a),
            .in_b = try index(gpa, b),
            .callers_a = try callersOf(gpa, a.p),
            .callers_b = try callersOf(gpa, b.p),
            .keys_a = keys_a,
            .keys_b = keys_b,
            .by_last_a = try byLast(gpa, keys_a),
            .by_last_b = try byLast(gpa, keys_b),
            .of_a = of_a,
            .of_b = of_b,
        };
        // Both start at the same point.
        const from = entryOf(a) orelse return m;
        const to = entryOf(b) orelse return m;
        try m.add(.{ .a = from, .b = to, .sure = 1 });
        return m;
    }

    fn add(m: *Matcher, pair: Pair) !void {
        assert(m.of_a[pair.a] == null);
        assert(m.of_b[pair.b] == null);
        const id: u32 = @intCast(m.pairs.items.len);
        m.of_a[pair.a] = id;
        m.of_b[pair.b] = id;
        try m.pairs.append(m.gpa, pair);
    }

    /// Adds the pairs that are sure in both directions, given those of the rounds before.
    fn round(m: *Matcher) !bool {
        var found: ArrayList(Pair) = .empty;
        for (0..m.a.parts.len) |i| {
            if (m.of_a[i] != null) continue;
            if (m.only_hot and m.options.heat.?.a[i] < hot_min) continue;
            const there = m.best(try m.candidates(.a, @intCast(i))) orelse continue;
            if (there.sure < sure_min) continue;
            const back = m.best(try m.candidates(.b, there.b)) orelse continue;
            if (back.b != i or back.sure < sure_min) continue;
            try found.append(m.gpa, .{ .a = @intCast(i), .b = there.b, .sure = @min(there.sure, back.sure) });
        }
        for (found.items) |pair| try m.add(pair);
        return found.items.len > 0;
    }

    const Best = struct { b: u32, sure: f32 };

    /// The likeliest partner and its chance, among the others and none.
    fn best(m: Matcher, list: []const Candidate) ?Best {
        _ = m;
        if (list.len == 0) return null;
        var top = list[0];
        for (list) |one| {
            if (one.bits > top.bits) {
                top = one;
            }
        }
        // Relative to the best, so that the powers stay in range.
        var sum: f32 = math.exp2(-top.bits);
        for (list) |one| sum += math.exp2(@max(-100, one.bits - top.bits));
        return .{ .b = top.b, .sure = 1 / sum };
    }

    /// Free parts of the other side that share something, with their evidence.
    fn candidates(m: *Matcher, from: Which, part: u32) ![]const Candidate {
        const own = if (from == .a) m.a.parts[part] else m.b.parts[part];
        const there = if (from == .a) m.b else m.a;
        const taken = if (from == .a) m.of_b else m.of_a;
        const holders = if (from == .a) &m.in_b else &m.in_a;
        var seen: std.AutoArrayHashMapUnmanaged(u32, void) = .empty;
        for (own.marks) |mark| {
            const list = holders.get(mark) orelse continue;
            if (list.len > common) continue;
            for (list) |other| if (there.parts[other].isLoop() == own.isLoop()) try seen.put(m.gpa, other, {});
        }
        var unknown = m.prior(there);
        if (m.only_hot) {
            const hot = if (from == .a) m.options.heat.?.b else m.options.heat.?.a;
            var count: f32 = 1;
            for (hot, 0..) |share, i| {
                if (share < hot_min or taken[i] != null or there.parts[i].isLoop() != own.isLoop()) continue;
                count += 1;
                try seen.put(m.gpa, @intCast(i), {});
            }
            unknown = 0.5 * math.log2(count) + 1;
        }
        if (!own.isLoop()) try m.named(from, own.function, &seen);
        try m.neighbours(from, part, &seen);
        var out: ArrayList(Candidate) = .empty;
        for (seen.keys()) |other| {
            if (taken[other] != null) continue;
            const bits = if (from == .a) m.evidence(part, other) else m.evidence(other, part);
            try out.append(m.gpa, .{ .b = other, .bits = bits - unknown });
        }
        return out.items;
    }

    /// Any one part of the other side is unlikely to be the partner before anything is known.
    fn prior(m: Matcher, there: Side) f32 {
        _ = m;
        return 0.5 * math.log2(@as(f32, @floatFromInt(there.parts.len + 1)));
    }

    fn named(m: *Matcher, from: Which, function: u32, seen: *std.AutoArrayHashMapUnmanaged(u32, void)) !void {
        if (!m.options.use_names) return;
        const own = if (from == .a) m.keys_a[function] else m.keys_b[function];
        const there = if (from == .a) &m.by_last_b else &m.by_last_a;
        const whole = if (from == .a) m.b.whole else m.a.whole;
        const list = there.get(own.last) orelse return;
        if (list.items.len > common) return;
        for (list.items) |other| try seen.put(m.gpa, whole[other], {});
    }

    /// What the partners of the functions and loops around this one have in the same place.
    fn neighbours(m: *Matcher, from: Which, part: u32, seen: *std.AutoArrayHashMapUnmanaged(u32, void)) !void {
        const here = if (from == .a) m.a else m.b;
        const there = if (from == .a) m.b else m.a;
        const own = here.parts[part];
        if (own.isLoop()) {
            const mate = m.partner(from, here.around(part) orelse return) orelse return;
            for (there.parts, 0..) |other, i| {
                if (other.isLoop() and other.function == there.parts[mate].function) {
                    try seen.put(m.gpa, @intCast(i), {});
                }
            }
            return;
        }
        const callers = if (from == .a) m.callers_a else m.callers_b;
        for (callers[own.function]) |caller| {
            const mate = m.partner(from, here.whole[caller]) orelse continue;
            for (there.p.functions[there.parts[mate].function].calls) |call| {
                if (call.to == .function) try seen.put(m.gpa, there.whole[call.to.function], {});
            }
        }
    }

    fn partner(m: Matcher, from: Which, part: u32) ?u32 {
        const pair = m.pairs.items[(if (from == .a) m.of_a[part] else m.of_b[part]) orelse return null];
        return if (from == .a) pair.b else pair.a;
    }

    /// Bits for these two being the same.
    fn evidence(m: Matcher, a: u32, b: u32) f32 {
        const left = m.a.parts[a];
        const right = m.b.parts[b];
        var shared: enums.EnumArray(Kind, f32) = .initFill(0);
        var lacking: enums.EnumArray(Kind, f32) = .initFill(0);
        var i: usize = 0;
        var j: usize = 0;
        while (i < left.marks.len or j < right.marks.len) {
            const x = if (i < left.marks.len) left.marks[i] else math.maxInt(u64);
            const y = if (j < right.marks.len) right.marks[j] else math.maxInt(u64);
            const mark = @min(x, y);
            (if (x == y) &shared else &lacking).getPtr(kindOf(mark)).* += m.rarity(mark);
            if (x <= y) i += 1;
            if (y <= x) j += 1;
        }
        var bits: f32 = 0;
        for (enums.values(Kind)) |kind| {
            const most = most_bits.get(kind);
            bits += trust * (@min(most, shared.get(kind)) - missing * @min(most, lacking.get(kind)));
        }
        if (m.options.heat) |heat| bits += alikeInTime(heat, a, b);
        if (left.isLoop()) {
            // The marks of a loop hold those of the loops inside, so the one around the partner looks like it.
            const leaf = innerOf(m.a.p.functions[left.function], left.loops) == 0;
            const other_leaf = innerOf(m.b.p.functions[right.function], right.loops) == 0;
            if (leaf != other_leaf) bits -= neighbour_bits;
            return bits + m.loopContext(a, b);
        }
        if (m.options.use_names) bits += m.nameBits(left.function, right.function);
        return bits + m.callContext(left.function, right.function);
    }

    /// The same work takes a similar time. It is weak evidence, as the difference is what this tool looks for.
    fn alikeInTime(heat: Heat, a: u32, b: u32) f32 {
        const x = heat.a[a] * heat.ratio;
        const y = heat.b[b];
        // Where neither runs, time says nothing.
        if (@max(x, y) < hot_min) return 0;
        const apart = @abs(math.log2(@max(x, 0.0005) / @max(y, 0.0005)));
        // Up to 8 times as slow is what a missed optimization does. 100 times is another function.
        if (apart > 4) return -2 * apart;
        const near = @max(-2, 2 - 1.5 * apart);
        // Around most of the program the time that is not inside says more: that is what leads to all the work.
        if (@max(heat.a[a], heat.b[b]) < 0.5) return near;
        const left = @max(1 - heat.a[a], 0.002) / @max(1 - heat.b[b], 0.002);
        return near + @max(-8, 3 - @abs(math.log2(left)));
    }

    /// How many bits it takes to name the parts that have it.
    fn rarity(m: Matcher, mark: Mark) f32 {
        const have = (if (m.in_a.get(mark)) |list| list.len else 0) + (if (m.in_b.get(mark)) |list| list.len else 0);
        const all = m.a.parts.len + m.b.parts.len;
        return math.log2(@as(f32, @floatFromInt(all + 1)) / @as(f32, @floatFromInt(@max(have, 1))));
    }

    fn nameBits(m: Matcher, a: u32, b: u32) f32 {
        const x = m.keys_a[a];
        const y = m.keys_b[b];
        if (x.path.len == 0 or y.path.len == 0) return 0;
        if (x.last.len == 0 or !mem.eql(u8, x.last, y.last)) return other_name_bits;
        // Many instances of one generic function share a name, and then it only narrows the choice.
        return if (mem.eql(u8, x.path, y.path)) same_name_bits else same_last_name_bits;
    }

    /// In a pair of loops around, or of functions around, or not.
    fn loopContext(m: Matcher, a: u32, b: u32) f32 {
        const x = m.a.around(a) orelse return 0;
        const y = m.b.around(b) orelse return 0;
        const to = m.partner(.a, x);
        // In a pair of functions with a loop each there is nothing to choose, so the size of the program is no matter.
        if (to == y) return neighbour_bits + m.prior(m.b) - 0.5 * math.log2(loopsIn(m.b, y) + 1);
        const own = m.partner(.a, m.a.whole[m.a.parts[a].function]) orelse return 0;
        return if (own == m.b.whole[m.b.parts[b].function]) 0.5 * neighbour_bits else -0.25 * neighbour_bits;
    }

    /// Loops directly inside the part.
    fn loopsIn(side: Side, part: u32) f32 {
        var n: f32 = 0;
        for (side.parts[part + 1 ..], part + 1..) |other, i| {
            if (other.function != side.parts[part].function) break;
            if (side.around(@intCast(i)) == part) n += 1;
        }
        return n;
    }

    fn callContext(m: Matcher, a: u32, b: u32) f32 {
        var bits: f32 = 0;
        for (m.callers_a[a]) |caller| {
            const to = m.partner(.a, m.a.whole[caller]) orelse continue;
            for (m.callers_b[b]) |other| {
                if (m.b.whole[other] == to) {
                    bits += neighbour_bits;
                }
            }
        }
        for (m.a.p.functions[a].calls) |call| {
            if (call.to != .function) continue;
            const to = m.partner(.a, m.a.whole[call.to.function]) orelse continue;
            for (m.b.p.functions[b].calls) |other| {
                if (other.to != .function or m.b.whole[other.to.function] != to) continue;
                bits += neighbour_bits;
                break;
            }
        }
        // Calls of one function from many places are one fact.
        return @min(bits, 4 * neighbour_bits);
    }
};

fn entryOf(side: Side) ?u32 {
    const insn = side.p.at(side.p.image.entry) orelse return null;
    return side.whole[side.p.functionOf(insn) orelse return null];
}

fn index(gpa: Allocator, side: Side) !AutoHashMapUnmanaged(Mark, []const u32) {
    var lists: AutoHashMapUnmanaged(Mark, ArrayList(u32)) = .empty;
    for (side.parts, 0..) |part, i| {
        for (part.marks) |mark| {
            const entry = try lists.getOrPut(gpa, mark);
            if (!entry.found_existing) entry.value_ptr.* = .empty;
            try entry.value_ptr.append(gpa, @intCast(i));
        }
    }
    var out: AutoHashMapUnmanaged(Mark, []const u32) = .empty;
    var it = lists.iterator();
    while (it.next()) |entry| try out.put(gpa, entry.key_ptr.*, entry.value_ptr.items);
    return out;
}

fn callersOf(gpa: Allocator, p: *const Program) ![]const []const u32 {
    const lists = try gpa.alloc(ArrayList(u32), p.functions.len);
    @memset(lists, .empty);
    for (p.functions, 0..) |function, i| {
        for (function.calls) |call| {
            if (call.to != .function) continue;
            const list = &lists[call.to.function];
            if (mem.findScalar(u32, list.items, @intCast(i)) == null) try list.append(gpa, @intCast(i));
        }
    }
    const out = try gpa.alloc([]const u32, lists.len);
    for (out, lists) |*to, from| to.* = from.items;
    return out;
}

/// A symbol without what the compilers add, `rows::sum_rows`, and its last word.
pub const Names = struct { path: S = "", last: S = "" };

fn namesOf(gpa: Allocator, p: *const Program) ![]const Names {
    const out = try gpa.alloc(Names, p.functions.len);
    for (out, p.functions) |*to, function| {
        to.* = .{};
        if (function.names.len == 0) continue;
        const path = try readable(gpa, function.names[0].name);
        to.* = .{ .path = path, .last = lastWord(path) };
    }
    return out;
}

/// Empty for a closure: a program has many.
fn lastWord(path: S) S {
    const at = mem.findLast(u8, path, "::") orelse return path;
    const word = path[at + 2 ..];
    return if (mem.find(u8, word, "closure}") != null) "" else word;
}

fn byLast(gpa: Allocator, keys: []const Names) !StringHashMapUnmanaged(ArrayList(u32)) {
    var out: StringHashMapUnmanaged(ArrayList(u32)) = .empty;
    for (keys, 0..) |key, i| {
        if (key.last.len == 0) continue;
        const entry = try out.getOrPut(gpa, key.last);
        if (!entry.found_existing) entry.value_ptr.* = .empty;
        try entry.value_ptr.append(gpa, @intCast(i));
    }
    return out;
}

/// The words of a mangled Rust symbol, both the old way, `_ZN4rows8sum_rows17h…E`, and the new one, `_RNvCs…_4rows8sum_rows`.
/// Anything else is a C name and stays.
pub fn readable(gpa: Allocator, symbol: S) !S {
    const name = mem.trimStart(u8, symbol, "_");
    const old = mem.startsWith(u8, name, "ZN");
    if (!old and !mem.startsWith(u8, name, "R")) return symbol;
    if (!old and symbol.len == name.len) return symbol;
    var out: ArrayList(u8) = .empty;
    var at: usize = if (old) 2 else 1;
    while (at < name.len) {
        const c = name[at];
        if (std.ascii.isDigit(c)) {
            var size: usize = 0;
            while (at < name.len and std.ascii.isDigit(name[at])) : (at += 1) size = size *| 10 +| (name[at] - '0');
            // The new way keeps a word apart that starts with a digit.
            if (!old and at < name.len and name[at] == '_') at += 1;
            if (size > name.len - at) break;
            const word = if (size == 0) "{closure}" else name[at..][0..size];
            at += size;
            const is_hash = old and size == 17 and word[0] == 'h' and at < name.len and name[at] == 'E';
            if (is_hash) break;
            if (out.items.len > 0) try out.appendSlice(gpa, "::");
            try spelled(gpa, word, &out);
            continue;
        }
        if (!old and c == 's' or !old and c == 'B') {
            // A number in base 62 that tells two crates apart, or a place earlier in the name.
            const end = mem.findScalarPos(u8, name, at, '_') orelse break;
            at = if (mem.findNone(u8, name[at + 1 .. end], digits_62) == null) end + 1 else at + 1;
            continue;
        }
        at += 1;
    }
    return if (out.items.len == 0) symbol else out.items;
}

const escapes = [_][2]S{
    .{ "$SP$", "@" }, .{ "$BP$", "*" }, .{ "$RF$", "&" }, .{ "$LT$", "<" }, .{ "$GT$", ">" },
    .{ "$LP$", "(" }, .{ "$RP$", ")" }, .{ "$C$", "," },  .{ "..", "::" },
};

/// A word of the old way without its escapes, which `escape` in `src/rust/mono/symbols.zig` writes.
fn spelled(gpa: Allocator, word: S, out: *ArrayList(u8)) !void {
    var rest = if (mem.startsWith(u8, word, "_$")) word[1..] else word;
    next: while (rest.len > 0) {
        for (escapes) |escape| {
            if (mem.startsWith(u8, rest, escape[0])) {
                try out.appendSlice(gpa, escape[1]);
                rest = rest[escape[0].len..];
                continue :next;
            }
        }
        if (numbered(rest)) |escape| {
            if (@import("rust_escape").visible(escape.char))
                try out.print(gpa, "{u}", .{escape.char})
            else
                try out.appendSlice(gpa, rest[0..escape.len]);
            rest = rest[escape.len..];
            continue;
        }
        try out.append(gpa, rest[0]);
        rest = rest[1..];
    }
}

/// The character that `text` starts with, where its number stands for it: `$u2d$` is `-`.
fn numbered(text: S) ?struct { char: u21, len: usize } {
    if (!mem.startsWith(u8, text, "$u")) return null;
    var end: usize = 2;
    while (end < text.len and std.ascii.isHex(text[end])) end += 1;
    if (end == 2 or end == text.len or text[end] != '$') return null;
    const char = std.fmt.parseUnsigned(u21, text[2..end], 16) catch return null;
    return if (std.unicode.utf8ValidCodepoint(char)) .{ .char = char, .len = end + 1 } else null;
}

const digits_62 = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";

test "names lose what a compiler adds" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try testing.expectEqualStrings("rows::sum_rows", try readable(a, "_ZN4rows8sum_rows17h0000000000000013E"));
    try testing.expectEqualStrings("rows::sum_rows", try readable(a, "_RNvCs8agbAogSGIG_4rows8sum_rows"));
    const old = "_ZN42_$LT$core..fmt..Formatter$u20$as$u20$X$GT$3fmt28_$u7b$$u7b$closure$u7d$$u7d$17h0000000000000001E";
    try testing.expectEqualStrings("<core::fmt::Formatter as X>::fmt::{{closure}}", try readable(a, old));
    try testing.expectEqualStrings("K<-1>::'\\\u{e9}@", try readable(a, "_ZN15K$LT$$u2d$1$GT$20_$u27$$u5c$$ue9$$SP$E"));
    try testing.expectEqualStrings("$ua$", try readable(a, "_ZN4$ua$E"));
    try testing.expectEqualStrings("$u1b$::$u85$::$u2028$", try readable(a, "_ZN5$u1b$5$u85$7$u2028$E"));
    try testing.expectEqualStrings("$u202e$::$u200b$::$u301$", try readable(a, "_ZN7$u202e$7$u200b$6$u301$E"));
    try testing.expectEqualStrings("x$u4_1$::x$u+41$::xA", try readable(a, "_ZN7x$u4_1$7x$u+41$6x$u41$E"));
    try testing.expectEqualStrings("$u2_d$::$u+2d$::-", try readable(a, "_ZN6$u2_d$6$u+2d$5$u2d$E"));
    // No character has these numbers.
    try testing.expectEqualStrings("$u$ud800$$uzz$", try readable(a, "_ZN15_$u$ud800$$uzz$E"));
    try testing.expectEqualStrings("rows::main::{closure}", try readable(a, "_RNCNvCs8agbAogSGIG_4rows4main0B3_"));
    try testing.expectEqualStrings("sum_rows", try readable(a, "sum_rows"));
    try testing.expectEqualStrings("Rows", try readable(a, "Rows"));
}

test "the number behind a multiplication that divides" {
    try testing.expectEqual(5, divisorOf(0xcccccccd));
    try testing.expectEqual(5, divisorOf(0xcccccccccccccccd));
    try testing.expectEqual(125, divisorOf(0x10624dd3));
    try testing.expectEqual(null, divisorOf(0x9e3779b97f4a7c15));
    try testing.expectEqual(null, divisorOf(12));
}
