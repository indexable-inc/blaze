//! Loops that look for a byte, 16 bytes at first and then 64 at once, wherever they stand in a function.
//!
//! The loop takes one byte at address `a + i` each turn, goes on or leaves by what that byte is, and ends when the
//! counter meets a bound. It stays as it was. Vector code goes before it, passes over the turns that would not have
//! left, and enters the loop for the turn that may. So the loop still decides every way out and every value behind it.
//!
//! Passing over a turn changes nothing that the program can see:
//! - Nothing in the loop writes, calls or traps. Each operation is one of `harmless`, so an ordered or volatile load,
//!   or a test whose way out is a trap that the byte does not decide, is refused.
//! - What a turn leaves for the next one is its phis, and each grows by a constant. So the state after any number of
//!   turns is known without them.
//! - Whether a turn leaves the loop is a function of its byte alone, or of its byte and values that the loop does not
//!   change. A turn may take different ways through its blocks, as `x < 32 && x != 9` does, and each byte is followed
//!   on all ways it may take. `Stops` holds at least all bytes that stop it. A byte that only looks as if it did costs time: the loop
//!   takes over there and goes on by itself.
//!
//! The reads are `peek128`, which asks for two things and promises little:
//! - Its page must hold a byte that may be read. It always holds the one that the loop would read next: the first turn
//!   reads its byte whatever the bound is, and a later one is read as no byte before it stopped the loop and it lies
//!   below the bound. The bound alone would not prove it: `while i < most && p[i] != 0` may end long before `most`, in
//!   front of a page that is not there.
//! - All 16 bytes must lie in that page. An aligned block does, and so do the four of an aligned 64. The first 16 and
//!   the first 64 are not aligned, so they ask, and take the aligned block that holds their byte where the answer is no.
//! What lies outside of what the program may read has no value to rely on. Bytes before the first are shifted out of
//! the mask. Those behind the bound may only look like a hit: a hit behind the last turn becomes the last turn, which
//! the loop takes by itself, and no hit is missed for them, since the lowest one counts.
//!
//! Lines and words are short, so what a CPU cannot guess costs more than what it reads for nothing. Where a line starts
//! is as good as random: nothing here asks how its address is aligned, and one look decides all lines below 64 bytes.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const meaning = ssa.meaning;
const bit_count = @import("bit_count.zig");
const cost = @import("cost.zig");
const choices = @import("choices.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;

const eight_ones = 0x0101_0101_0101_0101;
const narrow = 16;
const wide = 64;

/// A fault for the tests to find.
pub const Plant = enum { nothing, page, before, behind, page64, before64, behind64 };
pub var planted: Plant = .nothing;

fn plant(comptime which: Plant) bool {
    return @import("builtin").is_test and planted == which;
}

const most_blocks = 16;
const most_insts = 64;

/// Whether a look at the loops may pay.
pub fn candidate(f: *const F) bool {
    if (f.attrs.cold or f.blocks.items.len < 3 or f.insts.len > cost.flow_insts) return false;
    const ops = f.insts.items(.op);
    return std.mem.findScalar(ssa.Op, ops, .load8) != null and std.mem.findScalar(ssa.Op, ops, .phi) != null;
}

/// For loops that ask at their end whether to go on. The code is for a CPU with vector registers.
pub fn run(a: A, f: *F, scratch: A) !bool {
    if (!candidate(f)) return false;
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    var changed: usize = 0;
    // The blocks behind these are ours, and a loop that was changed has a second way back to its header.
    for (0..f.blocks.items.len) |latch| {
        const loop = match(f, @intCast(latch)) orelse continue;
        try rewrite(a, f, &loop, arena.allocator());
        _ = arena.reset(.retain_capacity);
        changed += 1;
        if (changed == cost.searched_loops) break;
    }
    return changed != 0;
}

/// Which bytes stop the loop.
const Stops = struct {
    set: std.StaticBitSet(256) = .empty,
    /// Values from outside of the loop. A byte that equals one stops it, and one that is its low byte may.
    needles: [cost.searched_tests]Id = undefined,
    len: usize = 0,

    /// The set as spans on the circle of the bytes, where 0 comes after 255. Null if there are too many.
    fn spans(s: *const Stops, out: *[cost.searched_tests]Span) ?[]const Span {
        var len: usize = 0;
        for (0..256) |byte| {
            if (!s.set.isSet(byte) or s.set.isSet((byte + 255) % 256)) continue;
            if (len == out.len) return null;
            var more: usize = 0;
            while (s.set.isSet((byte + more + 1) % 256)) more += 1;
            out[len] = .{ .first = @intCast(byte), .more = @intCast(more) };
            len += 1;
        }
        return out[0..len];
    }

    /// The set as two tables of 16: a byte is in it if what its low half and its high half give have a bit in common.
    /// Each kind of row, the 16 bytes with one high half, is a bit. The eighth would be a sign. Null if there are more.
    fn tables(s: *const Stops) ?[2][16]u8 {
        var kinds: [7]u16 = undefined;
        var len: usize = 0;
        var both: [2][16]u8 = @splat(@splat(0));
        for (&both[1], 0..) |*high, h| {
            var row: u16 = 0;
            for (0..16) |low| row |= @as(u16, @intFromBool(s.set.isSet(16 * h + low))) << @intCast(low);
            if (row == 0) continue;
            const kind = std.mem.findScalar(u16, kinds[0..len], row) orelse blk: {
                if (len == kinds.len) return null;
                kinds[len] = row;
                len += 1;
                break :blk len - 1;
            };
            high.* = @as(u8, 1) << @intCast(kind);
        }
        for (&both[0], 0..) |*low, k| for (kinds[0..len], 0..) |row, kind| {
            low.* |= @as(u8, @intFromBool(row >> @intCast(k) & 1 != 0)) << @intCast(kind);
        };
        return both;
    }
};

const Span = struct { first: u8, more: u8 };

const Loop = struct {
    entry: Block,
    header: Block,
    latch: Block,
    /// Where it goes when the counter meets the bound.
    exit: Block,
    /// The blocks of a turn from the header to the latch, each behind those that lead to it.
    chain: [most_blocks]Block = undefined,
    len: usize = 0,
    /// What the latch asks, which only it reads.
    question: Id,
    /// The counter, and what it is in the next turn.
    counter: Id,
    next: Id,
    bound: Id,
    /// The loop goes on while the counter is below the bound, and not only while it differs.
    below: bool,
    load: Id = NONE,
    stops: Stops = .{},

    fn place(l: *const Loop, b: Block) ?usize {
        return std.mem.findScalar(Block, l.chain[0..l.len], b);
    }

    fn holdsBlock(l: *const Loop, b: Block) bool {
        return l.place(b) != null;
    }

    fn holds(l: *const Loop, f: *const F, v: Id) bool {
        for (l.chain[0..l.len]) |b| {
            const info = f.blocks.items[b];
            if (v > info.inst_start and v < info.inst_end) return true;
        }
        return false;
    }
};

fn match(f: *const F, latch: Block) ?Loop {
    const ops = f.insts.items(.op);
    const end = f.terminator(latch);
    if (end.op != .branch or end.rhs == end.aux or end.lhs >= ops.len) return null;
    // The way back is to a block with one other way in.
    const back = for ([_]Block{ end.rhs, end.aux }) |to| {
        if (ops[f.blocks.items[to].inst_start + 1] == .phi and closes(f, to, latch) != null) break to;
    } else return null;
    var l = closes(f, back, latch).?;
    l.exit = if (end.rhs == back) end.aux else end.rhs;
    if (l.holdsBlock(l.exit)) return null;
    l.question = end.lhs;
    var insts: usize = 0;
    for (l.chain[0..l.len]) |b| insts += f.blocks.items[b].inst_end - f.blocks.items[b].inst_start;
    if (insts > most_insts or !l.holds(f, l.question)) return null;
    for (l.chain[0..l.len]) |b| {
        const info = f.blocks.items[b];
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const x = f.insts.get(i);
            if (x.op == .phi) {
                if (b != l.header or (step(f, &l, @intCast(i)) == null and !settled(f, &l, @intCast(i), end.rhs == back))) return null;
            } else if (x.op == .load8) {
                if (l.load == NONE) {
                    l.load = @intCast(i);
                } else {
                    const first = f.insts.get(l.load);
                    if (x.lhs != first.lhs or x.rhs != first.rhs) return null;
                }
            } else if (!harmless(x.op)) return null;
        }
    }
    if (l.load == NONE or slope(f, &l, f.insts.items(.lhs)[l.load], 8) != 1) return null;
    if (!asks(f, &l, end.rhs == back)) return null;
    if (!leaves(f, &l)) return null;
    // A loop with few turns has nothing to win.
    const start = incoming(f, l.counter, l.entry);
    if (ops[start] == .const_u64 and ops[l.bound] == .const_u64) {
        const turns = f.constValueAt(l.bound) -% f.constValueAt(start);
        if (turns < narrow or (l.below and f.constValueAt(start) >= f.constValueAt(l.bound))) return null;
    }
    return l;
}

/// The loop from `header` to `latch`, if a turn runs each of its blocks at most once and nothing else enters them.
fn closes(f: *const F, header: Block, latch: Block) ?Loop {
    const ways = f.predsOf(header);
    if (ways.len != 2 or header == latch or header == 0) return null;
    if ((ways[0] == latch) == (ways[1] == latch)) return null;
    var l: Loop = .{ .entry = if (ways[0] == latch) ways[1] else ways[0], .header = header, .latch = latch, .exit = NONE, .question = NONE, .counter = NONE, .next = NONE, .bound = NONE, .below = false };
    // All that the latch is reached from.
    var found: [most_blocks]Block = undefined;
    found[0] = latch;
    found[1] = header;
    var len: usize = 2;
    var seen: usize = 0;
    while (seen < len) : (seen += 1) {
        if (found[seen] == header) continue;
        const preds = f.predsOf(found[seen]);
        if (preds.len == 0) return null;
        for (preds) |p| {
            if (std.mem.findScalar(Block, found[0..len], p) != null) continue;
            if (len == found.len or p == l.entry) return null;
            found[len] = p;
            len += 1;
        }
    }
    // Each block behind all that lead to it. None is left over, unless they are a loop of their own.
    l.chain[0] = header;
    l.len = 1;
    while (l.len < len) {
        l.chain[l.len] = for (found[0..len]) |b| {
            if (l.holdsBlock(b)) continue;
            for (f.predsOf(b)) |p| {
                if (!l.holdsBlock(p)) break;
            } else break b;
        } else return null;
        l.len += 1;
    }
    return l;
}

/// Operations that depend on their operands alone and never trap.
fn harmless(op: ssa.Op) bool {
    return switch (op) {
        .const_u64, .nop, .copy, .reinterpret, .select, .gep => true,
        .add, .sub, .mul, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr => true,
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => true,
        else => false,
    };
}

fn incoming(f: *const F, phi: Id, from: Block) Id {
    for (f.phiArgsOf(phi)) |inc| if (inc.block == from) return inc.value;
    unreachable;
}

/// What the phi of the header grows by in each turn.
fn step(f: *const F, l: *const Loop, phi: Id) ?u64 {
    const x = f.insts.get(phi);
    if (x.ty != .u64 and x.ty != .ptr) return null;
    var v = incoming(f, phi, l.latch);
    var by: u64 = 0;
    for (0..4) |_| {
        if (v == phi) return by;
        const y = f.insts.get(v);
        switch (y.op) {
            .copy, .reinterpret => v = y.lhs,
            .add => {
                const left = f.insts.items(.op)[y.lhs] == .const_u64;
                if (!left and f.insts.items(.op)[y.rhs] != .const_u64) return null;
                by +%= f.constValueAt(if (left) y.lhs else y.rhs);
                v = if (left) y.rhs else y.lhs;
            },
            .sub, .gep => {
                if (f.insts.items(.op)[y.rhs] != .const_u64) return null;
                const c = f.constValueAt(y.rhs);
                by = if (y.op == .sub) by -% c else by +% c *% y.aux;
                v = y.lhs;
            },
            else => return null,
        }
    }
    return null;
}

/// What `v` grows by in each turn, if that is a constant.
fn slope(f: *const F, l: *const Loop, v: Id, depth: u8) ?u64 {
    const x = f.insts.get(v);
    if (x.op == .const_u64 or !l.holds(f, v)) return 0;
    if (depth == 0) return null;
    return switch (x.op) {
        .phi => step(f, l, v),
        .copy, .reinterpret => slope(f, l, x.lhs, depth - 1),
        .add => (slope(f, l, x.lhs, depth - 1) orelse return null) +% (slope(f, l, x.rhs, depth - 1) orelse return null),
        .sub => (slope(f, l, x.lhs, depth - 1) orelse return null) -% (slope(f, l, x.rhs, depth - 1) orelse return null),
        .gep => (slope(f, l, x.lhs, depth - 1) orelse return null) +% (slope(f, l, x.rhs, depth - 1) orelse return null) *% x.aux,
        else => null,
    };
}

/// Whether the latch asks if the next counter is below its bound, or differs from it. Fills in which that is.
fn asks(f: *const F, l: *Loop, goes_on: bool) bool {
    const q = f.insts.get(l.question);
    const next, const bound, l.below = switch (q.op) {
        .cmp_ult => if (goes_on) .{ q.lhs, q.rhs, true } else return false,
        .cmp_ule => if (!goes_on) .{ q.rhs, q.lhs, true } else return false,
        .cmp_eq, .cmp_ne => blk: {
            if ((q.op == .cmp_ne) != goes_on) return false;
            const left = l.holds(f, q.lhs);
            break :blk .{ if (left) q.lhs else q.rhs, if (left) q.rhs else q.lhs, false };
        },
        else => return false,
    };
    const tys = f.insts.items(.ty);
    if (l.holds(f, bound) or !l.holds(f, next) or !tys[bound].isIntOrPtr()) return false;
    l.next = next;
    l.bound = bound;
    var phi = f.blocks.items[l.header].inst_start + 1;
    while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
        if (incoming(f, phi, l.latch) == next and step(f, l, phi) == 1) {
            l.counter = phi;
            return true;
        }
    }
    return false;
}

/// Whether the phi says in every turn that there is one: the loop's own question on the way back, and the same answer
/// before the first turn.
fn settled(f: *const F, l: *const Loop, phi: Id, yes: bool) bool {
    if (incoming(f, phi, l.latch) != l.question or !yes) return false;
    const first = incoming(f, phi, l.entry);
    if (f.insts.items(.op)[first] == .const_u64) return f.constValueAt(first) == 1;
    const end = f.terminator(l.entry);
    return end.op == .branch and end.lhs == first and end.rhs == l.header and end.aux != l.header and f.insts.items(.op)[first].isCompare();
}

/// Fills in the bytes on which a turn leaves. False if something else can decide it, or if the bytes are too many
/// or too scattered.
fn leaves(f: *const F, l: *Loop) bool {
    var known: Known = .{ .f = f, .l = l };
    known.fill();
    // The bytes that may bring a turn to each block. The latch comes last, as all lead to it.
    var here: [most_blocks]std.StaticBitSet(256) = @splat(.empty);
    here[0] = .full;
    var read = false;
    for (l.chain[0 .. l.len - 1], 0..) |b, i| {
        const info = f.blocks.items[b];
        read = read or l.load > info.inst_start and l.load < info.inst_end;
        const end = f.terminator(b);
        if (end.op == .jump) {
            here[l.place(end.aux).?].setUnion(here[i]);
            continue;
        }
        // Every turn has to read its byte.
        if (!read or end.op != .branch or end.rhs == end.aux) return false;
        for ([_]Block{ end.rhs, end.aux }, [_]bool{ true, false }) |to, yes| {
            var some = here[i];
            if (l.place(to)) |k| {
                if (known.at(end.lhs)) |v| some.setIntersection(if (yes) known.truth[v] else known.truth[v].complement());
                here[k].setUnion(some);
                continue;
            }
            var out: Stops = .{ .needles = l.stops.needles, .len = l.stops.len };
            if (!known.stops(end.lhs, yes, 6, &out)) return false;
            some.setIntersection(out.set);
            out.set = l.stops.set;
            out.set.setUnion(some);
            l.stops = out;
        }
    }
    const count = l.stops.set.count();
    var room: [cost.searched_tests]Span = undefined;
    if (count + l.stops.len == 0) return false;
    const spans = l.stops.spans(&room);
    if (spans == null or spans.?.len + l.stops.len > cost.searched_tests) _ = l.stops.tables() orelse return false;
    var seen: usize = 0;
    for (' '..'~' + 1) |byte| seen += @intFromBool(l.stops.set.isSet(byte));
    return seen <= choices.limits.searched;
}

/// The values of a turn that follow from its byte alone, for each byte.
const Known = struct {
    f: *const F,
    l: *const Loop,
    ids: [most_insts]Id = undefined,
    len: usize = 0,
    /// The bytes for which the value is not zero.
    truth: [most_insts]std.StaticBitSet(256) = undefined,

    fn at(k: *const Known, v: Id) ?usize {
        return std.mem.findScalar(Id, k.ids[0..k.len], v);
    }

    fn fill(k: *Known) void {
        const f = k.f;
        // Operands come before their users, as the header's phis are none of these.
        for (k.l.chain[0..k.l.len]) |b| {
            const info = f.blocks.items[b];
            for (info.inst_start + 1..info.inst_end - 1) |i| {
                const x = f.insts.get(i);
                const own = switch (x.op) {
                    .load8 => true,
                    .phi, .nop, .const_u64, .gep => false,
                    .reinterpret => x.ty.isIntOrPtr() and f.insts.items(.ty)[x.lhs].isIntOrPtr() and k.at(x.lhs) != null,
                    else => blk: {
                        var some = false;
                        var inputs = x.directOperands();
                        while (inputs.next()) |input| {
                            if (k.at(input.value) != null) some = true else if (f.insts.items(.op)[input.value] != .const_u64) break :blk false;
                        }
                        break :blk some;
                    },
                };
                if (!own) continue;
                k.ids[k.len] = @intCast(i);
                k.truth[k.len] = .empty;
                k.len += 1;
            }
        }
        for (0..256) |byte| {
            var words: [most_insts]u64 = undefined;
            for (k.ids[0..k.len], 0..) |id, i| {
                const x = f.insts.get(id);
                words[i] = switch (x.op) {
                    .load8 => byte,
                    .copy, .reinterpret => k.word(&words, x.lhs),
                    .select => k.word(&words, if (k.word(&words, x.lhs) != 0) x.rhs else x.aux),
                    else => meaning.binary(x.op, k.word(&words, x.lhs), k.word(&words, x.rhs)).?,
                };
                if (words[i] != 0) k.truth[i].set(byte);
            }
        }
    }

    /// Whether `v` is the byte of the turn.
    fn turn(k: *const Known, v: Id) bool {
        return k.f.insts.items(.op)[v] == .load8 and k.l.holds(k.f, v);
    }

    fn word(k: *const Known, words: *const [most_insts]u64, v: Id) u64 {
        return if (k.at(v)) |i| words[i] else k.f.constValueAt(v);
    }

    /// Adds the bytes for which `v` is not zero, or is zero without `yes`. False if that is not a matter of the byte.
    fn stops(k: *const Known, v: Id, yes: bool, depth: u8, out: *Stops) bool {
        if (k.at(v)) |i| {
            out.set.setUnion(if (yes) k.truth[i] else k.truth[i].complement());
            return true;
        }
        if (depth == 0 or !k.l.holds(k.f, v)) return false;
        const x = k.f.insts.get(v);
        switch (x.op) {
            .copy => return k.stops(x.lhs, yes, depth - 1, out),
            .bit_or, .bit_and => {
                // One of two is enough. Both together would be fewer bytes, and those a needle cannot say.
                if ((x.op == .bit_or) != yes) return false;
                if (k.f.insts.items(.ty)[x.lhs] != .i1 or k.f.insts.items(.ty)[x.rhs] != .i1) return false;
                return k.stops(x.lhs, yes, depth - 1, out) and k.stops(x.rhs, yes, depth - 1, out);
            },
            .cmp_eq, .cmp_ne => {
                const same = (x.op == .cmp_eq) == yes;
                if (k.f.insts.items(.op)[x.rhs] == .const_u64) {
                    return k.f.constValueAt(x.rhs) == 0 and k.stops(x.lhs, !same, depth - 1, out);
                }
                // The needle may be a byte from memory too, read before the loop.
                const left = k.turn(x.lhs);
                const needle = if (left) x.rhs else x.lhs;
                if (!same or !k.turn(if (left) x.lhs else x.rhs) or k.l.holds(k.f, needle)) return false;
                if (out.len == out.needles.len or !k.f.insts.items(.ty)[needle].isIntOrPtr()) return false;
                out.needles[out.len] = needle;
                out.len += 1;
                return true;
            },
            else => return false,
        }
    }
};

/// The blocks that one loop gets, in the order in which they stand at the end of the function.
const New = enum {
    /// Before the first turn.
    start,
    /// 16 bytes from the first one on would reach into the next page: the aligned ones that hold it.
    edge,
    first,
    /// One of the first bytes may stop the loop.
    short,
    on,
    /// The same question for 64 bytes.
    edge64,
    first64,
    seen64,
    /// The next bytes are at an aligned address.
    choose,
    turn64,
    hit,
    /// Back to the loop, for the turn that reads a given address.
    back,
};

const Emit = struct {
    a: A,
    f: *F,
    base: Block,
    /// The low bytes, or the bias and the limit, of each test.
    tests: [cost.searched_tests]Test = undefined,
    len: usize = 0,
    /// The tables for the halves of a byte, 15 and 0 in every byte, if the set has too many spans.
    tables: ?struct { low: Id, high: Id, half: Id, zero: Id } = null,

    const Test = struct { value: Id, limit: Id = NONE };

    fn block(e: *const Emit, b: New) Block {
        return e.base + @backingInt(b);
    }

    fn open(e: *Emit, b: New, from: []const New) !void {
        std.debug.assert(e.f.blocks.items.len == e.block(b));
        const start: u32 = @intCast(e.f.block_preds.items.len);
        for (from) |x| try e.f.block_preds.append(e.a, e.block(x));
        try e.f.blocks.append(e.a, .{ .inst_start = @intCast(e.f.insts.len), .preds_start = start, .preds_len = @intCast(from.len) });
        _ = try e.put(.{ .op = .block, .ty = .void, .aux = e.block(b) });
    }

    fn put(e: *Emit, x: ssa.Inst) !Id {
        try e.f.insts.append(e.a, x);
        return @intCast(e.f.insts.len - 1);
    }

    fn close(e: *Emit, x: ssa.Inst) !void {
        _ = try e.put(x);
        e.f.blocks.items[e.f.blocks.items.len - 1].inst_end = @intCast(e.f.insts.len);
    }

    fn jump(e: *Emit, to: Block) !void {
        try e.close(.{ .op = .jump, .ty = .void, .aux = to });
    }

    fn branch(e: *Emit, on: Id, yes: Block, no: Block) !void {
        try e.close(.{ .op = .branch, .ty = .void, .lhs = on, .rhs = yes, .aux = no });
    }

    /// The inputs stand in the order of `from`, and `give` says those that come later.
    fn phi(e: *Emit, ty: ssa.IrType, at: New, from: []const New, values: []const Id) !Id {
        const start: u32 = @intCast(e.f.phi_incomings.items.len);
        for (from, values) |b, v| try e.f.phi_incomings.append(e.a, .{ .block = e.block(b), .value = v });
        return e.put(.{ .op = .phi, .ty = ty, .lhs = start, .rhs = @intCast(from.len), .aux = e.block(at) });
    }

    fn give(e: *Emit, to: Id, i: usize, v: Id) void {
        e.f.phi_incomings.items[e.f.insts.items(.lhs)[to] + i].value = v;
    }

    fn word(e: *Emit, c: u64) !Id {
        return e.put(ssa.Inst.makeConst(.u64, c));
    }

    pub fn binary(e: *Emit, op: ssa.Op, x: Id, y: Id) !Id {
        return e.short(.{ .op = op, .ty = if (op.isCompare()) .i1 else .u64, .lhs = x, .rhs = y });
    }

    /// `x`, or what it is if one side of it is 0: many loops start there, and nothing cleans up after this pass.
    fn short(e: *Emit, x: ssa.Inst) !Id {
        const tys = e.f.insts.items(.ty);
        switch (x.op) {
            .add, .sub, .gep => {
                if (e.zero(x.rhs) and tys[x.lhs] == x.ty) return x.lhs;
                if (x.op == .add and e.zero(x.lhs) and tys[x.rhs] == x.ty) return x.rhs;
            },
            else => {},
        }
        return e.put(x);
    }

    fn zero(e: *const Emit, x: Id) bool {
        const v = e.f.insts.get(x);
        return v.op == .const_u64 and v.constVal() == 0;
    }

    pub fn immediate(e: *Emit, op: ssa.Op, x: Id, c: u64) !Id {
        return e.binary(op, x, try e.word(c));
    }

    fn v128(e: *Emit, op: ssa.VectorOp, x: Id, y: Id) !Id {
        return e.put(.{ .op = .v128, .ty = op.valueType(), .lhs = x, .rhs = y, .aux = op.encode() });
    }

    /// The low byte of a word, 16 times.
    fn splat(e: *Emit, x: Id) !Id {
        return e.v128(.splat, x, x);
    }

    fn packet(e: *Emit, bytes: [16]u8) !Id {
        return e.v128(.vwords, try e.word(std.mem.readInt(u64, bytes[0..8], .little)), try e.word(std.mem.readInt(u64, bytes[8..], .little)));
    }

    fn prepare(e: *Emit, stops: *const Stops) !void {
        var room: [cost.searched_tests]Span = undefined;
        const spans = stops.spans(&room);
        const few = spans != null and spans.?.len + stops.len <= cost.searched_tests;
        if (!few) {
            const both = stops.tables().?;
            e.tables = .{ .low = try e.packet(both[0]), .high = try e.packet(both[1]), .half = try e.splat(try e.word(15)), .zero = try e.splat(try e.word(0)) };
        }
        for (if (few) spans.? else &.{}) |s| {
            // `x - first <= more` over words without a sign is `x - (first + 128) < more - 127` over words with one.
            const single = s.more == 0;
            // From 128 on there is nothing to take away.
            e.tests[e.len] = .{ .value = if (single) try e.splat(try e.word(s.first)) else if (s.first == 128) NONE else try e.splat(try e.word(s.first +% 128)) };
            if (!single) e.tests[e.len].limit = try e.splat(try e.word(s.more +% 129));
            e.len += 1;
        }
        for (stops.needles[0..stops.len]) |n| {
            e.tests[e.len] = .{ .value = try e.splat(n) };
            e.len += 1;
        }
    }

    /// Ones in the bytes that may stop the loop, of the 16 at `address + offset`.
    fn stopping(e: *Emit, address: Id, offset: u32) !Id {
        const x = try e.put(.{ .op = .peek128, .ty = .u8x16, .lhs = address, .rhs = offset });
        var all: Id = NONE;
        if (e.tables) |t| {
            const half: ssa.VectorOp.Turn = .{ .width = 8, .by = 4 };
            const high = try e.put(.{ .op = .v128, .ty = .u8x16, .lhs = x, .rhs = x, .aux = half.encode(.vshri) });
            const common = try e.v128(.vand128, try e.v128(.tbl, t.low, try e.v128(.vand128, x, t.half)), try e.v128(.tbl, t.high, high));
            all = try e.v128(.vgt_i8x16, common, t.zero);
        }
        for (e.tests[0..e.len]) |t| {
            const found = if (t.limit == NONE) try e.v128(.veq_u8x16, x, t.value) else try e.v128(.vgt_i8x16, t.limit, if (t.value == NONE) x else try e.v128(.vsub_u8x16, x, t.value));
            all = if (all == NONE) found else try e.v128(.vor128, all, found);
        }
        return all;
    }

    /// Four bits for each byte, the first byte lowest.
    fn mask(e: *Emit, found: Id) !Id {
        return e.v128(.shrn, found, try e.word(4));
    }

    /// Ones in the bytes that may stop the loop, of the 64 at `address`.
    fn stopping64(e: *Emit, address: Id) ![wide / narrow]Id {
        var parts: [wide / narrow]Id = undefined;
        for (&parts, 0..) |*part, i| part.* = try e.stopping(address, @intCast(narrow * i));
        return parts;
    }

    /// A bit for each of the 64 bytes, the first byte lowest. Bit `i % 8` of each byte stays, and three times the sum of
    /// neighbours brings the eight of a byte together.
    fn mask64(e: *Emit, weights: Id, found: [wide / narrow]Id) !Id {
        var parts: [wide / narrow]Id = undefined;
        for (&parts, found) |*part, x| part.* = try e.v128(.vand128, x, weights);
        const low = try e.v128(.vpairs_u8x16, parts[0], parts[1]);
        const high = try e.v128(.vpairs_u8x16, parts[2], parts[3]);
        const all = try e.v128(.vpairs_u8x16, low, high);
        const word_ = try e.v128(.vpairs_u8x16, all, all);
        return e.v128(.vword0, word_, word_);
    }

    /// Ends a block that goes back to the loop, for the turn that comes `passed` turns after the one with `now`.
    fn turn(e: *Emit, l: *const Loop, phis: []const Id, now: []const Id, passed: Id, from: New) !void {
        for (phis, now) |x, v| {
            const by = step(e.f, l, x) orelse {
                // `settled`.
                try grow(e.a, e.f, x, e.block(from), v);
                continue;
            };
            const far = if (by == 1) passed else try e.immediate(.mul, passed, by);
            try grow(e.a, e.f, x, e.block(from), try e.short(.{ .op = .add, .ty = e.f.insts.items(.ty)[x], .lhs = v, .rhs = far }));
        }
        try e.jump(l.header);
    }

    /// What `v` is in the turn that has `now` in the phis of the header.
    fn ahead(e: *Emit, l: *const Loop, v: Id, phis: []const Id, now: []const Id) !Id {
        var x = e.f.insts.get(v);
        if (x.op == .const_u64 or !l.holds(e.f, v)) return v;
        if (x.op == .phi) return now[std.mem.findScalar(Id, phis, v).?];
        // `slope` went the same way, so it ends.
        x.lhs = try e.ahead(l, x.lhs, phis, now);
        if (x.op == .add or x.op == .sub or x.op == .gep) x.rhs = try e.ahead(l, x.rhs, phis, now);
        return e.short(x);
    }
};

fn rewrite(a: A, f: *F, l: *const Loop, s: A) !void {
    const ops = f.insts.items(.op);
    const n = l.bound;
    const load = f.insts.get(l.load);
    var phis: std.ArrayList(Id) = .empty;
    var top = f.blocks.items[l.header].inst_start + 1;
    while (ops[top] == .phi) : (top += 1) try phis.append(s, top);
    var e: Emit = .{ .a = a, .f = f, .base = @intCast(f.blocks.items.len) };

    const start = incoming(f, l.counter, l.entry);
    const now = try s.alloc(Id, phis.items.len);
    for (phis.items, now) |x, *v| v.* = incoming(f, x, l.entry);

    try e.open(.start, &.{});
    try f.block_preds.append(a, l.entry);
    f.blocks.items[e.block(.start)].preds_len = 1;
    const at = try e.ahead(l, load.lhs, phis.items, now);
    const address = if (load.rhs == 0) at else try e.immediate(.add, at, load.rhs);
    // How many turns the last one comes after the first.
    var most = try e.immediate(.sub, try e.binary(.sub, n, start), 1);
    if (l.below and !guarded(f, l, start)) {
        // The first turn does not ask, and there may be only that one.
        most = try e.put(.{ .op = .select, .ty = .u64, .lhs = try e.binary(.cmp_ult, start, n), .rhs = most, .aux = try e.word(0) });
    }
    try e.prepare(&l.stops);
    const crosses = try e.binary(.cmp_ult, try e.word(ssa.smallest_page - narrow), try e.immediate(.bit_and, address, ssa.smallest_page - 1));
    try e.branch(if (plant(.page)) try e.word(0) else crosses, e.block(.edge), e.block(.first));

    try e.open(.edge, &.{.start});
    const whole = try e.mask(try e.stopping(try e.immediate(.bit_and, address, ~@as(u64, narrow - 1)), 0));
    const mask_edge = if (plant(.before)) whole else try e.binary(.lsr, whole, try e.immediate(.shl, try e.immediate(.bit_and, address, narrow - 1), 2));
    try e.branch(mask_edge, e.block(.short), e.block(.on));

    try e.open(.first, &.{.start});
    const mask_first = try e.mask(try e.stopping(address, 0));
    try e.branch(mask_first, e.block(.short), e.block(.on));

    try e.open(.short, &.{ .edge, .first });
    const seen = try e.phi(.u64, .short, &.{ .edge, .first }, &.{ mask_edge, mask_first });
    const turns = try e.immediate(.lsr, try bit_count.trailing(&e, seen), 2);
    const least = try e.put(.{ .op = .select, .ty = .u64, .lhs = try e.binary(.cmp_ult, turns, most), .rhs = turns, .aux = if (plant(.behind)) turns else most });
    try e.turn(l, phis.items, now, least, .short);

    try e.open(.on, &.{ .edge, .first });
    // A bound such as the largest number of all lies behind the last address. The blocks end before it then, and the
    // loop, which keeps its bound, goes on from there.
    const sum = try e.binary(.add, address, most);
    const wraps = try e.binary(.cmp_ult, sum, address);
    const final = try e.put(.{ .op = .select, .ty = .u64, .lhs = wraps, .rhs = try e.word(0 -% @as(u64, wide + 1)), .aux = sum });
    const weights = try e.packet(@bitCast(@as(u128, 0x80402010_08040201_80402010_08040201)));
    const crosses64 = try e.binary(.cmp_ult, try e.word(ssa.smallest_page - wide), try e.immediate(.bit_and, address, ssa.smallest_page - 1));
    try e.branch(if (plant(.page64)) try e.word(0) else crosses64, e.block(.edge64), e.block(.first64));

    try e.open(.edge64, &.{.on});
    const whole64 = try e.mask64(weights, try e.stopping64(try e.immediate(.bit_and, address, ~@as(u64, wide - 1))));
    const mask_edge64 = if (plant(.before64)) whole64 else try e.binary(.lsr, whole64, try e.immediate(.bit_and, address, wide - 1));
    try e.jump(e.block(.seen64));

    try e.open(.first64, &.{.on});
    const mask_first64 = try e.mask64(weights, try e.stopping64(address));
    try e.jump(e.block(.seen64));

    try e.open(.seen64, &.{ .edge64, .first64 });
    const seen64 = try e.phi(.u64, .seen64, &.{ .edge64, .first64 }, &.{ mask_edge64, mask_first64 });
    const up = try e.immediate(.add, try e.immediate(.bit_and, address, ~@as(u64, wide - 1)), wide);
    try e.branch(seen64, e.block(.hit), e.block(.choose));

    try e.open(.choose, &.{ .seen64, .turn64 });
    const next = try e.phi(.u64, .choose, &.{ .seen64, .turn64 }, &.{ up, up });
    try e.branch(try e.binary(.cmp_ule, next, final), e.block(.turn64), e.block(.back));

    try e.open(.turn64, &.{.choose});
    const mask_next = try e.mask64(weights, try e.stopping64(next));
    e.give(next, 1, try e.immediate(.add, next, wide));
    try e.branch(mask_next, e.block(.hit), e.block(.choose));

    try e.open(.hit, &.{ .seen64, .turn64 });
    const block64 = try e.phi(.u64, .hit, &.{ .seen64, .turn64 }, &.{ address, next });
    const mask_hit = try e.phi(.u64, .hit, &.{ .seen64, .turn64 }, &.{ seen64, mask_next });
    const found = try e.binary(.add, block64, try bit_count.trailing(&e, mask_hit));
    const before = try e.put(.{ .op = .select, .ty = .u64, .lhs = try e.binary(.cmp_ult, found, final), .rhs = found, .aux = if (plant(.behind64)) found else final });
    try e.jump(e.block(.back));

    // The loop takes the turn that may stop, or the last one of all.
    try e.open(.back, &.{ .choose, .hit });
    const to = try e.phi(.u64, .back, &.{ .choose, .hit }, &.{ final, before });
    try e.turn(l, phis.items, now, try e.binary(.sub, to, address), .back);
    std.debug.assert(f.blocks.items.len == e.base + std.enums.values(New).len);

    // The loop is entered from here only.
    for (phis.items) |x| {
        const inc = f.phi_incomings.items[f.insts.items(.lhs)[x]..][0..f.insts.items(.rhs)[x]];
        const own = for (inc, 0..) |i, k| {
            if (i.block == l.entry) break k;
        } else unreachable;
        inc[own] = inc[inc.len - 1];
        f.insts.items(.rhs)[x] -= 1;
    }
    const preds: u32 = @intCast(f.block_preds.items.len);
    try f.block_preds.appendSlice(a, &.{ l.latch, e.block(.short), e.block(.back) });
    const header = &f.blocks.items[l.header];
    header.preds_start = preds;
    header.preds_len = 3;
    const id = f.blocks.items[l.entry].inst_end - 1;
    var enters = f.insts.get(id);
    if (enters.op == .jump) enters.aux = e.block(.start) else if (enters.rhs == l.header) enters.rhs = e.block(.start) else enters.aux = e.block(.start);
    f.insts.set(id, enters);
}

/// Whether the loop is entered only if its counter starts below the bound, by the branch before it.
fn guarded(f: *const F, l: *const Loop, start: Id) bool {
    const end = f.terminator(l.entry);
    if (end.op != .branch or end.rhs == end.aux or end.lhs >= f.insts.len) return false;
    const x = f.insts.get(end.lhs);
    const enters = end.rhs == l.header;
    return (x.op == .cmp_ult and enters and x.lhs == start and x.rhs == l.bound) or
        (x.op == .cmp_ule and !enters and x.lhs == l.bound and x.rhs == start);
}

fn grow(a: A, f: *F, phi: Id, from: Block, value: Id) !void {
    const x = f.insts.get(phi);
    const start: u32 = @intCast(f.phi_incomings.items.len);
    try f.phi_incomings.ensureUnusedCapacity(a, x.rhs + 1);
    f.phi_incomings.appendSliceAssumeCapacity(f.phi_incomings.items[x.lhs..][0..x.rhs]);
    f.phi_incomings.appendAssumeCapacity(.{ .block = from, .value = value });
    f.insts.items(.lhs)[phi] = start;
    f.insts.items(.rhs)[phi] = x.rhs + 1;
}
