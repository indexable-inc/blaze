//! Loops that look for a byte, 64 bytes a turn, wherever they stand in a function.
//!
//! The loop takes one byte at address `a + i` each turn, goes on or leaves by what that byte is, and ends when the
//! counter meets a bound. It stays as it was, but for the bound: after `cost.searched_first` turns it leaves to vector
//! code, which passes over bytes that would not have stopped it and gives it back the turn to go on with. So the loop
//! still decides every way out and every value behind it, and a short run costs what it did.
//!
//! Passing over a turn changes nothing that the program can see:
//! - Nothing in the loop writes, calls or traps. Each operation is one of `harmless`, so an ordered or volatile load,
//!   or a test whose way out is a trap that the byte does not decide, is refused.
//! - What a turn leaves for the next one is its phis, and each grows by a constant. So the state after any number of
//!   turns is known without them.
//! - Whether a turn leaves the loop is a function of its byte alone, or of its byte and values that the loop does not
//!   change. `Stops` holds at least all bytes that stop it. A byte that only looks as if it did costs time: the loop
//!   takes over there and goes on.
//!
//! Reading ahead cannot fault, and the bound alone does not prove it: `while i < most && p[i] != 0` may end long before
//! `most`, in front of a page that is not there. So every vector read holds two things:
//! - All its bytes lie below the bound that the loop itself tests, and not before the first byte of the search.
//! - One of its bytes is the one that the loop would read next, and all of them lie in the page of that byte. No byte
//!   before it stopped the loop, so the loop reads it, and memory is there by whole pages.
//! An aligned block lies in one page. Only the first and the last block are not aligned, and they ask.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const meaning = @import("../ssa/meaning.zig");
const Plan = @import("rewrite.zig");
const cost = @import("cost.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;

/// The smallest page of any target. Memory is mapped by pages of at least this size, and a larger page consists of
/// whole ones of this size, so what lies in one of these lies in one page everywhere.
const smallest_page = 4096;
const eight_ones = 0x0101_0101_0101_0101;
const narrow = 16;
const wide = 64;

const most_blocks = 6;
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
};

const Span = struct { first: u8, more: u8 };

const Loop = struct {
    entry: Block,
    header: Block,
    latch: Block,
    /// Where it goes when the counter meets the bound.
    exit: Block,
    /// The blocks of a turn, in order, from the header to the latch.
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

    fn holdsBlock(l: *const Loop, b: Block) bool {
        return std.mem.findScalar(Block, l.chain[0..l.len], b) != null;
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
                if (b != l.header or step(f, &l, @intCast(i)) == null) return null;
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
    if (!asks(f, &l, end.rhs == back) or !once(f, l.question)) return null;
    if (!leaves(f, &l)) return null;
    // A loop with few turns has nothing to win.
    const start = incoming(f, l.counter, l.entry);
    if (ops[start] == .const_u64 and ops[l.bound] == .const_u64) {
        const turns = f.constValueAt(l.bound) -% f.constValueAt(start);
        if (turns < cost.searched_first + narrow or (l.below and f.constValueAt(start) >= f.constValueAt(l.bound))) return null;
    }
    return l;
}

/// The loop from `header` to `latch`, if a turn is one chain of blocks that nothing else enters.
fn closes(f: *const F, header: Block, latch: Block) ?Loop {
    const ways = f.predsOf(header);
    if (ways.len != 2 or header == latch or header == 0) return null;
    if ((ways[0] == latch) == (ways[1] == latch)) return null;
    var l: Loop = .{ .entry = if (ways[0] == latch) ways[1] else ways[0], .header = header, .latch = latch, .exit = NONE, .question = NONE, .counter = NONE, .next = NONE, .bound = NONE, .below = false };
    // Upwards each block has one way in, so the chain is found without a choice.
    var b = latch;
    var up: [most_blocks]Block = undefined;
    while (true) {
        if (l.len == up.len) return null;
        up[l.len] = b;
        l.len += 1;
        if (b == header) break;
        const preds = f.predsOf(b);
        if (preds.len != 1 or preds[0] == b) return null;
        b = preds[0];
    }
    for (0..l.len) |i| l.chain[i] = up[l.len - 1 - i];
    return if (l.holdsBlock(l.entry)) null else l;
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

fn once(f: *const F, v: Id) bool {
    var uses: usize = 0;
    for (0..f.insts.len) |user| {
        var inputs = f.operands(user);
        while (inputs.next()) |input| uses += @intFromBool(input.value == v);
    }
    return uses == 1;
}

/// Fills in the bytes on which a turn leaves. False if something else can decide it, or if the bytes are too many
/// or too scattered.
fn leaves(f: *const F, l: *Loop) bool {
    var known: Known = .{ .f = f, .l = l };
    known.fill();
    for (l.chain[0 .. l.len - 1], l.chain[1..l.len]) |b, on| {
        const end = f.terminator(b);
        if (end.op == .jump) continue;
        if (end.op != .branch or end.rhs == end.aux) return false;
        if (l.holdsBlock(if (end.rhs == on) end.aux else end.rhs)) return false;
        if (!known.stops(end.lhs, end.rhs != on, 6, &l.stops)) return false;
    }
    const count = l.stops.set.count();
    var room: [cost.searched_tests]Span = undefined;
    const spans = l.stops.spans(&room) orelse return false;
    if (count + l.stops.len == 0 or spans.len + l.stops.len > cost.searched_tests) return false;
    return count <= cost.searched_stops;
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
                const left = k.f.insts.items(.op)[x.lhs] == .load8;
                const needle = if (left) x.rhs else x.lhs;
                if (!same or k.f.insts.items(.op)[if (left) x.lhs else x.rhs] != .load8 or k.l.holds(k.f, needle)) return false;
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
    /// The scalar turns are over, or the bound is reached.
    met,
    /// Where the next byte is, and how many are left.
    start,
    near,
    first,
    /// The next bytes are at an aligned address.
    choose,
    aligned,
    enough,
    turn64,
    passed64,
    turn16,
    passed16,
    /// Less than 16 bytes are left: the last 16 below the bound, of which some were seen already.
    tail,
    page,
    last,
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

    fn pair(e: *Emit, op: ssa.Op, x: Id, y: Id) !Id {
        return e.put(.{ .op = op, .ty = if (op.isCompare()) .i1 else .u64, .lhs = x, .rhs = y });
    }

    fn with(e: *Emit, op: ssa.Op, x: Id, c: u64) !Id {
        return e.pair(op, x, try e.word(c));
    }

    fn v128(e: *Emit, op: ssa.VectorOp, x: Id, y: Id) !Id {
        return e.put(.{ .op = .v128, .ty = op.valueType(), .lhs = x, .rhs = y, .aux = op.encode() });
    }

    fn splat(e: *Emit, all: Id) !Id {
        return e.v128(.vsplat64, all, all);
    }

    fn everywhere(e: *Emit, byte: u8) !Id {
        return e.splat(try e.word(@as(u64, byte) * eight_ones));
    }

    fn prepare(e: *Emit, stops: *const Stops) !void {
        var room: [cost.searched_tests]Span = undefined;
        for (stops.spans(&room).?) |s| {
            // `x - first <= more` over words without a sign is `x - (first + 128) < more - 127` over words with one.
            const single = s.more == 0;
            e.tests[e.len] = .{ .value = try e.everywhere(if (single) s.first else s.first +% 128) };
            if (!single) e.tests[e.len].limit = try e.everywhere(s.more +% 129);
            e.len += 1;
        }
        for (stops.needles[0..stops.len]) |n| {
            e.tests[e.len] = .{ .value = try e.splat(try e.with(.mul, try e.with(.bit_and, n, 255), eight_ones)) };
            e.len += 1;
        }
    }

    /// Ones in the bytes that may stop the loop, of the 16 at `address + offset`.
    fn stopping(e: *Emit, address: Id, offset: u32) !Id {
        const x = try e.put(.{ .op = .load128, .ty = .u8x16, .lhs = address, .rhs = offset });
        var all: Id = NONE;
        for (e.tests[0..e.len]) |t| {
            const found = if (t.limit == NONE) try e.v128(.veq_u8x16, x, t.value) else try e.v128(.vgt_i8x16, t.limit, try e.v128(.vsub_u8x16, x, t.value));
            all = if (all == NONE) found else try e.v128(.vor128, all, found);
        }
        return all;
    }

    /// Four bits for each byte, the first byte lowest.
    fn mask(e: *Emit, found: Id) !Id {
        return e.v128(.shrn, found, try e.word(4));
    }

    /// How many zeros are below the lowest one, as the code generators know it.
    fn trailing(e: *Emit, x: Id) !Id {
        const below = try e.pair(.bit_and, try e.with(.bit_xor, x, std.math.maxInt(u64)), try e.with(.sub, x, 1));
        const pairs = try e.pair(.sub, below, try e.with(.bit_and, try e.with(.lsr, below, 1), 0x5555_5555_5555_5555));
        const fours = 0x3333_3333_3333_3333;
        const nibbles = try e.pair(.add, try e.with(.bit_and, pairs, fours), try e.with(.bit_and, try e.with(.lsr, pairs, 2), fours));
        const bytes = try e.with(.bit_and, try e.pair(.add, nibbles, try e.with(.lsr, nibbles, 4)), 0x0f0f_0f0f_0f0f_0f0f);
        return e.with(.lsr, try e.with(.mul, bytes, eight_ones), 56);
    }

    /// What `v` is in the next turn.
    fn ahead(e: *Emit, l: *const Loop, v: Id) !Id {
        var x = e.f.insts.get(v);
        if (x.op == .const_u64 or !l.holds(e.f, v)) return v;
        if (x.op == .phi) return incoming(e.f, v, l.latch);
        // `slope` went the same way, so it ends.
        x.lhs = try e.ahead(l, x.lhs);
        if (x.op == .add or x.op == .sub or x.op == .gep) x.rhs = try e.ahead(l, x.rhs);
        return e.put(x);
    }
};

fn rewrite(a: A, f: *F, l: *const Loop, s: A) !void {
    const ops = f.insts.items(.op);
    const question = f.insts.get(l.question);
    const n = l.bound;
    const load = f.insts.get(l.load);
    var phis: std.ArrayList(Id) = .empty;
    var top = f.blocks.items[l.header].inst_start + 1;
    while (ops[top] == .phi) : (top += 1) try phis.append(s, top);
    var e: Emit = .{ .a = a, .f = f, .base = @intCast(f.blocks.items.len) };

    // The loop asks for the bound of now. The exit is taken only if that is the bound of the program.
    try e.open(.met, &.{});
    try f.block_preds.append(a, l.latch);
    f.blocks.items[e.block(.met)].preds_len = 1;
    const more = try e.pair(if (l.below) .cmp_ult else .cmp_ne, l.next, n);
    try e.branch(more, e.block(.start), l.exit);

    try e.open(.start, &.{.met});
    const at = try e.ahead(l, load.lhs);
    const address = if (load.rhs == 0) at else try e.with(.add, at, load.rhs);
    const left = try e.pair(.sub, n, l.next);
    // A bound such as the largest number of all lies behind the last address. The blocks end before it then, and the
    // loop, which keeps its bound, goes on from there.
    const sum = try e.pair(.add, address, left);
    const wraps = try e.pair(.cmp_ult, sum, address);
    const end = try e.put(.{ .op = .select, .ty = .u64, .lhs = wraps, .rhs = try e.word(0 -% @as(u64, wide)), .aux = sum });
    const last16 = try e.with(.sub, end, narrow);
    try e.prepare(&l.stops);
    try e.branch(try e.with(.cmp_ult, left, narrow), e.block(.tail), e.block(.near));

    try e.open(.near, &.{.start});
    const later = try e.with(.add, l.next, narrow);
    const crosses = try e.pair(.cmp_ult, try e.word(smallest_page - narrow), try e.with(.bit_and, address, smallest_page - 1));
    try e.branch(crosses, e.block(.back), e.block(.first));

    try e.open(.first, &.{.near});
    const mask_first = try e.mask(try e.stopping(address, 0));
    const up = try e.with(.add, try e.with(.bit_and, address, ~@as(u64, narrow - 1)), narrow);
    try e.branch(mask_first, e.block(.hit), e.block(.choose));

    try e.open(.choose, &.{ .first, .passed64, .passed16 });
    const next = try e.phi(.u64, .choose, &.{ .first, .passed64, .passed16 }, &.{ up, up, up });
    try e.branch(try e.pair(.cmp_ule, next, last16), e.block(.aligned), e.block(.tail));

    try e.open(.aligned, &.{.choose});
    const odd = try e.with(.bit_and, next, wide - 1);
    try e.branch(try e.with(.cmp_eq, odd, 0), e.block(.enough), e.block(.turn16));

    try e.open(.enough, &.{.aligned});
    const rest = try e.pair(.sub, end, next);
    try e.branch(try e.pair(.cmp_ule, try e.word(wide), rest), e.block(.turn64), e.block(.turn16));

    try e.open(.turn64, &.{ .enough, .passed64 });
    const block64 = try e.phi(.u64, .turn64, &.{ .enough, .passed64 }, &.{ next, next });
    var any: Id = NONE;
    for (0..wide / narrow) |i| {
        const found = try e.stopping(block64, @intCast(narrow * i));
        any = if (any == NONE) found else try e.v128(.vor128, any, found);
    }
    // The short turns find out which byte it is.
    try e.branch(try e.mask(any), e.block(.turn16), e.block(.passed64));

    try e.open(.passed64, &.{.turn64});
    const on64 = try e.with(.add, block64, wide);
    const rest64 = try e.pair(.sub, end, on64);
    try e.branch(try e.pair(.cmp_ule, try e.word(wide), rest64), e.block(.turn64), e.block(.choose));
    e.give(block64, 1, on64);
    e.give(next, 1, on64);

    try e.open(.turn16, &.{ .aligned, .enough, .turn64 });
    const block16 = try e.phi(.u64, .turn16, &.{ .aligned, .enough, .turn64 }, &.{ next, next, block64 });
    const mask16 = try e.mask(try e.stopping(block16, 0));
    try e.branch(mask16, e.block(.hit), e.block(.passed16));

    try e.open(.passed16, &.{.turn16});
    const on16 = try e.with(.add, block16, narrow);
    try e.jump(e.block(.choose));
    e.give(next, 2, on16);

    // The loop had `searched_first` turns and 16 more when it began, so the last 16 bytes are not before its first.
    try e.open(.tail, &.{ .start, .choose });
    const unread = try e.phi(.u64, .tail, &.{ .start, .choose }, &.{ address, next });
    const final = try e.with(.sub, end, 1);
    try e.branch(try e.pair(.cmp_eq, unread, end), e.block(.back), e.block(.page));

    try e.open(.page, &.{.tail});
    // With the costs of today no search gets here with a border inside these bytes that the loop has not passed, so no
    // test can see this question. It stays, so that no read depends on a cost.
    const splits = try e.pair(.cmp_ult, try e.word(smallest_page - narrow), try e.with(.bit_and, last16, smallest_page - 1));
    try e.branch(splits, e.block(.back), e.block(.last));

    try e.open(.last, &.{.page});
    const mask_last = try e.mask(try e.stopping(last16, 0));
    try e.branch(mask_last, e.block(.hit), e.block(.back));

    try e.open(.hit, &.{ .first, .turn16, .last });
    const where = try e.phi(.u64, .hit, &.{ .first, .turn16, .last }, &.{ address, block16, last16 });
    const which = try e.phi(.u64, .hit, &.{ .first, .turn16, .last }, &.{ mask_first, mask16, mask_last });
    const found = try e.pair(.add, where, try e.with(.lsr, try e.trailing(which), 2));
    try e.jump(e.block(.back));

    // The loop takes the turn that reads the address: the one that may stop, the next one, or the last one of all.
    const ways = [_]New{ .near, .tail, .page, .last, .hit };
    try e.open(.back, &ways);
    const to = try e.phi(.u64, .back, &ways, &.{ address, final, unread, final, found });
    const bound = try e.phi(f.insts.items(.ty)[n], .back, &ways, &.{ later, n, n, n, n });
    const passed = try e.pair(.sub, to, address);
    for (phis.items) |*phi| {
        const now = incoming(f, phi.*, l.latch);
        const by = step(f, l, phi.*).?;
        const far = if (by == 1) passed else try e.with(.mul, passed, by);
        const value = try e.put(.{ .op = .add, .ty = f.insts.items(.ty)[phi.*], .lhs = now, .rhs = far });
        try grow(a, f, phi.*, e.block(.back), value);
    }
    try e.jump(l.header);
    std.debug.assert(f.blocks.items.len == e.base + std.enums.values(New).len);

    // The edges of the loop.
    const header = &f.blocks.items[l.header];
    const preds: u32 = @intCast(f.block_preds.items.len);
    for (0..2) |i| try f.block_preds.append(a, f.block_preds.items[header.preds_start + i]);
    try f.block_preds.append(a, e.block(.back));
    header.preds_start = preds;
    header.preds_len = 3;
    const latch_end = f.blocks.items[l.latch].inst_end - 1;
    var turn = f.insts.get(latch_end);
    if (turn.rhs == l.exit) turn.rhs = e.block(.met) else turn.aux = e.block(.met);
    f.insts.set(latch_end, turn);
    const out = f.blocks.items[l.exit];
    std.mem.replaceScalar(Block, f.block_preds.items[out.preds_start..][0..out.preds_len], l.latch, e.block(.met));
    var phi = out.inst_start + 1;
    while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
        const x = f.insts.get(phi);
        for (f.phi_incomings.items[x.lhs..][0..x.rhs]) |*inc| if (inc.block == l.latch) {
            inc.block = e.block(.met);
        };
    }

    // The bound of now, before the first turn and in each.
    var plan: Plan = .{ .a = s, .base = f.insts.len };
    const start = incoming(f, l.counter, l.entry);
    const constant = f.insts.items(.op)[start] == .const_u64;
    var turns = if (constant and f.constValueAt(start) == 0) n else try plan.binary(.sub, n, start);
    if (l.below and turns != n and !guarded(f, l, start)) {
        const some = try plan.emit(.{ .op = .cmp_ult, .ty = .i1, .lhs = start, .rhs = n });
        turns = try plan.emit(.{ .op = .select, .ty = .u64, .lhs = some, .rhs = turns, .aux = try plan.emit(ssa.Inst.makeConst(.u64, 0)) });
    }
    const soon = try plan.immediate(.add, start, cost.searched_first);
    // Next to what asks, so that both are one instruction.
    const few = try plan.emit(.{ .op = .cmp_ult, .ty = .i1, .lhs = turns, .rhs = try plan.emit(ssa.Inst.makeConst(.u64, cost.searched_first + narrow)) });
    const at_first = try plan.emit(.{ .op = .select, .ty = f.insts.items(.ty)[n], .lhs = few, .rhs = n, .aux = soon });
    var before = f.blocks.items[l.entry].inst_end - 1;
    const enters = f.insts.get(before);
    // A comparison stays beside its branch.
    if (enters.op == .branch and enters.lhs == before - 1 and f.insts.items(.op)[before - 1].isCompare() and start != before - 1 and n != before - 1) before -= 1;
    try plan.stage(before, .insert);
    const inputs: u32 = @intCast(f.phi_incomings.items.len);
    const now = try plan.emit(.{ .op = .phi, .ty = f.insts.items(.ty)[n], .lhs = inputs, .rhs = 3, .aux = l.header });
    try f.phi_incomings.appendSlice(a, &.{ .{ .block = l.entry, .value = at_first }, .{ .block = l.latch, .value = now }, .{ .block = e.block(.back), .value = bound } });
    try plan.stage(f.blocks.items[l.header].inst_start + 1, .insert);
    var asked = question;
    if (asked.lhs == n) asked.lhs = now else asked.rhs = now;
    _ = try plan.emit(asked);
    try plan.stage(l.question, .replace);
    _ = try plan.commit(a, f);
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
