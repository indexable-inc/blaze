//! Loops that look for a byte, 16 bytes at first and then 64 at once, up or down. For wider words see `prefix`.
//!
//! A turn reads the byte next to the one before, goes on or leaves by what that byte is, and ends when a counter says
//! so. `loop_form.zig` tells all that. The loop stays as it was. Vector code goes before it, passes over the turns that
//! would not have left, and enters the loop for the turn that may. So the loop still decides every way out and every
//! value behind it.
//!
//! Passing over a turn changes nothing that the program can see:
//! - Nothing in the loop writes, calls or traps.
//! - What a turn leaves for the next one is a counter, or a word that is the same in every turn that goes on. So the
//!   state after any number of turns is known without them.
//! - Whether a turn leaves the loop is a function of its byte alone, or of its byte and values that the loop does not
//!   change. A turn may take different ways through its blocks, as `x < 32 && x != 9` does, and each byte is followed
//!   on all ways it may take. `Stops` holds at least all bytes that stop it. A byte that only looks as if it did costs
//!   time: the loop takes over there and goes on by itself.
//!
//! The reads are `peek128`, which asks for two things and promises little:
//! - Its page must hold a byte that may be read. It always holds the one that the loop would read next: the first turn
//!   reads its byte, and a later one is read as no byte before it stopped the loop and the counters let it come so far.
//!   The counters alone would not prove it: `while i < most && p[i] != 0` may end long before `most`, in front of a
//!   page that is not there.
//! - All 16 bytes must lie in that page. An aligned block does, and so do the four of an aligned 64. The first 16 and
//!   the first 64 are not aligned, so they ask, and take the aligned block that holds their byte where the answer is
//!   no.
//! What lies outside of what the program may read has no value to rely on. Bytes before the first are shifted out of
//! the mask. Those behind the last may only look like a hit: a hit behind the last turn becomes the last turn, which
//! the loop takes by itself, and no hit is missed for them, since the nearest one counts.
//!
//! Lines and words are short, so what a CPU cannot guess costs more than what it reads for nothing. Where a line starts
//! is as good as random: nothing here asks how its address is aligned, and one look decides all lines below 64 bytes.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const meaning = ssa.meaning;
const bit_count = @import("bit_count.zig");
const cost = @import("cost.zig");
const choices = @import("choices.zig");
const loop_form = @import("loop_form.zig");
const loop_lanes = @import("loop_lanes.zig");
const Draft = loop_lanes.Draft;
const Error = loop_lanes.Error;
const keep = loop_lanes.keep;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const math = std.math;

const narrow = 16;
const wide = 64;
const page = ssa.smallest_page;

/// A fault for the tests to find.
pub const Plant = enum { nothing, page, before, behind, page64, before64, behind64 };
pub var planted: Plant = .nothing;

fn plant(comptime which: Plant) bool {
    return @import("builtin").is_test and planted == which;
}

const most_blocks = 16;
const most_insts = 64;

pub fn write(a: A, r: *loop_form.Reader, form: *const loop_form.Form) Error!*Draft {
    if (form.refused != null or form.vectors or form.steady != 0) return keep(.shape);
    if (form.blocks.len > most_blocks or form.insts > most_insts) return keep(.shape);
    if (form.exits.len == 0 or form.accesses.len == 0) return keep(.no_memory_or_exit);
    const first = &form.accesses[0];
    if (first.write) return keep(.access);
    const masked = if (first.how == .steps) null else try Masked.read(r, form, first);
    const stride: i64 = if (masked) |m| @bitCast(m.cursor.turn.at) else first.stride();
    if (@abs(stride) != first.width) return keep(.stride);
    const d = try Draft.init(a, r, form);
    if (d.latch() == null) return keep(.shape);
    const entry_facts = try r.enter(form);
    defer r.store.forget(entry_facts);
    d.down = stride < 0;
    var s: Search = .{ .d = d, .down = d.down, .masked = masked };
    if (first.width > 1) {
        if (d.down or !first.always or form.accesses.len != 1 or form.forks != 0) return keep(.access);
        switch (r.f.insts.items(.op)[first.inst]) {
            .load16, .load32, .load64 => {},
            else => return keep(.access),
        }
        try s.prefix(first);
        return d;
    }
    for (form.accesses[1..]) |*x| {
        if (x.write or x.width != 1) return keep(.access);
        if (x.how != .steps or @abs(x.stride()) != 1 or !x.place.eql(first.place)) return keep(.stride);
    }
    try s.leaves();
    try s.emit(first);
    return d;
}

/// A counter can carry more than the address. Its low bits still walk
/// consecutive bytes up to the first wrap. Only search that first stretch.
const Masked = struct {
    cursor: loop_form.Sum,
    base: loop_form.Sum,
    mask: u64,
    end: Id,

    fn read(r: *loop_form.Reader, form: *const loop_form.Form, load: *const loop_form.Access) Error!Masked {
        // The header compares exactly the offset used by the load. All
        // other ways out must depend on that byte, as checked by leaves.
        if (form.accesses.len != 1 or load.block == form.head or r.f.insts.items(.op)[load.inst] != .load8) {
            return keep(.access);
        }
        for (form.exits) |e| if (e.from != form.head and e.asks.onlyCount()) return keep(.exit);
        const guard = for (form.exits) |e| {
            if (e.from == form.head) break e;
        } else return keep(.exit);
        const cmp = r.f.insts.get(guard.cond);
        const equality: ssa.Op = if (guard.stays) .cmp_ne else .cmp_eq;
        if (cmp.op != equality) return keep(.exit);
        const left = form.has(r.store.home[cmp.lhs]) and r.f.insts.items(.op)[cmp.lhs] == .bit_and;
        const offset = if (left) cmp.lhs else cmp.rhs;
        const end = if (left) cmp.rhs else cmp.lhs;
        const x = r.f.insts.get(offset);
        if (x.op != .bit_and or x.ty != .u64 or !form.has(r.store.home[offset])) return keep(.access);
        if (r.f.insts.items(.op)[x.rhs] != .const_u64) return keep(.access);
        const mask = r.f.constValueAt(x.rhs);
        if (mask < narrow or mask & (mask +% 1) != 0) return keep(.access);
        const cursor = form.sums.get(x.lhs) orelse return keep(.access);
        if (!form.regular(r, cursor) or cursor.turn.by != null) return keep(.stride);
        const base = load.place.plus(.of(offset), math.maxInt(u64)) orelse return keep(.access);
        if (!form.regular(r, base) or !base.turn.none()) return keep(.access);
        return .{ .cursor = cursor, .base = base, .mask = mask, .end = end };
    }

    fn range(m: Masked, s: *Search) Error!struct { address: Id, turns: Id } {
        const d = s.d;
        const at = try d.immediate(.bit_and, try d.sumAt(m.cursor), m.mask);
        // An end outside the mask is unreachable. Its low bits can only
        // shorten the search. If a wrap is needed, keep the scalar loop.
        const end = try d.immediate(.bit_and, try s.invariant(m.end), m.mask);
        const lo = if (s.down) end else at;
        const hi = if (s.down) at else end;
        const turns = try d.select(try d.binary(.cmp_ult, lo, hi), try d.binary(.sub, hi, lo), try d.word(0));
        return .{ .address = try d.binary(.add, try d.sumAt(m.base), at), .turns = turns };
    }
};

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
        for (&both[0], 0..) |*low, k| {
            for (kinds[0..len], 0..) |row, kind| {
                low.* |= @as(u8, @intFromBool(row >> @intCast(k) & 1 != 0)) << @intCast(kind);
            }
        }
        return both;
    }
};

const Span = struct { first: u8, more: u8 };

const Search = struct {
    d: *Draft,
    down: bool,
    masked: ?Masked,
    stops: Stops = .{},
    /// A counter is asked before the byte is read, so there may be no first turn that reads.
    asked: bool = false,
    /// The low bytes, or the bias and the limit, of each test.
    tests: [cost.searched_tests]Test = undefined,
    len: usize = 0,
    /// The tables for the halves of a byte, 15 and 0 in every byte, if the set has too many spans.
    tables: ?struct { low: Id, high: Id, half: Id, zero: Id } = null,

    const Test = struct { value: Id, limit: Id = NONE };

    fn invariant(s: *const Search, id: Id) Error!Id {
        const d = s.d;
        const x = d.inst(id);
        if (x.ty != .u64) return keep(.type);
        if (!d.form.has(d.r.store.home[id])) return id;
        if (x.op == .const_u64) return d.word(x.constVal());
        return keep(.in_the_turn);
    }

    /// One comparison keeps the loop going: (word & mask) == expected, with the mask optional.
    fn equality(s: *const Search, load: Id) Error!struct { mask: Id, expected: Id } {
        const d = s.d;
        var cond: Id = NONE;
        for (d.form.exits) |e| {
            if (e.asks.onlyCount()) continue;
            const same: ssa.Op = if (e.stays) .cmp_eq else .cmp_ne;
            if (cond != NONE or !e.always or d.inst(e.cond).op != same) return keep(.exit);
            cond = e.cond;
        }
        if (cond == NONE) return keep(.exit);
        const x = d.inst(cond);
        for ([_]Id{ x.lhs, x.rhs }, [_]Id{ x.rhs, x.lhs }) |v, expected| {
            if (v == load) return .{ .mask = NONE, .expected = try s.invariant(expected) };
            const y = d.inst(v);
            if (y.op != .bit_and or y.ty != .u64 or (y.lhs != load and y.rhs != load)) continue;
            const bits = try s.invariant(if (y.lhs == load) y.rhs else y.lhs);
            return .{ .mask = bits, .expected = try s.invariant(expected) };
        }
        return keep(.exit);
    }

    /// Skip whole groups of equal words. The counters allow every turn in the group, so the first word is
    /// readable. Keep all peeks on its page. Bytes beyond a mismatch cannot cancel a difference, so the
    /// scalar loop always decides the first mismatch, including when it is the last readable word.
    fn prefix(s: *Search, access: *const loop_form.Access) Error!void {
        const d = s.d;
        const bits = @as(u32, access.width) * 8;
        const group = wide / access.width;
        std.debug.assert(bits == 16 or bits == 32 or bits == 64);
        std.debug.assert(group * access.width == wide);
        const enter = d.block();
        const check = d.block();
        const read = d.block();
        const back = d.block();
        d.now = enter;
        d.ready = enter;
        try d.begin();
        const comparison = try s.equality(access.inst);
        var turns = try d.limit();
        if (d.maxTurns(turns) < group) return keep(.few_turns);
        // If the expected value has bits outside the mask or the loaded width, no word could match.
        // Otherwise (word & mask) ^ expected == (word ^ expected) & mask. Apply the mask once per group.
        if (bits < 64 or comparison.mask != NONE) {
            const low = @as(u64, math.maxInt(u64)) >> @intCast(64 - bits);
            const allowed = if (comparison.mask == NONE)
                try d.word(low)
            else if (bits == 64)
                comparison.mask
            else
                try d.immediate(.bit_and, comparison.mask, low);
            const fits = try d.binary(
                .cmp_eq,
                try d.binary(.bit_and, comparison.expected, allowed),
                comparison.expected,
            );
            turns = try d.select(fits, turns, try d.word(0));
        }
        const groups = try d.immediate(.lsr, turns, math.log2_int(u32, group));
        const base = try d.sumAt(access.place);
        const expected = try d.splat(comparison.expected, bits);
        const masked = if (comparison.mask == NONE) NONE else try d.splat(comparison.mask, bits);
        const zero = try d.word(0);
        try d.jump(d.number(check));

        d.now = check;
        const i = try d.phi(.u64);
        try d.give(i, d.number(enter), zero);
        const address = try d.binary(.add, base, try d.immediate(.mul, i, wide));
        const end = try d.binary(.cmp_eq, i, groups);
        try d.branch(try d.binary(.bit_or, end, try s.crosses(address, wide)), d.number(back), d.number(read));

        d.now = read;
        var parts: [wide / narrow]Id = undefined;
        for (&parts, 0..) |*v, k| {
            v.* = try d.put(.{ .op = .peek128, .ty = .u8x16, .lhs = address, .rhs = @intCast(k * narrow) });
        }
        var changed: [wide / narrow]Id = undefined;
        for (parts, &changed) |v, *c| c.* = try d.v128(.vxor128, v, expected);
        // Pair (0|2) and (1|3) so adjacent chunks (0, 1) and (2, 3) widen to 256-bit vector OR.
        const lo_hi = try d.v128(.vor128, changed[0], changed[2]);
        const hi_hi = try d.v128(.vor128, changed[1], changed[3]);
        var diff = try d.v128(.vor128, lo_hi, hi_hi);
        if (masked != NONE) diff = try d.v128(.vand128, diff, masked);
        try d.give(i, d.number(read), try d.immediate(.add, i, 1));
        try d.branch(try d.v128(.max, diff, diff), d.number(back), d.number(check));

        d.now = back;
        try s.turn(try d.immediate(.mul, i, group));
    }

    /// Fills in the bytes on which a turn leaves. Refuses if something else can decide it, or if the bytes are too many
    /// or too scattered.
    fn leaves(s: *Search) Error!void {
        const d = s.d;
        const f = d.f;
        const blocks = d.form.blocks;
        var known: Known = .{ .f = f, .d = d };
        known.fill();
        // The bytes that may bring a turn to each block.
        var here: [most_blocks]std.StaticBitSet(256) = @splat(.empty);
        here[0] = .full;
        var read = false;
        for (blocks, 0..) |b, i| {
            for (d.form.accesses) |*x| read = read or x.block == b;
            const end = f.terminator(b);
            if (end.op == .jump or end.rhs == end.aux) {
                here[place(blocks, end.aux).?].setUnion(here[i]);
                continue;
            }
            const counts = for (d.form.exits) |e| {
                if (e.from == b) break e.asks.onlyCount() or (s.masked != null and b == d.form.head);
            } else false;
            if (counts) {
                s.asked = s.asked or !read;
                for (end.edges()) |to| if (place(blocks, to)) |k| here[k].setUnion(here[i]);
                continue;
            }
            // Every turn has to read its byte.
            if (!read) return keep(.exit);
            for ([_]Block{ end.rhs, end.aux }, [_]bool{ true, false }) |to, yes| {
                var some = here[i];
                if (place(blocks, to)) |k| {
                    if (known.at(end.lhs)) |v| {
                        some.setIntersection(if (yes) known.truth[v] else known.truth[v].complement());
                    }
                    here[k].setUnion(some);
                    continue;
                }
                var out: Stops = .{ .needles = s.stops.needles, .len = s.stops.len };
                if (!known.stops(end.lhs, yes, 6, &out)) return keep(.exit);
                some.setIntersection(out.set);
                out.set = s.stops.set;
                out.set.setUnion(some);
                s.stops = out;
            }
        }
        if (s.stops.set.count() + s.stops.len == 0) return keep(.exit);
        if (!s.few()) _ = s.stops.tables() orelse return keep(.exit);
        var seen: usize = 0;
        for (' '..'~' + 1) |byte| seen += @intFromBool(s.stops.set.isSet(byte));
        if (seen > choices.limits.searched) return keep(.exit);
    }

    fn place(blocks: []const Block, b: Block) ?usize {
        return std.mem.findScalar(Block, blocks, b);
    }

    /// Whether a test for each span and each needle is as cheap as the tables.
    fn few(s: *const Search) bool {
        var room: [cost.searched_tests]Span = undefined;
        const spans = s.stops.spans(&room) orelse return false;
        return spans.len + s.stops.len <= cost.searched_tests;
    }

    fn prepare(s: *Search) Error!void {
        const d = s.d;
        if (!s.few()) {
            const both = s.stops.tables().?;
            s.tables = .{
                .low = try d.packet(@bitCast(both[0])),
                .high = try d.packet(@bitCast(both[1])),
                .half = try d.every(15, 8),
                .zero = try d.every(0, 8),
            };
        } else {
            var room: [cost.searched_tests]Span = undefined;
            for (s.stops.spans(&room).?) |x| {
                // `x - first <= more` over words without a sign is `x - (first + 128) < more - 127` over words with
                // one.
                const single = x.more == 0;
                // From 128 on there is nothing to take away.
                s.tests[s.len] = .{
                    .value = if (single)
                        try d.every(x.first, 8)
                    else if (x.first == 128)
                        NONE
                    else
                        try d.every(x.first +% 128, 8),
                };
                if (!single) s.tests[s.len].limit = try d.every(x.more +% 129, 8);
                s.len += 1;
            }
        }
        for (s.stops.needles[0..s.stops.len]) |n| {
            s.tests[s.len] = .{ .value = try d.splat(n, 8) };
            s.len += 1;
        }
    }

    /// Ones in the bytes that may stop the loop, of the 16 at `address + offset`.
    fn stopping(s: *const Search, address: Id, offset: u32) Error!Id {
        const d = s.d;
        const x = try d.put(.{ .op = .peek128, .ty = .u8x16, .lhs = address, .rhs = offset });
        var all: Id = NONE;
        if (s.tables) |t| {
            const high = try d.turned(.vshri, x, 8, 4);
            const common = try d.v128(
                .vand128,
                try d.v128(.tbl, t.low, try d.v128(.vand128, x, t.half)),
                try d.v128(.tbl, t.high, high),
            );
            all = try d.v128(.vgt_i8x16, common, t.zero);
        }
        for (s.tests[0..s.len]) |t| {
            const found = if (t.limit == NONE)
                try d.v128(.veq_u8x16, x, t.value)
            else
                try d.v128(.vgt_i8x16, t.limit, if (t.value == NONE) x else try d.v128(.vsub_u8x16, x, t.value));
            all = if (all == NONE) found else try d.v128(.vor128, all, found);
        }
        return all;
    }

    /// Four bits for each byte, the first byte lowest.
    fn mask(s: *const Search, address: Id) Error!Id {
        return s.d.v128(.shrn, try s.stopping(address, 0), try s.d.word(4));
    }

    /// A bit for each of the 64 bytes, the first byte lowest. Bit `i % 8` of each byte stays, and three times the sum
    /// of neighbours brings the eight of a byte together.
    fn mask64(s: *const Search, weights: Id, address: Id) Error!Id {
        const d = s.d;
        var parts: [wide / narrow]Id = undefined;
        for (&parts, 0..) |*part, i| part.* = try s.stopping(address, @intCast(narrow * i));
        for (&parts) |*part| part.* = try d.v128(.vand128, part.*, weights);
        const low = try d.v128(.vpairs_u8x16, parts[0], parts[1]);
        const high = try d.v128(.vpairs_u8x16, parts[2], parts[3]);
        const all = try d.v128(.vpairs_u8x16, low, high);
        const words = try d.v128(.vpairs_u8x16, all, all);
        return d.v128(.vword0, words, words);
    }

    /// How many bytes come before the nearest that stops it, times the bits that each has.
    fn nearest(s: *const Search, seen: Id) Error!Id {
        return if (s.down) bit_count.highest(s.d, seen) else bit_count.trailing(s.d, seen);
    }

    /// Takes out of the mask of an aligned block what lies on the wrong side of `address`.
    fn from(s: *const Search, seen: Id, address: Id, comptime size: u32, comptime each: u32) Error!Id {
        const d = s.d;
        const at = try d.immediate(.bit_and, address, size - 1);
        const far = try d.immediate(
            .shl,
            if (s.down) try d.binary(.sub, try d.word(size - 1), at) else at,
            math.log2_int(u32, each),
        );
        return d.binary(if (s.down) .shl else .lsr, seen, far);
    }

    /// Whether the `size` bytes from `address` on, in the direction of the loop, reach into the next page.
    fn crosses(s: *const Search, address: Id, comptime size: u32) Error!Id {
        const d = s.d;
        const at = try d.immediate(.bit_and, address, page - 1);
        return if (s.down)
            d.binary(.cmp_ult, at, try d.word(size - 1))
        else
            d.binary(.cmp_ult, try d.word(page - size), at);
    }

    /// The first of the `size` bytes that end or start at `address`.
    fn lowest(s: *const Search, address: Id, comptime size: u32) Error!Id {
        return if (s.down) s.d.immediate(.sub, address, size - 1) else address;
    }

    fn least(s: *const Search, x: Id, y: Id) Error!Id {
        return s.d.select(try s.d.binary(.cmp_ult, x, y), x, y);
    }

    /// Ends a block that goes back to the loop, for the turn that comes `passed` turns after the first.
    fn turn(s: *const Search, passed: Id) Error!void {
        const d = s.d;
        const values = try d.a.alloc(Id, d.starts.items.len);
        for (d.starts.items, values) |x, *v| v.* = for (d.form.counters) |c| {
            if (c.phi != x.phi) continue;
            if (c.step.by != null) return keep(.counter);
            break try d.binary(.add, x.value, try d.binary(.mul, passed, try d.word(c.step.at)));
        } else if (d.settled(x.phi, x.value)) x.value else return keep(.carried);
        try d.enters(d.now, values);
        try d.jump(d.form.head);
    }

    /// Most often the turns are `x < y ? y - x : 0`. Then the question whether there is one is the comparison.
    fn distance(s: *const Search, turns: Id) ?struct { stays: Id, turns: Id } {
        const d = s.d;
        const x = d.inst(turns);
        if (x.op != .select or d.constant(x.aux) != 0) return null;
        const less = d.inst(x.lhs);
        const way = d.inst(x.rhs);
        if (less.op != .cmp_ult or way.op != .sub or way.lhs != less.rhs or way.rhs != less.lhs) return null;
        return .{ .stays = x.lhs, .turns = x.rhs };
    }

    fn emit(s: *Search, access: *const loop_form.Access) Error!void {
        const d = s.d;
        const enter = d.block();
        d.now = enter;
        d.ready = enter;
        try d.begin();
        const span = if (s.masked) |m| try m.range(s) else null;
        var turns = if (span) |v| v.turns else try d.limit();
        // A loop of a few turns has nothing to win.
        if (d.maxTurns(turns) < narrow) return keep(.few_turns);
        if (s.asked) {
            const start = d.block();
            const stays = if (s.distance(turns)) |x| x.stays else try d.immediate(.cmp_ne, turns, 0);
            if (s.distance(turns)) |x| turns = x.turns;
            try d.branch(stays, d.number(start), d.form.head);
            try d.enters(enter, try d.before());
            d.now = start;
            d.ready = start;
        }
        const address = if (span) |v| v.address else try d.sumAt(access.place);
        // How many turns the last one that reads comes after the first.
        const most = if (s.asked) try d.immediate(.sub, turns, 1) else turns;
        try s.prepare();
        // 16 bytes from the first one on would reach into the next page: the aligned ones that hold it.
        const edge = d.block();
        const first = d.block();
        // One of the first bytes may stop the loop.
        const short = d.block();
        const on = d.block();
        // The same question for 64 bytes.
        const edge64 = d.block();
        const first64 = d.block();
        const seen64 = d.block();
        // The next bytes are at an aligned address.
        const choose = d.block();
        const turn64 = d.block();
        const hit = d.block();
        // Back to the loop, for the turn that reads a given address.
        const back = d.block();
        try d.branch(
            if (plant(.page)) try d.word(0) else try s.crosses(address, narrow),
            d.number(edge),
            d.number(first),
        );

        d.now = edge;
        const whole = try s.mask(try d.immediate(.bit_and, address, ~@as(u64, narrow - 1)));
        const mask_edge = if (plant(.before)) whole else try s.from(whole, address, narrow, 4);
        try d.branch(mask_edge, d.number(short), d.number(on));

        d.now = first;
        const mask_first = try s.mask(try s.lowest(address, narrow));
        try d.branch(mask_first, d.number(short), d.number(on));

        d.now = short;
        const seen = try d.phi(.u64);
        try d.give(seen, d.number(edge), mask_edge);
        try d.give(seen, d.number(first), mask_first);
        const passed = try d.immediate(.lsr, try s.nearest(seen), 2);
        try s.turn(if (plant(.behind)) passed else try s.least(passed, most));

        d.now = on;
        // A bound such as the largest number of all lies behind the last address. The blocks end before it then, and
        // the loop, which keeps its bound, goes on from there.
        const sum = try d.binary(if (s.down) .sub else .add, address, most);
        const wraps = if (s.down) try d.binary(.cmp_ult, address, sum) else try d.binary(.cmp_ult, sum, address);
        const final = try d.select(wraps, try d.word(if (s.down) wide else 0 -% @as(u64, wide + 1)), sum);
        const weights = weights: {
            // Only the longer ones need it.
            const word = try d.word(0x80402010_08040201);
            break :weights try d.v128(.vsplat64, word, word);
        };
        try d.branch(
            if (plant(.page64)) try d.word(0) else try s.crosses(address, wide),
            d.number(edge64),
            d.number(first64),
        );

        d.now = edge64;
        const whole64 = try s.mask64(weights, try d.immediate(.bit_and, address, ~@as(u64, wide - 1)));
        const mask_edge64 = if (plant(.before64)) whole64 else try s.from(whole64, address, wide, 1);
        try d.jump(d.number(seen64));

        d.now = first64;
        const mask_first64 = try s.mask64(weights, try s.lowest(address, wide));
        try d.jump(d.number(seen64));

        d.now = seen64;
        const mask_seen = try d.phi(.u64);
        try d.give(mask_seen, d.number(edge64), mask_edge64);
        try d.give(mask_seen, d.number(first64), mask_first64);
        // The byte next to the aligned block that holds the first, on the side to which the loop goes.
        const next_block = try d.immediate(
            .add,
            try d.immediate(.bit_and, address, ~@as(u64, wide - 1)),
            if (s.down) math.maxInt(u64) else wide,
        );
        try d.branch(mask_seen, d.number(hit), d.number(choose));

        d.now = choose;
        const next = try d.phi(.u64);
        try d.give(next, d.number(seen64), next_block);
        try d.branch(
            if (s.down) try d.binary(.cmp_ule, final, next) else try d.binary(.cmp_ule, next, final),
            d.number(turn64),
            d.number(back),
        );

        d.now = turn64;
        const mask_next = try s.mask64(weights, try s.lowest(next, wide));
        try d.give(next, d.number(turn64), try d.immediate(if (s.down) .sub else .add, next, wide));
        try d.branch(mask_next, d.number(hit), d.number(choose));

        d.now = hit;
        const block = try d.phi(.u64);
        try d.give(block, d.number(seen64), address);
        try d.give(block, d.number(turn64), next);
        const mask_hit = try d.phi(.u64);
        try d.give(mask_hit, d.number(seen64), mask_seen);
        try d.give(mask_hit, d.number(turn64), mask_next);
        const found = try d.binary(if (s.down) .sub else .add, block, try s.nearest(mask_hit));
        const before = if (plant(.behind64))
            found
        else if (s.down)
            try d.select(try d.binary(.cmp_ult, final, found), found, final)
        else
            try s.least(found, final);
        try d.jump(d.number(back));

        // The loop takes the turn that may stop, or the last one of all.
        d.now = back;
        const to = try d.phi(.u64);
        try d.give(to, d.number(choose), final);
        try d.give(to, d.number(hit), before);
        try s.turn(if (s.down) try d.binary(.sub, address, to) else try d.binary(.sub, to, address));
    }
};

/// The values of a turn that follow from its byte alone, for each byte.
const Known = struct {
    f: *const F,
    d: *const Draft,
    ids: [most_insts]Id = undefined,
    len: usize = 0,
    /// The bytes for which the value is not zero.
    truth: [most_insts]std.StaticBitSet(256) = undefined,

    fn at(k: *const Known, v: Id) ?usize {
        return std.mem.findScalar(Id, k.ids[0..k.len], v);
    }

    fn fill(k: *Known) void {
        const f = k.f;
        // Operands come before their users, as the phis of the head are none of these.
        for (k.d.form.blocks) |b| {
            const info = f.blocks.items[b];
            for (info.inst_start + 1..info.inst_end - 1) |i| {
                const x = f.insts.get(i);
                const own = switch (x.op) {
                    .load8 => true,
                    .phi, .nop, .const_u64, .gep => false,
                    .reinterpret => x.ty.isIntOrPtr() and
                        f.insts.items(.ty)[x.lhs].isIntOrPtr() and
                        k.at(x.lhs) != null,
                    else => blk: {
                        if (!harmless(x.op)) break :blk false;
                        var some = false;
                        var inputs = x.directOperands();
                        while (inputs.next()) |input| {
                            if (k.at(input.value) != null) {
                                some = true;
                            } else if (f.insts.items(.op)[input.value] != .const_u64) {
                                break :blk false;
                            }
                        }
                        break :blk some;
                    },
                };
                if (!own or k.len == k.ids.len) continue;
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

    fn inside(k: *const Known, v: Id) bool {
        return k.d.form.has(k.d.r.store.home[v]);
    }

    /// Whether `v` is the byte of the turn.
    fn turn(k: *const Known, v: Id) bool {
        return k.f.insts.items(.op)[v] == .load8 and k.inside(v);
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
        if (depth == 0 or !k.inside(v)) return false;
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
                if (!same or !k.turn(if (left) x.lhs else x.rhs) or k.inside(needle)) return false;
                if (out.len == out.needles.len or !k.f.insts.items(.ty)[needle].isIntOrPtr()) return false;
                out.needles[out.len] = needle;
                out.len += 1;
                return true;
            },
            else => return false,
        }
    }
};

/// Operations that depend on their operands alone and never trap.
fn harmless(op: ssa.Op) bool {
    return switch (op) {
        .const_u64, .nop, .copy, .reinterpret, .select, .gep => true,
        .add, .sub, .mul, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr => true,
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => true,
        else => false,
    };
}
