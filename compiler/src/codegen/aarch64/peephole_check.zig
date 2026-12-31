//! Translation validation of what runs after the allocation check: cold-branch
//! hints and the word peephole. The old words are proved, the new words are not.
//!
//! Both are run symbolically from the same cut to the next one. Every old path
//! between two cuts must have the same calls, loads, memory and live registers
//! in the new words. A register that the old words may still read starts with
//! one symbol on both sides; any other starts with two different ones. So a
//! wrong cut list or a wrong liveness makes a proof fail; neither can make one
//! succeed. Nothing here calls the peephole or `enc.zig`.
const std = @import("std");
const check = @import("../regalloc_check.zig");
const decode = @import("regalloc_decode.zig");
const Allocator = std.mem.Allocator;
const Step = check.Step;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const math = std.math;
const NONE = @import("../../ir/ssa/mod.zig").NONE;
const NOP = 0xD503201F;

/// What a call reads and loses is a fact of its signature, not of its word.
pub const Call = struct { pos: u32, reads: u64, lost: u64 };
pub const Program = struct { words: []const u32, patches: check.Patches = .{}, landings: []const check.Landing = &.{} };
pub const Input = struct {
    old: Program,
    new: Program,
    calls: []const Call = &.{},
    /// Registers that the caller reads after a return.
    returned: u64,
    /// For each old word the new place with the state from before it, NONE where there may be none.
    cuts: []const u32,
};
pub const Fault = struct {
    kind: enum {
        none,
        undecodable,
        wrong_patch,
        bad_cut,
        endless,
        wrong_register,
        wrong_memory,
        wrong_loads,
        wrong_branch,
        wrong_call,
        wrong_end,
        wrong_landing,
    } = .none,
    old: u32 = 0,
    new: u32 = 0,
    loc: u32 = NONE,
};
pub const Error = error{ WrongPeephole, OutOfMemory };

/// Lets a test plant faults in what the check is about to see.
pub const Witness = struct { see: *const fn (*Witness, Input) void };
pub threadlocal var witness: ?*Witness = null;

const FLAGS = 64;
const SP = 65;
const LOCS = 66;
const Mask = u128;

const Tag = enum(u32) {
    constant,
    add,
    sub,
    mul,
    shl,
    /// The low `k` bytes with their sign above them.
    extend,
    band,
    zero,
    zero32,
    holds,
    choose,
    flags_add,
    flags_sub,
    flags_and,
    carry_add,
    /// A double occupies the low half of a vector. A scalar load or move into
    /// that half clears the high half. A store or move out reads only the low half.
    to_double,
    from_double,
    load,
    store,
    seen_load,
    index,
    symbol,
    call,
    argument,
    after,
    word,
    word_flags,
    word_memory,
};
const Term = struct {
    tag: Tag,
    a: u32 = NONE,
    b: u32 = NONE,
    c: u32 = NONE,
    k: u64 = 0,

    fn words(t: Term) [3]u64 {
        return .{ @as(u64, @backingInt(t.tag)) << 32 | t.a, @as(u64, t.b) << 32 | t.c, t.k };
    }

    /// Every kind of term is hashed for each word of code, where a general byte hash took most of the check.
    fn hash(t: Term) usize {
        const w = t.words();
        const r = math.mulWide(
            u64,
            w[0] ^ w[2] ^ 0x9e37_79b9_7f4a_7c15,
            w[1] ^ math.rotl(u64, w[2], 29) ^ 0xe703_7ed1_a0b4_28db,
        );
        return @intCast(@as(u64, @truncate(r)) ^ @as(u64, @truncate(r >> 64)));
    }

    fn eql(t: Term, u: Term) bool {
        const x = t.words();
        const y = u.words();
        return x[0] == y[0] and x[1] == y[1] and x[2] == y[2];
    }
};
/// The stores of a path can cost the square of its length, so a block is divided at the first word behind this many
/// that has a place. Any number is sound: a smaller one compares more often, and a larger one keeps more terms. Few
/// stores stand in a row without a place, because a rewrite moves a store over a few words at most.
pub const path_words = 256;

/// Ids below this are what a register or memory held at the cut.
const FRESH = 256;
const MEMORY = 200;
const LOADS = 201;

const Side = struct { r: [LOCS]u32, memory: u32 = MEMORY, loads: u32 = LOADS, pos: u32 };
const Condition = struct { term: u32, is: bool };
const Read = struct {
    load: u32,
    spill: bool,

    fn before(_: void, x: Read, y: Read) bool {
        return if (x.load != y.load) x.load < y.load else @intFromBool(x.spill) < @intFromBool(y.spill);
    }
};
const Path = struct {
    side: Side,
    from: u32,
    steps: u32 = 0,
    calls: [1]u32 = undefined,
    n_calls: u32 = 0,
    known: [16]Condition = undefined,
    n_known: u32 = 0,
    /// Which way each branch went, the first in the lowest bit.
    went: u64 = 0,
    n_branches: u32 = 0,

    fn turn(p: *Path, taken: bool) void {
        p.went |= @as(u64, @intFromBool(taken)) << @intCast(p.n_branches);
        p.n_branches += 1;
    }

    fn learn(c: *Check, p: *Path, when: Condition) Error!void {
        if (p.n_known == p.known.len) return c.fail(.endless);
        p.known[p.n_known] = when;
        p.n_known += 1;
    }
};
const End = union(enum) { cut, ret, trap: u32 };
const Outcome = union(enum) { next, branch: struct { when: Condition, target: u32 }, end: End };
const thread_kind = std.meta.fieldIndex(check.Patches, "thread_addr").?;
/// Registers that a thread-local's address may change apart from x0: x16, x17, x30, and the vectors from 16 up.
const thread_lost: u64 = 1 << 16 | 1 << 17 | 1 << 30 | @as(u64, 0xffff_0000) << check.FP;
/// What a patch says of a word. An address is one step of several words: the first says which address, the rest are
/// `inside`.
const Note = union(enum) { call: u32, address: struct { rd: u8, kind: u32, value: u32 }, inside };

pub fn prove(a: Allocator, in: Input) Error!void {
    if (@import("builtin").is_test) if (witness) |w| w.see(w, in);
    var fault: Fault = .{};
    run(a, in, &fault) catch |err| {
        if (err == error.WrongPeephole) {
            std.debug.print("peephole check: {t} at old word {d}, new word {d}, location {d}\n", .{
                fault.kind, fault.old,
                fault.new,  @as(i64, @as(i32, @bitCast(fault.loc))),
            });
        }
        return err;
    };
}

pub fn run(gpa: Allocator, in: Input, fault: *Fault) Error!void {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const n = in.old.words.len;
    var c = Check{
        .a = a,
        .in = in,
        .live = undefined,
        .cut = undefined,
        .call_at = undefined,
        .landing = undefined,
        .notes = undefined,
    };
    errdefer fault.* = c.fault;
    if (in.cuts.len < n or n == 0 or in.cuts[0] != 0) return c.fail(.bad_cut);
    try c.terms.appendNTimes(a, .{ .tag = .symbol }, FRESH);
    c.notes = .{ try c.note(in.old), try c.note(in.new) };
    c.call_at = try a.alloc(u32, n);
    @memset(c.call_at, NONE);
    for (in.calls, 0..) |x, k| {
        if (x.pos >= n) return c.fail(.wrong_patch);
        c.call_at[x.pos] = @intCast(k);
    }
    c.landing = try a.alloc(u32, in.calls.len);
    @memset(c.landing, NONE);
    if (in.old.landings.len != in.new.landings.len) return c.fail(.wrong_landing);
    for (in.old.landings, 0..) |l, k| {
        if (l.returns == 0 or l.returns >= n or l.pad >= n or c.call_at[l.returns - 1] == NONE) {
            return c.fail(.wrong_landing);
        }
        c.landing[c.call_at[l.returns - 1]] = @intCast(k);
    }
    try c.shape();
    c.slots = try a.alloc(u32, 256);
    for (0..n) |p| {
        if (c.cut[p]) {
            // No path from another cut names a term of this one, so the table stays small.
            c.terms.shrinkRetainingCapacity(FRESH);
            @memset(c.slots, 0);
            var path = Path{ .side = .{ .r = undefined, .pos = @intCast(p) }, .from = @intCast(p) };
            for (&path.side.r, 0..) |*x, r| x.* = @intCast(r);
            try c.walk(&path);
        }
    }
}

const Check = struct {
    a: Allocator,
    in: Input,
    fault: Fault = .{},
    /// What the old words may read before writing, at each cut.
    live: []Mask,
    cut: []bool,
    call_at: []u32,
    /// The landing pad of each call, by its place in both lists.
    landing: []u32,
    notes: [2][]const ?Note,
    terms: ArrayListUnmanaged(Term) = .empty,
    /// The stores that come after a new one in the one order, the last first.
    later: ArrayListUnmanaged(u32) = .empty,
    /// The loads of a side, while `ordered` sorts them.
    reads: ArrayListUnmanaged(Read) = .empty,
    /// Open addressing over `terms`. Zero is empty: that id is the symbol of a register.
    slots: []u32 = &.{},
    path: *const Path = undefined,

    fn fail(c: *Check, kind: @FieldType(Fault, "kind")) Error {
        c.fault.kind = kind;
        return error.WrongPeephole;
    }

    // ---- terms ----

    fn term(c: *Check, t: Term) Error!u32 {
        var at = t.hash() & (c.slots.len - 1);
        while (c.slots[at] != 0) : (at = (at + 1) & (c.slots.len - 1)) {
            if (t.eql(c.terms.items[c.slots[at]])) return c.slots[at];
        }
        const id: u32 = @intCast(c.terms.items.len);
        try c.terms.append(c.a, t);
        c.slots[at] = id;
        if ((id - FRESH) * 2 >= c.slots.len) try c.widen();
        return id;
    }

    fn widen(c: *Check) Error!void {
        const slots = try c.a.alloc(u32, c.slots.len * 4);
        @memset(slots, 0);
        for (c.terms.items[FRESH..], FRESH..) |t, id| {
            var at = t.hash() & (slots.len - 1);
            while (slots[at] != 0) at = (at + 1) & (slots.len - 1);
            slots[at] = @intCast(id);
        }
        c.slots = slots;
    }

    fn constant(c: *Check, v: u64) Error!u32 {
        return c.term(.{ .tag = .constant, .k = v });
    }

    fn valueOf(c: *const Check, id: u32) ?u64 {
        const t = c.terms.items[id];
        return if (t.tag == .constant) t.k else null;
    }

    /// One form per sum: a base plus one constant.
    fn plus(c: *Check, x: u32, k: u64) Error!u32 {
        if (k == 0) return x;
        const t = c.terms.items[x];
        if (t.tag == .constant) return c.constant(t.k +% k);
        if (t.tag == .add and t.b == NONE) return c.plus(t.a, t.k +% k);
        return c.term(.{ .tag = .add, .a = x, .k = k });
    }

    fn based(c: *const Check, x: u32) struct { base: u32, k: u64 } {
        const t = c.terms.items[x];
        return if (t.tag == .add and t.b == NONE) .{ .base = t.a, .k = t.k } else .{ .base = x, .k = 0 };
    }

    fn sum(c: *Check, x: u32, y: u32) Error!u32 {
        if (c.valueOf(x)) |k| return c.plus(y, k);
        if (c.valueOf(y)) |k| return c.plus(x, k);
        return c.term(.{ .tag = .add, .a = @min(x, y), .b = @max(x, y) });
    }

    fn minus(c: *Check, x: u32, y: u32) Error!u32 {
        if (c.valueOf(y)) |k| return c.plus(x, 0 -% k);
        return c.term(.{ .tag = .sub, .a = x, .b = y });
    }

    fn product(c: *Check, x: u32, y: u32) Error!u32 {
        return c.term(.{ .tag = .mul, .a = @min(x, y), .b = @max(x, y) });
    }

    fn shifted(c: *Check, x: u32, k: u6) Error!u32 {
        if (k == 0) return x;
        if (c.valueOf(x)) |v| return c.constant(v << k);
        return c.term(.{ .tag = .shl, .a = x, .k = k });
    }

    fn isZero(c: *Check, x: u32, wide: bool) Error!Condition {
        if (wide) {
            const v = c.terms.items[x];
            if (v.tag == .choose) {
                if (c.valueOf(v.b) == 1 and c.valueOf(v.c) == 0) return .{ .term = v.a, .is = false };
                if (c.valueOf(v.b) == 0 and c.valueOf(v.c) == 1) return .{ .term = v.a, .is = true };
            }
        }
        const t = try c.term(.{ .tag = if (wide) .zero else .zero32, .a = x });
        return .{ .term = t, .is = true };
    }

    fn condition(c: *Check, flags: u32, code: u32) Error!Condition {
        const is = code & 1 == 0;
        if (code >> 1 == 7) return .{ .term = try c.constant(1), .is = true };
        const f = c.terms.items[flags];
        // The rewrite may ask for the carry of a sum where the old words compared the sum, and a sum of constants no
        // longer says of what it is made.
        if (f.tag == .flags_add or f.tag == .flags_sub) {
            if (c.valueOf(f.a)) |x| {
                if (c.valueOf(f.b)) |y| {
                    return .{ .term = try c.constant(1), .is = holds(f.tag == .flags_sub, x, y, code >> 1) == is };
                }
            }
        }
        // A word less itself is a difference of constants too, and nothing carries out of a sum with 0.
        if (f.tag == .flags_sub and f.a == f.b) {
            return .{ .term = try c.constant(1), .is = holds(true, 0, 0, code >> 1) == is };
        }
        if (f.tag == .flags_add and code >> 1 == 1 and (c.valueOf(f.a) == 0 or c.valueOf(f.b) == 0)) {
            return .{ .term = try c.constant(1), .is = !is };
        }
        if (code >> 1 == 0 and (f.tag == .flags_and or (f.tag == .flags_sub and c.valueOf(f.b) == 0))) {
            const z = try c.isZero(f.a, true);
            return .{ .term = z.term, .is = z.is == is };
        }
        if (code >> 1 == 1) {
            // A sum with nothing never carries, and to take a value from itself, or nothing from it, never borrows. The
            // old words may compare such a sum with its one part, which is then the same value.
            if (f.tag == .flags_add and (c.valueOf(f.a) == 0 or c.valueOf(f.b) == 0)) {
                return .{ .term = try c.constant(1), .is = !is };
            }
            if (f.tag == .flags_sub and (f.a == f.b or c.valueOf(f.b) == 0)) {
                return .{ .term = try c.constant(1), .is = is };
            }
            if (f.tag == .flags_add) {
                const t = try c.term(.{ .tag = .carry_add, .a = f.a, .b = f.b });
                return .{ .term = t, .is = is };
            }
            if (f.tag == .flags_sub) {
                const lhs = c.terms.items[f.a];
                // Both are one base and a constant, so the first is the second and what is between the constants. The
                // second may have been a sum before, and then its base is no part of the question.
                const x = c.based(f.a);
                const y = c.based(f.b);
                if (x.base == y.base) {
                    const kc = try c.constant(x.k -% y.k);
                    const t = try c.term(.{ .tag = .carry_add, .a = @min(f.b, kc), .b = @max(f.b, kc) });
                    return .{ .term = t, .is = !is };
                }
                if (lhs.tag == .add and lhs.b != NONE and (lhs.a == f.b or lhs.b == f.b)) {
                    const t = try c.term(.{ .tag = .carry_add, .a = lhs.a, .b = lhs.b });
                    return .{ .term = t, .is = !is };
                }
                // Any word is some word and `k`, and it is below `k` exactly where that sum carries. How the first word
                // was made does not matter, so a sum of several constants needs no case of its own.
                if (c.valueOf(f.b)) |k| {
                    const rest = try c.plus(f.a, 0 -% k);
                    const t = try c.term(.{ .tag = .carry_add, .a = @min(rest, f.b), .b = @max(rest, f.b) });
                    return .{ .term = t, .is = !is };
                }
            }
        }
        return .{ .term = try c.term(.{ .tag = .holds, .a = flags, .k = code >> 1 }), .is = is };
    }

    /// The even condition of pair `pair`, after ADDS or SUBS of two words.
    fn holds(sub: bool, x: u64, y: u64, pair: u32) bool {
        const v = if (sub) x -% y else x +% y;
        const n = v >> 63 != 0;
        const z = v == 0;
        const carry = if (sub) x >= y else v < x;
        const over = ((x ^ v) & (if (sub) x ^ y else y ^ v)) >> 63 != 0;
        return switch (pair) {
            0 => z,
            1 => carry,
            2 => n,
            3 => over,
            4 => carry and !z,
            5 => n == over,
            6 => n == over and !z,
            else => unreachable,
        };
    }

    fn decided(c: *const Check, p: *const Path, w: Condition) ?bool {
        const t = c.terms.items[w.term];
        if (t.tag == .constant) return w.is;
        if (t.tag == .zero) if (c.valueOf(t.a)) |v| return (v == 0) == w.is;
        for (p.known[0..p.n_known]) |k| if (k.term == w.term) return k.is == w.is;
        return null;
    }

    // ---- one word ----

    fn note(c: *Check, prog: Program) Error![]const ?Note {
        const out = try c.a.alloc(?Note, prog.words.len);
        @memset(out, null);
        inline for (@typeInfo(check.Patches).@"struct".field_names, 0..) |name, kind| {
            for (@field(prog.patches, name)) |p| {
                // A direct call is one reserved word, an address is two, a thread-local's is four.
                const size: u32 = if (kind == 0) 1 else if (kind == thread_kind) 4 else 2;
                if (p.pos + size > prog.words.len) return c.fail(.wrong_patch);
                for (p.pos..p.pos + size) |i| if (prog.words[i] != NOP or out[i] != null) return c.fail(.wrong_patch);
                @memset(out[p.pos..][0..size], .inside);
                out[p.pos] = if (kind == 0)
                    .{ .call = p.value }
                else
                    .{ .address = .{ .rd = p.rd, .kind = kind, .value = p.value } };
            }
        }
        return out;
    }

    fn fetch(c: *Check, comptime new: bool, pos: u32) Error!Step {
        const prog = if (new) c.in.new else c.in.old;
        if (new) c.fault.new = pos else c.fault.old = pos;
        return (decode.Decoder{ .words = prog.words }).decode(pos) orelse c.fail(.undecodable);
    }

    /// What the new word at `pos` loads from among the new words, which nobody writes and no patch changes.
    fn literal(c: *Check, pos: u32) Error!?u64 {
        const words = c.in.new.words;
        if (pos >= words.len or words[pos] >> 24 != 0x58) return null;
        c.fault.new = pos;
        const w = words[pos];
        const distance: i19 = @bitCast(@as(u19, @truncate(w >> 5)));
        const at = @as(i64, pos) + distance;
        if (w & 31 == 31 or at < 0 or at + 2 > words.len) return c.fail(.undecodable);
        const k: usize = @intCast(at);
        if (c.notes[1][k] != null or c.notes[1][k + 1] != null) return c.fail(.undecodable);
        return @as(u64, words[k + 1]) << 32 | words[k];
    }

    fn get(c: *Check, s: *const Side, r: u8) Error!u32 {
        return switch (r) {
            check.ZERO => c.constant(0),
            check.SP => s.r[SP],
            check.NO => NONE,
            else => s.r[r],
        };
    }

    fn set(s: *Side, r: u8, v: u32) void {
        switch (r) {
            check.ZERO, check.NO => {},
            check.SP => s.r[SP] = v,
            else => s.r[r] = v,
        }
    }

    fn target(c: *Check, comptime new: bool, s: Step) Error!u32 {
        const n = (if (new) c.in.new else c.in.old).words.len;
        if (s.target < 0 or s.target >= n) return c.fail(.wrong_branch);
        return @intCast(s.target);
    }

    fn step(c: *Check, comptime new: bool, p: *Path, s: *Side, used: *u32) Error!Outcome {
        const pos = s.pos;
        if (new) {
            if (try c.literal(pos)) |v| {
                set(s, @intCast(c.in.new.words[pos] & 31), try c.constant(v));
                s.pos = pos + 1;
                return .next;
            }
        }
        const x = try c.fetch(new, pos);
        const w = (if (new) c.in.new else c.in.old).words[pos];
        s.pos = pos + 1;
        if (c.notes[@intFromBool(new)][pos]) |n| switch (n) {
            .address => |v| {
                const symbol = try c.term(.{ .tag = .symbol, .a = v.kind, .b = v.value });
                s.pos = pos + 2;
                if (v.kind == thread_kind) {
                    s.pos = pos + 4;
                    s.r[FLAGS] = try c.term(.{ .tag = .after, .a = symbol, .b = s.r[FLAGS], .k = FLAGS });
                    var lost = thread_lost;
                    while (lost != 0) : (lost &= lost - 1) {
                        const r = @ctz(lost);
                        s.r[r] = try c.term(.{ .tag = .after, .a = symbol, .b = s.r[r], .k = r });
                    }
                }
                set(s, v.rd, symbol);
                return .next;
            },
            .inside => return c.fail(.wrong_patch),
            .call => |callee| {
                try c.call(new, p, s, pos, used, try c.term(.{ .tag = .call, .k = callee }));
                return .next;
            },
        };
        const wide = w >> 31 == 1;
        switch (x.kind) {
            .nop, .vzeroupper => {},
            .imm => set(s, x.rd, try c.constant(x.imm)),
            .insert => {
                const from = try c.get(s, x.rd);
                set(
                    s,
                    x.rd,
                    if (c.valueOf(from)) |v|
                        try c.constant(v & x.keep | x.imm)
                    else
                        try c.term(.{ .tag = .word, .a = from, .k = w }),
                );
            },
            .move => {
                const source = try c.get(s, x.a);
                const result = switch (w & 0xfffffc00) {
                    0x9e670000 => try c.term(.{ .tag = .to_double, .a = source }),
                    0x9e660000 => try c.term(.{ .tag = .from_double, .a = source }),
                    else => if (x.a < check.FP and x.rd < check.FP or x.a == check.ZERO)
                        source
                    else
                        try c.term(.{ .tag = .word, .a = source, .k = w }),
                };
                set(s, x.rd, result);
            },
            .add, .sp_set => {
                const from = try c.get(s, x.a);
                const sum_term = try c.plus(from, @bitCast(x.disp));
                const dst = if (x.kind == .sp_set) check.SP else x.rd;
                set(s, dst, if (wide) sum_term else if (x.kind == .add and x.a != check.SP)
                    try c.term(.{ .tag = .band, .a = sum_term, .k = 0x101F })
                else
                    try c.term(.{ .tag = .word, .a = from, .k = w }));
            },
            .op => try c.op(s, x, w),
            .load, .store => try c.memory(s, x, w),
            .jump => s.pos = try c.target(new, x),
            .cond => {
                const when = if (x.flags_in) try c.condition(s.r[FLAGS], w & 15) else blk: {
                    const tested = try c.get(s, x.a);
                    // TBZ asks what AND with the one bit leaves.
                    var z = if (w & 0x7E000000 == 0x36000000) z: {
                        const asked = w >> 31 << 5 | (w >> 19 & 31);
                        break :z try c.isZero(
                            try c.term(.{ .tag = .band, .a = tested, .k = 0x1000 | (64 - asked & 63) << 6 }),
                            true,
                        );
                    } else try c.isZero(tested, wide);
                    z.is = z.is == (w >> 24 & 1 == 0);
                    break :blk z;
                };
                return .{ .branch = .{ .when = when, .target = try c.target(new, x) } };
            },
            .call_reg => try c.call(new, p, s, pos, used, try c.term(.{ .tag = .call, .a = try c.get(s, x.a) })),
            .syscall => try c.call(new, p, s, pos, used, try c.term(.{ .tag = .call, .b = w })),
            .ret => return .{ .end = .ret },
            .trap => return .{ .end = .{ .trap = w } },
            .call, .jump_reg, .push, .pop, .mask, .sp_align => return c.fail(.undecodable),
        }
        return .next;
    }

    /// Arithmetic that the peephole rewrites has meaning; any other word is a
    /// function of its inputs that only the same word computes.
    fn op(c: *Check, s: *Side, x: Step, w: u32) Error!void {
        const l = try c.get(s, x.a);
        const r = try c.get(s, x.b);
        const shift: u6 = @truncate(w >> 10);
        if (w & 0xDF200000 == 0x8B000000 and w >> 22 & 3 == 0) {
            const y = try c.shifted(r, shift);
            if (x.flags_out) s.r[FLAGS] = try c.term(.{ .tag = .flags_add, .a = @min(l, y), .b = @max(l, y) });
            return set(s, x.rd, try c.sum(l, y));
        }
        if (w & 0xDF200000 == 0xCB000000 and w >> 22 & 3 == 0) {
            const y = try c.shifted(r, shift);
            if (x.flags_out) s.r[FLAGS] = try c.term(.{ .tag = .flags_sub, .a = l, .b = y });
            return set(s, x.rd, try c.minus(l, y));
        }
        if (w & 0xFF200000 == 0x0B000000 and w >> 22 & 3 == 0 and shift < 32) {
            const v = try c.sum(l, try c.shifted(r, shift));
            return set(s, x.rd, try c.term(.{ .tag = .band, .a = v, .k = 0x101F }));
        }
        if (w & 0xFF200000 == 0x4B000000 and w >> 22 & 3 == 0 and shift < 32) {
            const v = try c.minus(l, try c.shifted(r, shift));
            return set(s, x.rd, try c.term(.{ .tag = .band, .a = v, .k = 0x101F }));
        }
        if (w & 0xFF800000 == 0xB1000000) {
            const k = @as(u64, w >> 10 & 0xfff) << @intCast((w >> 22 & 1) * 12);
            const kc = try c.constant(k);
            s.r[FLAGS] = try c.term(.{ .tag = .flags_add, .a = @min(l, kc), .b = @max(l, kc) });
            return set(s, x.rd, try c.plus(l, k));
        }
        if (w & 0xFF800000 == 0xF1000000) {
            const k = @as(u64, w >> 10 & 0xfff) << @intCast((w >> 22 & 1) * 12);
            s.r[FLAGS] = try c.term(.{ .tag = .flags_sub, .a = l, .b = try c.constant(k) });
            return set(s, x.rd, try c.plus(l, 0 -% k));
        }
        // The carry as a number.
        if (w & 0xFFFFFFE0 == 0x9A1F03E0) {
            const when = try c.condition(s.r[FLAGS], 2);
            const arms = [2]u32{ try c.constant(@intFromBool(when.is)), try c.constant(@intFromBool(!when.is)) };
            return set(s, x.rd, try c.term(.{ .tag = .choose, .a = when.term, .b = arms[0], .c = arms[1] }));
        }
        // Logical immediates: AND and ANDS.
        if (w & 0x9F800000 == 0x92000000 and (w >> 29 & 3 == 0 or w >> 29 & 3 == 3)) {
            const v = try c.term(.{ .tag = .band, .a = l, .k = w >> 10 & 0x1fff });
            if (x.flags_out) s.r[FLAGS] = try c.term(.{ .tag = .flags_and, .a = v });
            return set(s, x.rd, v);
        }
        // Multiply-add and multiply-subtract on whole or 32-bit registers.
        if (w & 0x7FE00000 == 0x1B000000) {
            const m = try c.product(try c.get(s, gpr(w >> 5)), try c.get(s, gpr(w >> 16)));
            const onto = try c.get(s, gpr(w >> 10));
            const v = if (w >> 15 & 1 == 1) try c.minus(onto, m) else try c.sum(onto, m);
            return set(s, x.rd, if (w >> 31 == 1) v else try c.term(.{ .tag = .band, .a = v, .k = 0x101F }));
        }
        // UBFM whose rotation is one more than its last bit is a left shift.
        if (w & 0xFFC00000 == 0xD3400000) {
            const turn = w >> 16 & 63;
            const last = w >> 10 & 63;
            if (last != 63 and turn == last + 1) return set(s, x.rd, try c.shifted(l, @intCast(63 - last)));
        }
        // SBFM from bit 0: SXTB, SXTH and SXTW.
        if (w & 0xFFFF0000 == 0x93400000) switch (w >> 10 & 63) {
            7, 15, 31 => |last| return set(s, x.rd, try c.term(.{ .tag = .extend, .a = l, .k = (last + 1) / 8 })),
            else => {},
        };
        // CSEL, CSINC, CSINV and CSNEG.
        if (w & 0xBFE00800 == 0x9A800000) {
            const when = try c.condition(s.r[FLAGS], w >> 12 & 15);
            const turned = if (w >> 30 & 1 == 1) try c.minus(try c.constant(math.maxInt(u64)), r) else r;
            const other = if (w >> 10 & 1 == 1) try c.plus(turned, 1) else turned;
            if (c.decided(c.path, when)) |yes| return set(s, x.rd, if (yes) l else other);
            const arms = if (when.is) [2]u32{ l, other } else [2]u32{ other, l };
            return set(s, x.rd, try c.term(.{ .tag = .choose, .a = when.term, .b = arms[0], .c = arms[1] }));
        }
        var in = try c.term(.{ .tag = .word, .a = l, .b = r, .c = try c.get(s, x.c), .k = w });
        if (x.flags_in) in = try c.term(.{ .tag = .word, .a = in, .b = s.r[FLAGS] });
        set(s, x.rd, in);
        if (x.flags_out) s.r[FLAGS] = try c.term(.{ .tag = .word_flags, .a = in });
    }

    fn transferred(c: *Check, reg: u8, width: u8, value: u32, direction: Tag) Error!u32 {
        std.debug.assert(direction == .to_double or direction == .from_double);
        if (width != 8 or reg < check.FP or reg >= check.FP + 32) return value;
        return c.term(.{ .tag = direction, .a = value });
    }

    fn memory(c: *Check, s: *Side, x: Step, w: u32) Error!void {
        const base = try c.get(s, x.base);
        const at = if (x.index == check.NO)
            try c.plus(base, @bitCast(x.disp))
        else
            try c.term(.{ .tag = .index, .a = base, .b = try c.get(s, x.index), .k = w >> 12 & 15 });
        // Acquire, release and exclusive accesses are kept word for word.
        if (w & 0x3F000000 == 0x08000000) {
            var value: u32 = NONE;
            if (x.kind == .store) {
                value = try c.get(s, x.a);
                if (x.b != check.NO) value = try c.term(.{ .tag = .argument, .a = value, .b = try c.get(s, x.b) });
            }
            s.memory = try c.term(.{ .tag = .word_memory, .a = s.memory, .b = at, .c = value, .k = w });
            set(s, x.rd, try c.term(.{ .tag = .after, .a = s.memory }));
            return set(s, x.rd2, try c.term(.{ .tag = .after, .a = s.memory, .k = 1 }));
        }
        if (x.kind == .store) {
            const v = [2]u32{ try c.get(s, x.a), try c.get(s, x.b) };
            s.memory = try c.store(s.memory, at, try c.transferred(x.a, x.width, v[0], .from_double), x.width);
            if (x.b != check.NO) {
                s.memory = try c.store(
                    s.memory,
                    try c.plus(at, x.width),
                    try c.transferred(x.b, x.width, v[1], .from_double),
                    x.width,
                );
            }
            return;
        }
        const spill = x.base == check.SP and x.index == check.NO and x.width == 16;
        const plain = try c.load(s, at, x.width, spill);
        const first = if (x.signed) try c.term(.{ .tag = .extend, .a = plain, .k = x.width }) else plain;
        const second = if (x.rd2 != check.NO) try c.load(s, try c.plus(at, x.width), x.width, spill) else NONE;
        set(s, x.rd, try c.transferred(x.rd, x.width, first, .to_double));
        set(s, x.rd2, try c.transferred(x.rd2, x.width, second, .to_double));
    }

    /// Whether a store touches none of the `width` bytes at `at`: the same base, at a distance that the check knows.
    fn apart(c: *const Check, other: Term, at: u32, width: u8) bool {
        const x = c.place(other.b);
        const y = c.place(at);
        return x.base == y.base and y.offset -% x.offset >= other.k and x.offset -% y.offset >= width;
    }

    /// An address as a base and a constant, in the form that `plus` makes.
    fn place(c: *const Check, at: u32) struct { base: u32, offset: u64 } {
        const t = c.terms.items[at];
        if (t.tag == .constant) return .{ .base = NONE, .offset = t.k };
        return if (t.tag == .add and t.b == NONE) .{ .base = t.a, .offset = t.k } else .{ .base = at, .offset = 0 };
    }

    /// Stores that are apart have one order, since the processor promises none for them: the first of all orders in
    /// which they can be written, by address. So each new one goes before the first store with a higher address that it
    /// can reach over stores that it is apart from.
    fn store(c: *Check, memory_in: u32, at: u32, v: u32, width: u8) Error!u32 {
        const offset: i64 = @bitCast(c.place(at).offset);
        var before = memory_in;
        var id = memory_in;
        while (c.terms.items[id].tag == .store and c.apart(c.terms.items[id], at, width)) {
            const t = c.terms.items[id];
            id = t.a;
            if (@as(i64, @bitCast(c.place(t.b).offset)) > offset) before = id;
        }
        c.later.clearRetainingCapacity();
        id = memory_in;
        while (id != before) : (id = c.terms.items[id].a) try c.later.append(c.a, id);
        id = try c.term(.{ .tag = .store, .a = before, .b = at, .c = v, .k = width });
        while (c.later.pop()) |after| {
            var t = c.terms.items[after];
            t.a = id;
            id = try c.term(t);
        }
        return id;
    }

    fn load(c: *Check, s: *Side, at: u32, width: u8, spill: bool) Error!u32 {
        // The store of this very word, over stores that are apart from it.
        var top = c.terms.items[s.memory];
        while (top.tag == .store and c.apart(top, at, width)) top = c.terms.items[top.a];
        if (top.tag == .store and top.b == at and top.k == 8 and width == 8) return top.c;
        const v = try c.term(.{ .tag = .load, .a = s.memory, .b = at, .k = width });
        s.loads = try c.term(.{ .tag = .seen_load, .a = s.loads, .b = v, .k = @intFromBool(spill) });
        return v;
    }

    /// The loads of a side in one order, whatever theirs in the code is: the processor does not keep it either. The
    /// term of a load names the memory that it read, so the writes between two loads still count. What needs an order
    /// is an acquire load, and `memory` counts that as a write.
    fn ordered(c: *Check, s: *const Side) Error!u32 {
        c.reads.clearRetainingCapacity();
        var out = s.loads;
        while (c.terms.items[out].tag == .seen_load) {
            const t = c.terms.items[out];
            try c.reads.append(c.a, .{ .load = t.b, .spill = t.k != 0 });
            out = t.a;
        }
        std.mem.sort(Read, c.reads.items, {}, Read.before);
        var last: u32 = NONE;
        for (c.reads.items) |x| {
            // To read a stack vector again is no observation of its own. The term has memory, address and width.
            if (x.spill and x.load == last) continue;
            out = try c.term(.{ .tag = .seen_load, .a = out, .b = x.load });
            last = x.load;
        }
        return out;
    }

    /// The new words' calls take their facts from the old ones, in order.
    fn call(c: *Check, comptime new: bool, p: *Path, s: *Side, pos: u32, used: *u32, callee: u32) Error!void {
        if (!new) {
            if (c.call_at[pos] == NONE or p.n_calls == p.calls.len) return c.fail(.wrong_call);
            p.calls[p.n_calls] = c.call_at[pos];
            p.n_calls += 1;
        } else {
            if (used.* == p.n_calls) return c.fail(.wrong_call);
            used.* += 1;
        }
        const which = p.calls[if (new) used.* - 1 else p.n_calls - 1];
        const facts = c.in.calls[which];
        if (new and c.landing[which] != NONE) {
            const l = c.in.new.landings[c.landing[which]];
            if (l.returns != pos + 1 or
                l.pad != c.in.cuts[c.in.old.landings[c.landing[which]].pad] or
                l.catches != c.in.old.landings[c.landing[which]].catches)
            {
                return c.fail(.wrong_landing);
            }
        }
        var id = try c.term(.{ .tag = .argument, .a = callee, .b = s.memory, .c = s.r[SP] });
        id = try c.term(.{ .tag = .argument, .a = id, .b = try c.ordered(s) });
        var m = facts.reads;
        while (m != 0) : (m &= m - 1) id = try c.term(.{ .tag = .argument, .a = id, .b = s.r[@ctz(m)] });
        s.memory = try c.term(.{ .tag = .after, .a = id, .k = LOCS });
        s.loads = LOADS;
        s.r[FLAGS] = try c.term(.{ .tag = .after, .a = id, .k = FLAGS });
        m = facts.lost;
        while (m != 0) : (m &= m - 1) s.r[@ctz(m)] = try c.term(.{ .tag = .after, .a = id, .k = @ctz(m) });
    }

    // ---- paths ----

    fn walk(c: *Check, p: *Path) Error!void {
        var none: u32 = 0;
        while (true) {
            if (p.steps != 0 and p.side.pos < c.cut.len and c.cut[p.side.pos]) return c.match(p, .cut);
            // A loop without a cut has no end.
            if (p.steps > c.in.old.words.len) return c.fail(.endless);
            p.steps += 1;
            c.path = p;
            switch (try c.step(false, p, &p.side, &none)) {
                .next => {},
                .end => |e| return c.match(p, e),
                .branch => |b| {
                    if (p.n_branches == @bitSizeOf(@TypeOf(p.went))) return c.fail(.endless);
                    if (c.decided(p, b.when)) |yes| {
                        p.turn(yes);
                        if (yes) p.side.pos = b.target;
                    } else {
                        var taken = p.*;
                        taken.turn(true);
                        try Path.learn(c, &taken, b.when);
                        taken.side.pos = b.target;
                        try c.walk(&taken);
                        p.turn(false);
                        try Path.learn(c, p, .{ .term = b.when.term, .is = !b.when.is });
                    }
                },
            }
        }
    }

    /// Runs the old path again with everything known that its branches taught, because a
    /// selection before a branch may ask what only the branch decided. False when the
    /// answers contradict each other: no run takes that path.
    fn settle(c: *Check, p: *Path) Error!bool {
        var none: u32 = 0;
        var before: u32 = 0;
        while (p.n_known != before) {
            before = p.n_known;
            p.side = .{ .r = undefined, .pos = p.from };
            for (&p.side.r, 0..) |*x, r| x.* = @intCast(r);
            p.n_calls = 0;
            var k: u6 = 0;
            for (0..p.steps) |_| switch (try c.step(false, p, &p.side, &none)) {
                .next, .end => {},
                .branch => |b| {
                    const taken = p.went >> k & 1 == 1;
                    k +%= 1;
                    if (c.decided(p, b.when)) |yes| {
                        if (yes != taken) return false;
                    } else try Path.learn(c, p, .{ .term = b.when.term, .is = b.when.is == taken });
                    if (taken) p.side.pos = b.target;
                },
            };
        }
        return true;
    }

    /// Runs the new words along the old path `p` and compares the two ends.
    fn match(c: *Check, p: *Path, end: End) Error!void {
        c.path = p;
        if (!try c.settle(p)) return;
        const start = c.in.cuts[p.from];
        var s = Side{ .r = undefined, .pos = start };
        for (&s.r, 0..) |*x, r| x.* = @intCast(if (c.live[p.from] >> @intCast(r) & 1 == 1) r else r + 100);
        const goal = if (end == .cut) c.in.cuts[p.side.pos] else NONE;
        var used: u32 = 0;
        var steps: u32 = 0;
        while (true) : (steps += 1) {
            c.fault.new = s.pos;
            // An old loop must also advance the new words, or one could end alone.
            if (s.pos == goal and (steps != 0 or p.side.pos > p.from)) {
                // A path ends right after its call, so its pad starts from the same registers.
                var read = c.live[p.side.pos];
                if (p.n_calls != 0 and c.landing[p.calls[0]] != NONE) {
                    read |= c.live[c.in.old.landings[c.landing[p.calls[0]]].pad];
                }
                if (try c.differs(p, &s, read, used)) |kind| {
                    c.fault.kind = kind;
                } else return;
            }
            if (steps > 2 * p.steps + 8) return c.fail(if (c.fault.kind == .none) .endless else c.fault.kind);
            switch (try c.step(true, p, &s, &used)) {
                .next => {},
                .branch => |b| if (c.decided(p, b.when) orelse return c.fail(.wrong_branch)) {
                    s.pos = b.target;
                },
                .end => |e| {
                    if (!std.meta.eql(e, end)) return c.fail(if (c.fault.kind == .none) .wrong_end else c.fault.kind);
                    const read: Mask = if (e == .ret) @as(Mask, c.in.returned) | 1 << SP else 0;
                    return c.fail(try c.differs(p, &s, read, used) orelse return);
                },
            }
        }
    }

    fn differs(c: *Check, p: *const Path, s: *const Side, read: Mask, used: u32) Error!?@FieldType(Fault, "kind") {
        if (used != p.n_calls) return .wrong_call;
        if (s.memory != p.side.memory) return .wrong_memory;
        if (try c.ordered(s) != try c.ordered(&p.side)) return .wrong_loads;
        var m = read;
        while (m != 0) : (m &= m - 1) {
            if (s.r[@ctz(m)] != p.side.r[@ctz(m)]) {
                c.fault.loc = @ctz(m);
                return .wrong_register;
            }
        }
        return null;
    }

    // ---- blocks and liveness of the old words ----

    const Block = struct { first: u32, gen: Mask = 0, kill: Mask = 0, next: [2]u32 = .{ NONE, NONE }, in: Mask = 0 };

    /// The words at which a block of the old words starts, and one more for their end. A path starts at those that have
    /// a place.
    fn leaders(c: *Check) Error![]bool {
        const n: u32 = @intCast(c.in.old.words.len);
        const leader = try c.a.alloc(bool, n + 1);
        @memset(leader, false);
        leader[0] = true;
        var pos: u32 = 0;
        var first: u32 = 0;
        while (pos < n) : (pos += 1) {
            if (pos - first >= path_words and c.divides(pos)) leader[pos] = true;
            if (leader[pos]) first = pos;
            const x = try c.fetch(false, pos);
            if (x.kind == .jump or x.kind == .cond) leader[try c.target(false, x)] = true;
            // Cutting after each call keeps a path short, however many calls a block has.
            if (x.kind == .cond or x.kind == .jump or x.kind == .ret or x.kind == .trap or c.call_at[pos] != NONE) {
                leader[pos + 1] = true;
            }
        }
        for (c.in.old.landings) |l| leader[l.pad] = true;
        return leader;
    }

    /// Whether a long block may be divided before the old word `pos`: it starts a step, and both programs are in one
    /// state.
    fn divides(c: *const Check, pos: u32) bool {
        if (c.notes[0][pos]) |x| if (x == .inside) return false;
        return c.in.cuts[pos] != NONE;
    }

    fn shape(c: *Check) Error!void {
        const n: u32 = @intCast(c.in.old.words.len);
        const leader = try c.leaders();
        c.cut = leader[0..n];
        c.live = try c.a.alloc(Mask, n);
        var blocks: ArrayListUnmanaged(Block) = .empty;
        const block_at = try c.a.alloc(u32, n + 1);
        @memset(block_at, NONE);
        var pos: u32 = 0;
        while (pos < n) {
            block_at[pos] = @intCast(blocks.items.len);
            var b = Block{ .first = pos };
            while (true) {
                const x = try c.fetch(false, pos);
                c.effect(&b, x, pos);
                pos += 1;
                switch (x.kind) {
                    .jump => b.next[0] = @intCast(x.target),
                    .cond => b.next = .{ @intCast(x.target), pos },
                    .ret, .trap => {},
                    else => if (pos < n and !leader[pos]) continue else {
                        b.next[0] = pos;
                        const which = c.call_at[pos - 1];
                        if (which != NONE and c.landing[which] != NONE) {
                            b.next[1] = c.in.old.landings[c.landing[which]].pad;
                        }
                    },
                }
                break;
            }
            try blocks.append(c.a, b);
        }
        var changed = true;
        while (changed) {
            changed = false;
            var k = blocks.items.len;
            while (k > 0) {
                k -= 1;
                const b = &blocks.items[k];
                var out: Mask = 0;
                for (b.next) |t| {
                    if (t < n) {
                        out |= blocks.items[block_at[t]].in;
                    }
                }
                const in = b.gen | (out & ~b.kill) | 1 << SP;
                changed = changed or in != b.in;
                b.in = in;
            }
        }
        for (blocks.items) |b| c.live[b.first] = b.in;
        // What follows a return or a jump is code only when something enters it.
        for (c.cut, c.in.cuts[0..n]) |*x, to| {
            if (x.* and to != NONE and to >= c.in.new.words.len) return c.fail(.bad_cut);
            x.* = x.* and to != NONE;
        }
        if (!c.cut[0]) return c.fail(.bad_cut);
        for (c.in.old.landings) |l| if (!c.cut[l.pad]) return c.fail(.bad_cut);
    }

    fn effect(c: *const Check, b: *Block, x: Step, pos: u32) void {
        var reads: Mask = 0;
        var writes: Mask = bit(x.rd) | bit(x.rd2);
        for ([_]u8{ x.a, x.b, x.c, x.base, x.index }) |r| reads |= bit(r);
        if (x.kind == .insert) reads |= bit(x.rd);
        if (x.kind == .sp_set) writes |= 1 << SP;
        if (x.flags_in) reads |= 1 << FLAGS;
        if (x.flags_out) writes |= 1 << FLAGS;
        if (x.kind == .ret) reads |= c.in.returned;
        if (c.call_at[pos] != NONE) {
            const facts = c.in.calls[c.call_at[pos]];
            reads |= facts.reads;
            writes |= @as(Mask, facts.lost) | 1 << FLAGS;
        }
        if (c.notes[0][pos]) |n| {
            if (n == .address) {
                writes |= bit(n.address.rd);
                if (n.address.kind == thread_kind) writes |= @as(Mask, thread_lost) | 1 << FLAGS;
            }
        }
        b.gen |= reads & ~b.kill;
        b.kill |= writes;
    }

    fn bit(r: u8) Mask {
        return switch (r) {
            check.SP => 1 << SP,
            check.ZERO, check.NO => 0,
            else => @as(Mask, 1) << @intCast(r),
        };
    }
};

fn gpr(n: u32) u8 {
    const r: u8 = @intCast(n & 31);
    return if (r == 31) check.ZERO else r;
}

test "conditions after a sum and a difference are those of the numbers" {
    const t = std.testing;
    const less_of = 7;
    const words = [_]u64{ 0, 1, 5, 13, 1 << 63, (1 << 63) - 1, math.maxInt(u64) };
    for (words) |x| {
        for (words) |y| {
            const a: i64 = @bitCast(x);
            const b: i64 = @bitCast(y);
            // What is said without the words of a word less itself, and of the carry of a sum with 0.
            for (0..less_of) |pair| {
                try t.expectEqual(Check.holds(true, 0, 0, @intCast(pair)), Check.holds(true, x, x, @intCast(pair)));
            }
            try t.expect(!Check.holds(false, x, 0, 1) and !Check.holds(false, 0, x, 1));
            const less = [less_of]bool{
                x == y,                         x >= y, x -% y >> 63 != 0,
                @subWithOverflow(a, b)[1] != 0, x > y,  a >= b,
                a > b,
            };
            for (less, 0..) |want, pair| try t.expectEqual(want, Check.holds(true, x, y, @intCast(pair)));
            try t.expectEqual(@addWithOverflow(x, y)[1] != 0, Check.holds(false, x, y, 1));
            try t.expectEqual(@addWithOverflow(a, b)[1] != 0, Check.holds(false, x, y, 3));
        }
    }
}
