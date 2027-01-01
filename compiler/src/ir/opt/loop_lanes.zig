//! Runs a loop in groups of turns, each group in the lanes of vectors. It asks `loop_form.zig` what a turn does, and
//! knows no loop by its looks.
//!
//! The old loop stays as it was, and only it leaves. Groups go before it. Each does the work of `n` turns at once, and
//! the old loop goes on from the turn that no group did. There is always one, since a group is only begun when `n` more
//! turns go on for certain.
//!
//! Why the program does the same:
//! - A turn goes on when every question that leaves the loop says so. A question about counters says it for so many
//!   turns from the first, and `Draft.limit` computes a number that is never too large. A question about a sum that
//!   must stay in its bits is asked of the sum before the group, see `smallEnd`: if that is far enough below the end,
//!   then no order of adding what the turns bring can reach it, so none of them would have left, see `Draft.sound`. A
//!   panic comes from the old loop, in the turn that it belongs to, after everything that was written before.
//! - So every turn of a group happens, and what it reads may be read. Nothing is read ahead.
//! - A group reads all, then writes all, each write in the order of the turns. That is the same as turn by turn if no
//!   turn reads or writes again what an earlier one of the group wrote. `Draft.apart` proves it from the distance of
//!   the two addresses, or asks about the distance once before the loop.
//! - What a turn leaves for the next is a counter, or a sum of words, which any order gives.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const loop_form = @import("loop_form.zig");
const cost = @import("cost.zig");
const bit_count = @import("bit_count.zig");
const Form = loop_form.Form;
const Reader = loop_form.Reader;
const Access = loop_form.Access;
const Sum = loop_form.Sum;
const V = ssa.VectorOp;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const runs = @import("../passes.zig").runs;
const ArrayList = std.ArrayList;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const assert = std.debug.assert;
const math = std.math;
const testing = std.testing;
const mem = std.mem;
const full = math.maxInt(u64);
const sign = @as(u64, 1) << 63;

/// Below it a sum and all that a group adds stay in so many bits, with or without a sign.
fn smallEnd(width: u32) u64 {
    // No group can keep two spare bits in a one-bit sum.
    if (width < 2) return 0;
    return @as(u64, 1) << @intCast(width - 2);
}

/// More sums of vectors than this at once do not make a loop faster.
const most_at_once = 4;

/// A fault for the tests to find.
pub const Plant = enum { nothing, limit, apart, sum, small, width, order, narrow, vectors };
pub var planted: Plant = .nothing;

fn plant(comptime which: Plant) bool {
    return @import("builtin").is_test and planted == which;
}

pub const Error = A.Error || error{
    /// This loop stays as it is.
    No,
};

/// Why a loop stays as it is.
pub const Why = enum {
    /// It has forks, vectors or more than one way back.
    shape,
    no_memory_or_exit,
    few_turns,
    /// What it carries from turn to turn is no plain sum.
    carried,
    /// It asks for more than the number of its turns, or in a way that is not read here.
    exit,
    /// Its bytes are not one element for each turn.
    access,
    stride,
    /// The number of its turns is not known in front of it.
    count,
    /// Something in front of the groups would need a value of a turn.
    in_the_turn,
    overlap,
    counter,
    type,
    no_such_lanes,
    shift,
    operation,
};

/// The reason of the last `error.No`, for `lab --loops`.
threadlocal var refused: Why = .shape;

pub fn keep(why: Why) error{No} {
    refused = why;
    return error.No;
}

/// Cheap, and wrong only when it says yes.
pub fn candidate(f: *const F) bool {
    if (f.attrs.cold or f.blocks.items.len < 2 or f.insts.len > cost.flow_insts or f.phi_incomings.items.len < 2) {
        return false;
    }
    // Every loop has an edge to a block that stands above it, or behind one that the layout has moved.
    for (f.insts.items(.op)) |op| if (op.accessWidth() != 0) return true;
    return false;
}

/// The code is for a CPU with vector registers.
pub fn run(a: A, f: *F, scratch: A) !bool {
    return runWithFacts(a, f, &.{}, scratch);
}

pub fn runWithFacts(a: A, f: *F, callees: ssa.CalleeFacts, scratch: A) !bool {
    if (!candidate(f)) return false;
    const result = try arrange(a, f, callees, scratch, runs(.temporary));
    // A stack address may have changed. Read the remaining loops afresh
    // before relying on any previously distinct addresses being apart.
    if (result == .moved) _ = try arrange(a, f, callees, scratch, false);
    return result != .same;
}

const Result = enum { same, moved, grouped };

fn arrange(a: A, f: *F, callees: ssa.CalleeFacts, scratch: A, move: bool) !Result {
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const s = arena.allocator();
    // What the values are is asked last, as it costs the most.
    const r = try Reader.look(s, f, callees) orelse return .same;
    const heads = try r.heads();
    var learned = false;
    var drafts: ArrayList(*Draft) = .empty;
    var words: ArrayList(Word) = .empty;
    const Fields = @import("field_pairs.zig").Draft;
    var fields: ArrayList(Fields) = .empty;
    const Move = @import("temporary.zig").Move;
    var moves: ArrayList(Move) = .empty;
    var searched: usize = 0;
    for (heads) |head| {
        if (!r.plain(head)) {
            if (runs(.loop_lanes)) {
                if (try Word.repeated(s, r, head)) |p| try words.append(s, p);
            }
            continue;
        }
        if (!learned) {
            _ = try r.know();
            learned = true;
        }
        const form = try s.create(Form);
        form.* = try r.form(head);
        if (move and moves.items.len < cost.stack_moves) {
            if (Move.whole(f, form)) |item| try moves.append(s, item);
        }
        const d = draftWith(s, r, form, &searched) catch |err| switch (err) {
            error.No => {
                if (runs(.loop_lanes)) {
                    if (try Fields.choose(s, f, form)) |pairs| {
                        try fields.append(s, pairs);
                    } else if (try Word.repeated(s, r, head) orelse Word.product(f, form)) |p| try words.append(s, p);
                }
                continue;
            },
            error.OutOfMemory => return error.OutOfMemory,
        };
        try drafts.append(s, d);
    }
    // Only now, as each draft was written about the function as it is.
    if (moves.items.len != 0 and try Move.apply(s, f, r, moves.items)) {
        try cfg.rebuildPreds(a, f);
        return .moved;
    }
    for (drafts.items) |d| try d.commit(a, f);
    if (drafts.items.len != 0) try cfg.rebuildPreds(a, f);
    if (words.items.len != 0 or fields.items.len != 0) {
        var plan = Rewrite{ .a = s, .base = f.insts.len };
        for (words.items) |p| try p.carry(a, f, &plan);
        for (fields.items) |p| try p.carry(a, f, &plan);
        _ = try plan.commit(a, f);
    }
    return if (drafts.items.len != 0 or words.items.len != 0 or fields.items.len != 0) .grouped else .same;
}

const Rewrite = @import("rewrite.zig");

/// A scalar loop can carry one more word instead of recomputing it.
const Word = struct {
    head: Block,
    entry: Block,
    latch: Block,
    value: Id,
    first: u64,
    next: union(enum) { step: u64, computed: Id },

    /// The form proved that the value on turn k is first + k * step, modulo the word size.
    fn product(f: *const F, form: *const Form) ?Word {
        if (form.refused != null) return null;
        const head = form.head;
        const preds = f.predsOf(head);
        if (preds.len != 2) return null;
        const first = form.has(preds[0]);
        if (first == form.has(preds[1])) return null;
        const entry = preds[@intFromBool(first)];
        const latch = preds[@intFromBool(!first)];
        // Spend at most one extra register. A left shift subtracted from its input can fold
        // into a single instruction, but a shifted input minus another word cannot.
        const info = f.blocks.items[latch];
        var v = info.inst_start + 1;
        while (v < info.inst_end - 1) : (v += 1) {
            const x = f.insts.get(v);
            if (x.ty != .u64 or
                x.op != .sub or
                x.lhs <= info.inst_start or
                x.lhs >= v or
                f.insts.items(.op)[x.lhs] != .shl)
            {
                continue;
            }
            const sum = form.sums.get(v) orelse continue;
            if (sum.len != 0 or sum.turn.by != null or sum.turn.at == 0 or sum.turn.at > math.maxInt(u12)) continue;
            return .{
                .head = head,
                .entry = entry,
                .latch = latch,
                .value = v,
                .first = sum.at,
                .next = .{ .step = sum.turn.at },
            };
        }
        return null;
    }

    const Turn = struct {
        initial: u64,
        following: Id,
        depth: u32 = 0,

        fn get(f: *const F, known: AutoHashMapUnmanaged(Id, Turn), id: Id) ?Turn {
            const x = f.insts.get(id);
            if (x.op == .const_u64 and x.ty == .u64) return .{ .initial = x.constVal(), .following = id };
            return known.get(id);
        }
    };

    /// An expression of the values on the back edge equals the expression
    /// of the header phis on the next turn. Both must run on every way back.
    /// No memory read moves, even when another path makes a call.
    fn repeated(s: A, reader: *const Reader, head: Block) !?Word {
        const Key = struct { op: ssa.Op, l: Id, r: Id };
        const f = reader.f;
        const preds = f.predsOf(head);
        if (preds.len != 2) return null;
        const back = reader.tree.dominates(head, preds[0]);
        if (back == reader.tree.dominates(head, preds[1])) return null;
        const entry = preds[@intFromBool(back)];
        const latch = preds[@intFromBool(!back)];
        var codes: AutoHashMapUnmanaged(Key, Id) = .empty;
        var known: AutoHashMapUnmanaged(Id, Turn) = .empty;
        var i = f.blocks.items[head].inst_start + 1;
        while (f.insts.items(.op)[i] == .phi) : (i += 1) {
            const x = f.insts.get(i);
            if (x.ty != .u64) continue;
            const args = f.phiArgsOf(i);
            const k = @intFromBool(args[0].block != entry);
            const init = f.insts.get(args[k].value);
            if (init.op != .const_u64) continue;
            assert(args[1 - k].block == latch);
            try known.putNoClobber(s, i, .{ .initial = init.constVal(), .following = args[1 - k].value });
        }
        if (known.count() == 0) return null;
        var best: ?Word = null;
        // Pay for a carried word only for a chain of at least three operations.
        var depth: u32 = 2;
        var b = head;
        while (b != NONE) : (b = if (b == head) reader.nodes[head].first else reader.nodes[b].next) {
            if (b != head and reader.nodes[b].header) return null;
            if (!reader.tree.dominates(b, latch)) continue;
            const block = f.blocks.items[b];
            const start = block.inst_start + 1;
            i = start;
            while (i < block.inst_end) : (i += 1) {
                const x = f.insts.get(i);
                if (x.ty != .u64) continue;
                switch (x.op) {
                    .add, .sub, .mul, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .ror => try codes.put(
                        s,
                        .{ .op = x.op, .l = x.lhs, .r = x.rhs },
                        i,
                    ),
                    else => {},
                }
            }
            i = start;
            while (i < block.inst_end) : (i += 1) {
                const x = f.insts.get(i);
                if (x.ty != .u64 or x.op.operands() != .pair) continue;
                const l = Turn.get(f, known, x.lhs) orelse continue;
                const r = Turn.get(f, known, x.rhs) orelse continue;
                const next = codes.get(.{ .op = x.op, .l = l.following, .r = r.following }) orelse continue;
                if (next == i) continue;
                const initial = ssa.meaning.binary(x.op, l.initial, r.initial).?;
                const length = 1 + @max(l.depth, r.depth);
                try known.putNoClobber(s, i, .{ .initial = initial, .following = next, .depth = length });
                if (length <= depth) continue;
                depth = length;
                best = .{
                    .head = head,
                    .entry = entry,
                    .latch = latch,
                    .value = i,
                    .first = initial,
                    .next = .{ .computed = next },
                };
            }
        }
        return best;
    }

    fn carry(p: Word, a: A, f: *F, plan: *Rewrite) !void {
        const initial = try plan.emit(ssa.Inst.makeConst(.u64, p.first));
        try plan.stage(f.blocks.items[p.entry].inst_end - 1, .insert);
        const start: u32 = @intCast(f.phi_incomings.items.len);
        const current = try plan.emit(.{ .op = .phi, .ty = .u64, .lhs = start, .rhs = 2, .aux = p.head });
        try plan.stage(f.blocks.items[p.head].inst_start + 1, .insert);
        try plan.replace(p.value, current);
        // Advance after this turn has used the word, so the next one can reuse its register.
        const next = switch (p.next) {
            .computed => |id| id,
            .step => |step| advance: {
                const delta = try plan.emit(ssa.Inst.makeConst(.u64, step));
                const next = try plan.emit(.{ .op = .add, .ty = .u64, .lhs = current, .rhs = delta });
                try plan.stage(f.blocks.items[p.latch].inst_end - 1, .insert);
                break :advance next;
            },
        };
        try f.phi_incomings.append(a, .{ .block = p.entry, .value = initial });
        try f.phi_incomings.append(a, .{ .block = p.latch, .value = next });
    }
};

/// Lanes for all that the turns do, or a search for the turn that leaves.
fn draft(a: A, r: *Reader, form: *const Form) Error!*Draft {
    var searched: usize = 0;
    return draftWith(a, r, form, &searched);
}

fn draftWith(a: A, r: *Reader, form: *const Form, searched: *usize) Error!*Draft {
    if (runs(.loop_lanes)) if (Draft.write(a, r, form)) |d| return d else |err| if (err != error.No) return err;
    if (!runs(.loop_search) or searched.* >= cost.searched_loops) return error.No;
    for (form.exits) |e| {
        if (e.asks.data) {
            const d = try @import("loop_search.zig").write(a, r, form);
            searched.* += 1;
            return d;
        }
    }
    return error.No;
}

/// Null if the loop gets lanes.
pub fn refusal(a: A, r: *Reader, form: *const Form) !?Why {
    _ = draft(a, r, form) catch |err| switch (err) {
        error.No => return refused,
        error.OutOfMemory => return error.OutOfMemory,
    };
    return null;
}

/// What a reduction over the turns updates in one.
const Growth = struct {
    phi: Id,
    kind: loop_form.Carried.Kind = .add,
    /// Lane width in bits for non-add vector reductions (`8`, `16`, `32`, `64`).
    width: u32 = 64,
    /// Known before the loop, and the same in each turn.
    fixed: Sum,
    /// What a turn computes, and how often it counts.
    terms: []const loop_form.Part,
    /// No turn adds more.
    most: u128,
    /// A question about the sum looks at so many of its lowest bits. Zero without a question.
    asked: u32 = 0,
    /// So many vectors hold what the groups have accumulated. Zero where each group updates the scalar sum directly.
    vectors: u32 = 0,

    fn bound(g: Growth, turns: u32) u128 {
        // Saturate both operations. A bound above a word makes largest decline the proof.
        return smallEnd(if (g.asked == 0) 64 else g.asked) +| (g.most *| turns);
    }
};

test "the upper bound for a lane sum stays conservative beyond a word" {
    var g: Growth = .{ .phi = 0, .fixed = .constant(0), .terms = &.{}, .most = 3 };
    try testing.expectEqual(@as(u128, smallEnd(64)) + 12, g.bound(4));
    g.most = math.maxInt(u128) / 2;
    try testing.expectEqual(math.maxInt(u128), g.bound(2));
    try testing.expectEqual(math.maxInt(u128), g.bound(4));
    g.asked = 1;
    try testing.expectEqual(0, smallEnd(g.asked));
}

/// The new blocks, before they are a part of the function. An id from `base` on is an instruction of the draft.
pub const Draft = struct {
    a: A,
    r: *Reader,
    f: *const F,
    form: *const Form,
    base: Id,
    /// The number of the first new block.
    start_block: Block,
    insts: ArrayList(struct { block: u32, x: ssa.Inst }) = .empty,
    call_args: ArrayList(Id) = .empty,
    blocks: u32 = 0,
    /// The block that instructions go to.
    now: u32 = 0,
    phis: ArrayList(struct { id: Id, from: ArrayList(ssa.PhiIncoming) }) = .empty,

    growths: []Growth = &.{},
    /// Of each phi of the head, what it is before the first turn, in the order of the block.
    starts: ArrayList(struct { phi: Id, value: Id }) = .empty,
    /// Its instructions are the same in each group. A loop of a few turns never gets there.
    ready: u32 = 0,
    /// The least width of a lane, in bits: so many lanes of it fill a register that all wider ones fill several.
    least: u32 = 0,
    /// The largest number of turns in a group.
    most: u32 = 0,
    /// All accesses go down by their width in each turn, so the last turn of a group is in the first lane.
    down: bool = false,
    /// From where the old loop is entered, and with what for each of `starts`.
    ways: ArrayList(struct { from: u32, values: []const Id }) = .empty,
    /// Vectors that are the same in every group.
    still: AutoHashMapUnmanaged(struct { u64, u64 }, Id) = .empty,
    /// Bitmask of indices in `form.accesses` whose reads were emitted by `Group.load`.
    emitted_reads: u64 = 0,

    pub fn init(a: A, r: *Reader, form: *const Form) !*Draft {
        const d = try a.create(Draft);
        d.* = .{
            .a = a,
            .r = r,
            .f = r.f,
            .form = form,
            .base = @intCast(r.f.insts.len),
            .start_block = @intCast(r.f.blocks.items.len),
        };
        return d;
    }

    fn write(a: A, r: *Reader, form: *const Form) Error!*Draft {
        if (form.refused != null or form.vectors or form.forks != 0 or form.steady != 0) return keep(.shape);
        if (form.exits.len == 0 or form.accesses.len == 0) return keep(.no_memory_or_exit);
        return writeMode(a, r, form, true);
    }

    fn writeMode(a: A, r: *Reader, form: *const Form, allow_bottom: bool) Error!*Draft {
        const d = try init(a, r, form);
        try d.gather();
        const enter = d.block();
        d.now = enter;
        try d.begin();
        var turns = try d.limit();
        const bottom = if (allow_bottom) d.bottomExit() else null;
        if (bottom != null) {
            // A single-exit bottom-tested loop always executes its body before testing the
            // exit condition, so `stays` turns that stay guarantee at least `stays + 1` body turns.
            const plus1 = try d.binary(.add, turns, try d.word(1));
            turns = if (d.maxTurns(turns) < full)
                plus1
            else
                try d.select(try d.binary(.cmp_ult, turns, try d.word(full)), plus1, turns);
        }
        // A loop of a few turns has nothing to win.
        if (d.constant(turns)) |n| if (n < 2 * d.lanes()) return keep(.few_turns);
        d.ready = d.block();
        try d.branch(try d.binary(.cmp_ult, turns, try d.word(d.lanes())), form.head, d.number(d.ready));
        d.now = d.ready;
        for (form.accesses, 0..) |*x, i| {
            if (x.write) {
                for (form.accesses, 0..) |*o, k| {
                    if (o.write and k < i) continue;
                    const clear = try d.apart(x, o, i, k, turns) orelse continue;
                    turns = try d.select(clear, turns, try d.word(0));
                }
            }
        }
        try d.groups(turns, bottom);
        if (bottom != null) {
            // Every read access in the original loop must have been lowered by `Group.load`;
            // otherwise an algebraically canceled load (e.g. `x - x`) would skip all scalar turns.
            var want_reads: u64 = 0;
            for (form.accesses, 0..) |*x, i| {
                if (!x.write) want_reads |= @as(u64, 1) << @intCast(i);
            }
            if ((d.emitted_reads & want_reads) != want_reads) return writeMode(a, r, form, false);
        }
        return d;
    }

    fn lanes(d: *const Draft) u32 {
        return 128 / d.least;
    }

    // What the loop has to be

    fn gather(d: *Draft) Error!void {
        const form = d.form;
        const f = d.f;
        const inner = d.latch() orelse return keep(.shape);
        // Trapping integer divisions are not lowered into lanes; refuse them even when unused so vector
        // writes cannot run ahead of a division trap.
        for (form.blocks) |b| {
            const info = f.blocks.items[b];
            for (info.inst_start + 1..info.inst_end - 1) |ii| {
                switch (f.insts.items(.op)[ii]) {
                    .udiv, .sdiv, .urem => return keep(.operation),
                    else => {},
                }
            }
        }
        var growths: ArrayList(Growth) = .empty;
        for (form.carried) |c| {
            if (c.running or c.sometimes or d.f.insts.items(.ty)[c.phi] != .u64) {
                return keep(.carried);
            }
            const next = for (f.phiArgsOf(c.phi)) |arg| {
                if (arg.block == inner) break arg.value;
            } else return keep(.carried);
            const g = switch (c.kind) {
                .add => try d.growth(c.phi, next),
                .bit_xor, .bit_or, .bit_and => try d.bitwiseGrowth(c.phi, c.kind, next),
                .least, .most => try d.extremeGrowth(c.phi, c.kind, next),
                else => return keep(.carried),
            };
            try growths.append(d.a, g);
        }
        d.growths = growths.items;
        for (form.exits) |e| {
            if (e.asks.onlyCount()) continue;
            if (e.asks.data or !d.sound(e)) return keep(.exit);
        }
        // The narrowest thing that is read, written or added.
        var least: u32 = 64;
        var step: i64 = 0;
        for (form.accesses) |*x| {
            if (x.width > 8) return keep(.access);
            if (x.write and (x.how != .steps or !x.always)) return keep(.access);
            if (x.how == .fixed) continue;
            if (x.how != .steps) return keep(.access);
            const by = @divTrunc(x.stride(), x.width);
            if (@abs(by) != 1 or @rem(x.stride(), x.width) != 0 or step != 0 and by != step) return keep(.stride);
            step = by;
            least = @min(least, 8 * @as(u32, x.width));
        }
        if (step == 0) return keep(.stride);
        d.down = step < 0;
        d.least = least;
        // The widest lanes decide how many registers a group of the larger kind takes.
        var wide: u32 = least;
        for (form.accesses) |*x| wide = @max(wide, 8 * @as(u32, x.width));
        for (d.growths) |g| {
            for (g.terms) |t| {
                wide = @max(wide, if (d.ones(t.value)) |c| c.width else d.bits(t.value));
            }
        }
        const parts: u32 = if (wide == least) 4 else if (wide == 2 * least) 2 else 1;
        d.most = d.lanes() * parts;
        for (d.growths) |*g| {
            if (g.kind != .add) {
                if (g.asked != 0) return keep(.exit);
                var w: u32 = d.least;
                for (g.terms) |t| w = @max(w, d.bits(t.value));
                if ((g.kind == .least or g.kind == .most) and w > 32) return keep(.no_such_lanes);
                g.width = w;
                const cap: u32 = if (g.kind == .least or g.kind == .most) 2 else most_at_once;
                g.vectors = @min(cap, d.most * w / 128);
                continue;
            }
            const small = smallEnd(if (g.asked == 0) 64 else g.asked);
            if (g.asked != 0 and g.most *| d.most >= small) return keep(.exit);
            // A sum that nobody asks about is added up behind the groups.
            if (g.asked != 0 or
                g.terms.len != 1 or
                d.ones(g.terms[0].value) != null or
                d.bits(g.terms[0].value) != 64)
            {
                continue;
            }
            g.vectors = @min(most_at_once, d.most / 2);
        }
        // When the loaded words go straight into a reduction there are no other vectors
        // to keep live. Reuse the accumulators for four loads each before the next
        // test of the counter. The tail still uses one register at a time.
        if (d.growths.len == 1 and form.accesses.len == 1) {
            const g = d.growths[0];
            if (g.vectors != 0 and g.terms.len == 1 and g.terms[0].value == form.accesses[0].inst) {
                assert(g.asked == 0);
                if (g.kind == .add) {
                    assert(d.least == 64);
                    d.most = d.lanes() * g.vectors * 4;
                } else if (g.kind == .bit_xor or g.kind == .bit_or or g.kind == .bit_and) {
                    assert(g.width == d.least);
                    d.most = d.lanes() * g.vectors * 4;
                }
            }
        }
    }

    /// The one block that goes back to the head.
    pub fn latch(d: *const Draft) ?Block {
        var found: ?Block = null;
        for (d.f.predsOf(d.form.head)) |p| {
            if (d.form.has(p)) {
                if (found != null) return null;
                found = p;
            }
        }
        return found;
    }

    fn growth(d: *Draft, sum: Id, next: Id) Error!Growth {
        const s = d.form.sums.get(next) orelse return keep(.carried);
        if (!s.turn.none()) return keep(.carried);
        var g: Growth = .{ .phi = sum, .fixed = .constant(s.at), .terms = &.{}, .most = s.at };
        var terms: ArrayList(loop_form.Part) = .empty;
        var own = false;
        for (s.list()) |p| {
            if (p.value == sum) {
                if (p.times != 1) return keep(.carried);
                own = true;
                continue;
            }
            g.most +|= @as(u128, p.times) *| d.r.store.settled[p.value].umax;
            if (d.form.fixed(d.r, p.value)) {
                g.fixed = g.fixed.plus(.of(p.value), p.times) orelse return keep(.carried);
            } else {
                if (!d.word_(p.value)) return keep(.carried);
                try terms.append(d.a, p);
            }
        }
        if (!own) return keep(.carried);
        g.terms = terms.items;
        return g;
    }

    fn usesPhi(d: *const Draft, phi_id: Id, v: Id, left: u8) bool {
        if (v == phi_id) return true;
        if (v >= d.f.insts.len or !d.form.has(d.r.store.home[v])) return false;
        if (left == 0) return true;
        const x = d.f.insts.get(v);
        if (x.op == .phi) return false;
        var it = d.f.operands(v);
        while (it.next()) |use| {
            if (d.usesPhi(phi_id, use.value, left - 1)) return true;
        }
        return false;
    }

    fn peelWord(d: *const Draft, raw: Id) Id {
        var v = raw;
        for (0..8) |_| {
            if (v >= d.f.insts.len) break;
            const x = d.f.insts.get(v);
            if (x.op == .copy or (x.op == .reinterpret and d.word_(x.lhs))) {
                v = x.lhs;
                continue;
            }
            break;
        }
        return v;
    }

    fn bitwiseGrowth(d: *Draft, phi_id: Id, kind: loop_form.Carried.Kind, next: Id) Error!Growth {
        const want: ssa.Op = switch (kind) {
            .bit_xor => .bit_xor,
            .bit_or => .bit_or,
            .bit_and => .bit_and,
            else => unreachable,
        };
        var terms: ArrayList(loop_form.Part) = .empty;
        var cur = d.peelWord(next);
        var hops: u8 = 0;
        while (cur != phi_id) : (hops += 1) {
            if (hops >= 6 or !d.form.has(d.r.store.home[cur])) return keep(.carried);
            const x = d.f.insts.get(cur);
            if (x.op != want or x.ty != .u64) return keep(.carried);
            const l_uses = d.usesPhi(phi_id, x.lhs, 16);
            const r_uses = d.usesPhi(phi_id, x.rhs, 16);
            if (l_uses == r_uses) return keep(.carried);
            const term = if (l_uses) x.rhs else x.lhs;
            if (!d.word_(term)) return keep(.carried);
            try terms.append(d.a, .{ .value = term, .times = 1 });
            cur = d.peelWord(if (l_uses) x.lhs else x.rhs);
        }
        if (terms.items.len == 0) return keep(.carried);
        return .{ .phi = phi_id, .kind = kind, .fixed = .constant(0), .terms = terms.items, .most = 0 };
    }

    fn extremeGrowth(d: *Draft, phi_id: Id, kind: loop_form.Carried.Kind, next: Id) Error!Growth {
        const cur = d.peelWord(next);
        if (!d.form.has(d.r.store.home[cur])) return keep(.carried);
        const sel = d.f.insts.get(cur);
        if (sel.op != .select or sel.ty != .u64) return keep(.carried);
        if (sel.rhs != phi_id and sel.aux != phi_id) return keep(.carried);
        const other = if (sel.rhs == phi_id) sel.aux else sel.rhs;
        if (other == phi_id or !d.word_(other) or d.usesPhi(phi_id, other, 16)) return keep(.carried);
        const cmp = d.f.insts.get(sel.lhs);
        if (cmp.op != .cmp_ult and cmp.op != .cmp_ule) return keep(.carried);
        const matches = if (kind == .least)
            cmp.lhs == sel.rhs and cmp.rhs == sel.aux
        else
            cmp.lhs == sel.aux and cmp.rhs == sel.rhs;
        if (!matches) return keep(.carried);
        const terms = try d.a.dupe(loop_form.Part, &.{.{ .value = other, .times = 1 }});
        return .{ .phi = phi_id, .kind = kind, .fixed = .constant(0), .terms = terms, .most = 0 };
    }

    /// Whether the answer is that the loop goes on, as long as each sum is below its `smallEnd` when a group begins and
    /// grows as `most` says.
    fn sound(d: *Draft, e: loop_form.Exit) bool {
        const x = d.f.insts.get(e.cond);
        if (d.r.store.overflow(x)) |t| {
            if (t.of.op != .add or t.truth == e.stays) return false;
            const left = d.exact(t.of.a, 4) orelse return false;
            const right = d.exact(t.of.b, 4) orelse return false;
            return d.largest(left).? + d.largest(right).? < sign;
        }
        if (!x.op.isCompare()) return false;
        const l = d.exact(x.lhs, 4) orelse return false;
        const r = d.exact(x.rhs, 4) orelse return false;
        if ((x.op == .cmp_lt or x.op == .cmp_le) and @max(d.largest(l).?, d.largest(r).?) >= sign) return false;
        // Both are what they say, so their difference tells which one is less.
        const apart_ = l.plus(r, full) orelse return false;
        var low: i256 = @as(i64, @bitCast(apart_.at));
        var high = low;
        for (apart_.list()) |p| {
            const all = @as(i256, @as(i64, @bitCast(p.times))) * d.highest(p.value);
            if (all < 0) low += all else high += all;
        }
        const truth = switch (x.op) {
            .cmp_ult, .cmp_lt => if (high < 0) true else if (low >= 0) false else return false,
            .cmp_ule, .cmp_le => if (high <= 0) true else if (low > 0) false else return false,
            .cmp_eq => if (low > 0 or high < 0) false else return false,
            .cmp_ne => if (low > 0 or high < 0) true else return false,
            else => return false,
        };
        return truth == e.stays;
    }

    /// The word as a sum of numbers that are not negative, and that no addition has made too large for it. A sum over
    /// the turns stands for its lowest `asked` bits. Null where that is not known.
    fn exact(d: *Draft, v: Id, left: u8) ?Sum {
        const s = d.sumOf(v);
        if (left == 0 or !s.turn.none()) return null;
        const x = d.f.insts.get(v);
        if (x.op == .bit_and and d.form.has(d.r.store.home[v]) and s.len == 1 and s.list()[0].value == v) masked: {
            const mask = d.r.store.settled[x.rhs].single() orelse break :masked;
            if (mask == 0 or mask & (mask +% 1) != 0) break :masked;
            const inner = d.expanded(d.sumOf(x.lhs), @as(u32, 64) - @clz(mask), left) orelse break :masked;
            // The mask takes nothing away but what stood above all along.
            return if ((d.largest(inner) orelse return null) <= mask) inner else null;
        }
        const all = d.expanded(s, 64, left) orelse return null;
        return if (d.largest(all) == null) null else all;
    }

    fn expanded(d: *Draft, s: Sum, width: u32, left: u8) ?Sum {
        if (!s.turn.none()) return null;
        var all: Sum = .constant(s.at);
        next: for (s.list()) |p| {
            for (d.growths) |*g| {
                if (g.phi == p.value and g.kind == .add) {
                    // One question for all that ask.
                    if (g.asked != 0 and g.asked != width) return null;
                    g.asked = width;
                    all = all.plus(.of(p.value), p.times) orelse return null;
                    continue :next;
                }
            }
            const own = d.f.insts.items(.op)[p.value] == .bit_and and d.form.has(d.r.store.home[p.value]);
            const part = if (own) d.exact(p.value, left - 1) orelse Sum.of(p.value) else Sum.of(p.value);
            all = all.plus(part, p.times) orelse return null;
        }
        return all;
    }

    /// No turn of a group makes the value larger.
    fn highest(d: *const Draft, v: Id) u128 {
        for (d.growths) |g| if (g.phi == v) return g.bound(d.widest());
        return d.r.store.settled[v].umax;
    }

    /// The largest number that the sum can be. Null if no word may hold it.
    fn largest(d: *const Draft, s: Sum) ?u128 {
        var all: u128 = s.at;
        for (s.list()) |p| all +|= @as(u128, p.times) *| d.highest(p.value);
        return if (all <= full) all else null;
    }

    /// No group has more turns.
    fn widest(d: *const Draft) u32 {
        var least: u32 = 64;
        for (d.form.accesses) |*x| least = @min(least, 8 * @as(u32, x.width));
        return 4 * 128 / least;
    }

    fn checked(d: *const Draft) bool {
        for (d.growths) |g| if (g.asked != 0) return true;
        return false;
    }

    /// Counts the ones of a word in lanes of `width`, or those of its lower half.
    const Ones = struct { word: Id, width: u32, half: bool };

    fn ones(d: *const Draft, v: Id) ?Ones {
        if (d.f.insts.items(.op)[v] != .lsr) return null;
        const c = bit_count.init(d.f).count(v) orelse return null;
        if (c.kind != .ones) return null;
        // Above the bits that a word can have there is nothing to count.
        const own = d.bits(c.src);
        return .{
            .word = c.src,
            .width = if (c.wide) own else @max(d.least, @min(own, 32)),
            .half = !c.wide and own == 64,
        };
    }

    // Writing

    pub fn block(d: *Draft) u32 {
        d.blocks += 1;
        return d.blocks - 1;
    }

    pub fn number(d: *const Draft, b: u32) Block {
        return d.start_block + b;
    }

    pub fn put(d: *Draft, x: ssa.Inst) Error!Id {
        try d.insts.append(d.a, .{ .block = d.now, .x = x });
        return d.base + @as(Id, @intCast(d.insts.items.len - 1));
    }

    pub fn putArgs(d: *Draft, x: ssa.Inst, args: []const Id) Error!Id {
        assert(x.op.operands() == .arguments);
        var copy = x;
        copy.lhs = @intCast(d.call_args.items.len);
        copy.rhs = @intCast(args.len);
        try d.call_args.appendSlice(d.a, args);
        return d.put(copy);
    }

    pub fn inst(d: *const Draft, v: Id) ssa.Inst {
        return if (v >= d.base) d.insts.items[v - d.base].x else d.f.insts.get(v);
    }

    pub fn constant(d: *const Draft, v: Id) ?u64 {
        const x = d.inst(v);
        if (x.op == .const_u64) return x.constVal();
        return if (v < d.base) d.r.store.settled[v].single() else null;
    }

    /// Sound upper bound on a value computed in the loop preheader, using active path-refined facts in `d.r.store`.
    pub fn maxTurns(d: *const Draft, v: Id) u64 {
        return d.rangeOf(v, 8).umax;
    }

    fn rangeOf(d: *const Draft, v: Id, depth: u8) @import("facts.zig").Range {
        if (v < d.base) return d.r.store.of(v).meet(d.r.store.settled[v]);
        if (depth == 0) return .top;
        const x = d.inst(v);
        return switch (x.op) {
            .const_u64 => .exact(x.constVal()),
            .copy, .reinterpret => d.rangeOf(x.lhs, depth - 1),
            .bit_and => blk: {
                const l = d.rangeOf(x.lhs, depth - 1);
                const r = d.rangeOf(x.rhs, depth - 1);
                break :blk .upTo(@min(l.umax, r.umax));
            },
            .lsr => blk: {
                const l = d.rangeOf(x.lhs, depth - 1);
                const by = d.rangeOf(x.rhs, depth - 1).single() orelse break :blk .top;
                if (by >= 64) break :blk .exact(0);
                break :blk .{ .umin = l.umin >> @intCast(by), .umax = l.umax >> @intCast(by) };
            },
            .add => blk: {
                const l = d.rangeOf(x.lhs, depth - 1);
                const r = d.rangeOf(x.rhs, depth - 1);
                if (@as(u128, l.umax) + r.umax > full) break :blk .top;
                break :blk .{ .umin = l.umin + r.umin, .umax = l.umax + r.umax };
            },
            .sub => blk: {
                const l = d.rangeOf(x.lhs, depth - 1);
                const r = d.rangeOf(x.rhs, depth - 1);
                if (l.umin < r.umax) break :blk .top;
                break :blk .{ .umin = l.umin - r.umax, .umax = l.umax - r.umin };
            },
            .select => blk: {
                const cond = d.inst(x.lhs);
                if (cond.op == .cmp_ult or cond.op == .cmp_ule) {
                    if (cond.lhs == x.rhs and cond.rhs == x.aux) {
                        const a = d.rangeOf(x.rhs, depth - 1);
                        const b = d.rangeOf(x.aux, depth - 1);
                        break :blk .{ .umin = @min(a.umin, b.umin), .umax = @min(a.umax, b.umax) };
                    }
                    if (d.constant(x.aux) == 0) {
                        const yes = d.inst(x.rhs);
                        if (yes.op == .sub and yes.lhs == cond.rhs and yes.rhs == cond.lhs) {
                            const lo = d.rangeOf(cond.lhs, depth - 1);
                            const hi = d.rangeOf(cond.rhs, depth - 1);
                            break :blk .upTo(hi.umax -| lo.umin);
                        }
                    }
                }
                break :blk d.rangeOf(x.rhs, depth - 1).join(d.rangeOf(x.aux, depth - 1));
            },
            else => .top,
        };
    }

    pub fn word(d: *Draft, c: u64) Error!Id {
        return d.put(ssa.Inst.makeConst(.u64, c));
    }

    pub fn binary(d: *Draft, op: ssa.Op, x: Id, y: Id) Error!Id {
        // An address and a distance make an address.
        const addresses = [2]bool{ d.inst(x).ty == .ptr, d.inst(y).ty == .ptr };
        const ty: ssa.IrType = if (op.isCompare())
            .i1
        else if (op == .add and addresses[0] != addresses[1] or op == .sub and addresses[0] and !addresses[1])
            .ptr
        else
            .u64;
        if (d.constant(x)) |p| {
            if (d.constant(y)) |q| if (ssa.meaning.binary(op, p, q)) |c| return d.put(ssa.Inst.makeConst(ty, c));
        }
        if (d.constant(y)) |q| switch (op) {
            .add, .sub, .shl, .lsr => if (q == 0) return x,
            .mul => if (q == 1) return x,
            else => {},
        };
        if (op == .add and d.constant(x) == 0) return y;
        return d.put(.{ .op = op, .ty = ty, .lhs = x, .rhs = y });
    }

    pub fn immediate(d: *Draft, op: ssa.Op, x: Id, c: u64) Error!Id {
        return d.binary(op, x, try d.word(c));
    }

    pub fn select(d: *Draft, cond: Id, yes: Id, no: Id) Error!Id {
        if (d.constant(cond)) |c| return if (c != 0) yes else no;
        return d.put(.{ .op = .select, .ty = .u64, .lhs = cond, .rhs = yes, .aux = no });
    }

    pub fn v128(d: *Draft, op: V, x: Id, y: Id) Error!Id {
        return d.put(.{ .op = .v128, .ty = op.valueType(), .lhs = x, .rhs = y, .aux = op.encode() });
    }

    pub fn turned(d: *Draft, op: V, x: Id, width: u32, by: u32) Error!Id {
        const t: V.Turn = .{ .width = @intCast(width), .by = @intCast(by) };
        return d.put(.{ .op = .v128, .ty = op.valueType(), .lhs = x, .rhs = x, .aux = t.encode(op) });
    }

    pub fn jump(d: *Draft, to: Block) Error!void {
        _ = try d.put(.{ .op = .jump, .ty = .void, .aux = to });
    }

    pub fn branch(d: *Draft, on: Id, yes: Block, no: Block) Error!void {
        _ = try d.put(.{ .op = .branch, .ty = .void, .lhs = on, .rhs = yes, .aux = no });
    }

    pub fn phi(d: *Draft, ty: ssa.IrType) Error!Id {
        const id = try d.put(.{ .op = .phi, .ty = ty, .lhs = 0, .rhs = 0, .aux = d.number(d.now) });
        try d.phis.append(d.a, .{ .id = id, .from = .empty });
        return id;
    }

    pub fn give(d: *Draft, id: Id, from: Block, value: Id) Error!void {
        for (d.phis.items) |*p| if (p.id == id) return p.from.append(d.a, .{ .block = from, .value = value });
        unreachable;
    }

    // Before the first turn

    /// The values that the loop starts with. Where several ways lead to it they meet here.
    pub fn begin(d: *Draft) Error!void {
        const info = d.f.blocks.items[d.form.head];
        var i = info.inst_start + 1;
        while (d.f.insts.items(.op)[i] == .phi) : (i += 1) {
            var value: Id = NONE;
            var ways: usize = 0;
            for (d.f.phiArgsOf(i)) |arg| {
                if (!d.form.has(arg.block)) {
                    value = arg.value;
                    ways += 1;
                }
            }
            if (ways == 0) return keep(.count);
            if (ways > 1) {
                value = try d.phi(d.f.insts.items(.ty)[i]);
                for (d.f.phiArgsOf(i)) |arg| if (!d.form.has(arg.block)) try d.give(value, arg.block, arg.value);
            }
            try d.starts.append(d.a, .{ .phi = i, .value = value });
        }
    }

    fn start(d: *const Draft, v: Id) Id {
        for (d.starts.items) |s| if (s.phi == v) return s.value;
        return v;
    }

    /// The sum in the first turn.
    pub fn sumAt(d: *Draft, s: Sum) Error!Id {
        var all: Id = NONE;
        // An address first, so that the rest is added to it.
        for ([_]bool{ true, false }) |addresses| {
            for (s.list()) |p| {
                const v = d.start(p.value);
                // Made in the turn, if only as the same one each time.
                if (v < d.base and d.form.has(d.r.store.home[v])) return keep(.in_the_turn);
                if ((p.times == 1 and d.inst(v).ty == .ptr) != addresses) continue;
                if (p.times == full and all != NONE) {
                    all = try d.binary(.sub, all, v);
                    continue;
                }
                const part = try d.binary(.mul, v, try d.word(p.times));
                all = if (all == NONE) part else try d.binary(.add, all, part);
            }
        }
        const at = try d.word(s.at);
        return if (all == NONE) at else d.binary(.add, all, at);
    }

    fn sumOf(d: *const Draft, v: Id) Sum {
        return d.form.sums.get(v) orelse .of(v);
    }

    /// How many turns go on for certain, as far as counters decide it. Never too many.
    pub fn limit(d: *Draft) Error!Id {
        var least: Id = NONE;
        for (d.form.exits) |e| {
            if (!e.asks.onlyCount()) continue;
            const n = try d.stays(e) orelse continue;
            least = if (least == NONE) n else try d.select(try d.binary(.cmp_ult, n, least), n, least);
        }
        if (least == NONE) return keep(.count);
        return if (plant(.limit)) d.binary(.add, least, try d.word(d.lanes())) else least;
    }

    /// Null where it never leaves.
    fn stays(d: *Draft, e: loop_form.Exit) Error!?Id {
        if (!d.form.has(d.r.store.home[e.cond])) return keep(.exit);
        const x = d.f.insts.get(e.cond);
        // Check the opcode before reading operands: `onlyCount()` also accepts unary/constant conditions.
        switch (x.op) {
            .cmp_ult, .cmp_lt, .cmp_ule, .cmp_le, .cmp_ne, .cmp_eq => {},
            else => return keep(.exit),
        }
        var l = d.sumOf(x.lhs);
        var r = d.sumOf(x.rhs);
        if (!d.form.regular(d.r, l) or !d.form.regular(d.r, r)) return keep(.exit);
        // Keep an already-computed loop-invariant bound as a single SSA value when the counter has no symbolic
        // parts to cancel with it: avoids re-emitting outer arithmetic and preserves its `facts.Store` range.
        if (l.len == 0 and r.turn.none() and r.len > 1 and !d.form.has(d.r.store.home[x.rhs])) r = .of(x.rhs);
        if (r.len == 0 and l.turn.none() and l.len > 1 and !d.form.has(d.r.store.home[x.lhs])) l = .of(x.lhs);
        // As `l < r`, or `l <= r`, or a difference.
        const strict = switch (x.op) {
            .cmp_ult, .cmp_lt => e.stays,
            .cmp_ule, .cmp_le => !e.stays,
            .cmp_ne => if (e.stays) return try d.differs(l, r) else return keep(.exit),
            .cmp_eq => if (!e.stays) return try d.differs(l, r) else return keep(.exit),
            else => unreachable,
        };
        if (!e.stays) mem.swap(Sum, &l, &r);
        if (x.op == .cmp_lt or x.op == .cmp_le) {
            l.at +%= sign;
            r.at +%= sign;
        }
        if (r.less(l)) |by| {
            // Both move together, so it says that the way from one to the other does not go past the last word.
            if (by == 0) return if (strict) keep(.count) else null;
            r = .constant(if (by > 0) full - @as(u64, @intCast(by)) else @abs(by) - 1);
            return try d.below(l, r, false);
        }
        return try d.below(l, r, strict);
    }

    fn stepOf(s: Sum) Error!i64 {
        return if (s.turn.by != null) keep(.count) else @bitCast(s.turn.at);
    }

    fn below(d: *Draft, l: Sum, r: Sum, strict: bool) Error!Id {
        const up = try stepOf(l);
        const away = try stepOf(r);
        if (up != 0 and away != 0) return keep(.count);
        const x = try d.sumAt(l);
        const y = try d.sumAt(r);
        // The way that is left, which a turn makes shorter by its step.
        const way = if (up == 0 and away == 0)
            try d.word(full)
        else if (up > 0 or away < 0)
            try d.binary(.sub, y, x)
        else if (up < 0) x else try d.binary(.sub, try d.word(full), y);
        const n = try d.divided(way, @abs(if (up != 0) up else away));
        return d.select(try d.binary(if (strict) .cmp_ult else .cmp_ule, x, y), n, try d.word(0));
    }

    /// The turns before two words are the same.
    fn differs(d: *Draft, l: Sum, r: Sum) Error!Id {
        const by = try stepOf(l.plus(r, full) orelse return keep(.count));
        if (by == 0) return keep(.count);
        const x = try d.sumAt(l);
        const y = try d.sumAt(r);
        return d.divided(if (by < 0) try d.binary(.sub, x, y) else try d.binary(.sub, y, x), @abs(by));
    }

    fn divided(d: *Draft, x: Id, by: u64) Error!Id {
        if (by <= 1) return x;
        if (math.isPowerOfTwo(by)) return d.binary(.lsr, x, try d.word(math.log2_int(u64, by)));
        return d.binary(.udiv, x, try d.word(by));
    }

    /// Whether a group may write `w` after all that it reads, and before what it writes later. Null where that is so.
    fn apart(d: *Draft, w: *const Access, o: *const Access, i: usize, k: usize, count: Id) Error!?Id {
        // One write goes on by its own width, so it never meets itself.
        if (i == k) return null;
        const p = for (d.form.pairs) |p| {
            if (p.write == i and p.other == k) break p;
        } else return keep(.overlap);
        if (p.how == .apart and !p.within) return null;
        if (o.how != .steps) return keep(.overlap);
        if (w.stride() != o.stride()) return try d.disjoint(w, o, count);
        // By `d`, how far the other one starts behind the write in the same turn. It meets what a write put there `t`
        // turns before if `-o.width < d + t * stride < w.width`, here for a step up. A read is also in danger in the
        // turn itself if it comes behind the write.
        const step: i128 = @intCast(@abs(w.stride()));
        const turns: i128 = d.most - 1;
        const same: i128 = if (k > i and !o.write) 0 else 1;
        var low = -turns * step - o.width + 1;
        var high = -same * step + w.width - 1;
        if (o.write) high = turns * step + w.width - 1 else if (w.stride() < 0) {
            low = same * step - o.width + 1;
            high = turns * step + w.width - 1;
        }
        if (plant(.apart)) return null;
        if (low > high) return null;
        if (o.place.less(w.place)) |by| return if (by < low or by > high) null else keep(.overlap);
        const far_ = try d.binary(.sub, try d.sumAt(o.place), try d.sumAt(w.place));
        const from = try d.binary(.add, far_, try d.word(@bitCast(@as(i64, @intCast(-low)))));
        return try d.binary(.cmp_ult, try d.word(@intCast(high - low)), from);
    }

    /// Streams of different widths drift past one another. Check their whole spans once:
    /// in the direction of travel each must fit before the other's first byte, even if
    /// the distance wraps around zero. Divide the distances so a byte count cannot wrap.
    fn disjoint(d: *Draft, w: *const Access, o: *const Access, count: Id) Error!Id {
        assert(@abs(w.stride()) == w.width);
        assert(@abs(o.stride()) == o.width);
        var a = try d.sumAt(w.place);
        var b = try d.sumAt(o.place);
        // For descending streams take the distance between the two high ends, reversed.
        if (d.down) {
            a = try d.immediate(.add, a, w.width);
            b = try d.immediate(.add, b, o.width);
            mem.swap(Id, &a, &b);
        }
        const room_w = try d.divided(try d.binary(.sub, b, a), w.width);
        const room_o = try d.divided(try d.binary(.sub, a, b), o.width);
        return d.binary(.bit_and, try d.binary(.cmp_ule, count, room_w), try d.binary(.cmp_ule, count, room_o));
    }

    // The groups

    const State = struct {
        /// How many turns are done.
        turn: Id,
        /// Of each growth the sum so far, or what its vectors hold.
        sums: []const []const Id,
    };

    fn sumType(g: Growth) ssa.IrType {
        if (g.vectors == 0) return .u64;
        return switch (g.width) {
            8 => .u8x16,
            16 => .u16x8,
            32 => .u32x4,
            else => .u64x2,
        };
    }

    fn meeting(d: *Draft) Error!State {
        const turn = try d.phi(.u64);
        const sums = try d.a.alloc([]const Id, d.growths.len);
        for (d.growths, sums) |g, *s| {
            const all = try d.a.alloc(Id, @max(1, g.vectors));
            for (all) |*v| v.* = try d.phi(sumType(g));
            s.* = all;
        }
        return .{ .turn = turn, .sums = sums };
    }

    /// Single bottom-tested count exit that the vector epilogue can jump to directly
    /// once the final executed vector turn satisfies the loop's exit condition.
    const BottomExit = struct {
        to: Block,
        /// Comparison `lhs <op> rhs` that holds when the loop continues to the next turn.
        op: ssa.Op,
        lhs: Sum,
        rhs: Sum,
    };

    fn sumAvailableOutside(d: *const Draft, s: Sum) bool {
        for (s.list()) |p| {
            const v = d.start(p.value);
            if (v < d.base and d.form.has(d.r.store.home[v])) return false;
        }
        return true;
    }

    fn bottomExit(d: *const Draft) ?BottomExit {
        if (d.form.exits.len != 1 or d.checked()) return null;
        const inner = d.latch() orelse return null;
        const e = d.form.exits[0];
        if (e.from != inner or !e.asks.onlyCount() or !d.form.has(d.r.store.home[e.cond])) return null;
        if (d.r.nodes[e.to].header) return null;
        const exit_info = d.f.blocks.items[e.to];
        if (d.f.insts.items(.op)[exit_info.inst_start + 1] == .phi) return null;
        const x = d.f.insts.get(e.cond);
        switch (x.op) {
            .cmp_ult, .cmp_lt, .cmp_ule, .cmp_le, .cmp_ne, .cmp_eq => {},
            else => return null,
        }
        const l_ty = d.f.insts.items(.ty)[x.lhs];
        const r_ty = d.f.insts.items(.ty)[x.rhs];
        if ((l_ty != .u64 and l_ty != .ptr) or (r_ty != .u64 and r_ty != .ptr)) return null;
        var l = d.sumOf(x.lhs);
        var r = d.sumOf(x.rhs);
        if (!d.form.regular(d.r, l) or !d.form.regular(d.r, r)) return null;
        if (l.turn.by != null or r.turn.by != null) return null;
        if (l.len == 0 and r.turn.none() and r.len > 1 and !d.form.has(d.r.store.home[x.rhs])) r = .of(x.rhs);
        if (r.len == 0 and l.turn.none() and l.len > 1 and !d.form.has(d.r.store.home[x.lhs])) l = .of(x.lhs);
        if (!d.sumAvailableOutside(l) or !d.sumAvailableOutside(r)) return null;
        // Jumping directly to `e.to` bypasses `d.form.head`, so no instruction outside the loop may use a loop def.
        for (d.f.blocks.items, 0..) |blk, bi| {
            if (d.form.has(@intCast(bi))) continue;
            for (blk.inst_start + 1..blk.inst_end) |ii| {
                var it = d.f.operands(ii);
                while (it.next()) |use| {
                    if (use.value < d.f.insts.len and d.form.has(d.r.store.home[use.value])) return null;
                }
            }
        }
        const stay_op: ssa.Op, const lhs, const rhs = if (e.stays)
            .{ x.op, l, r }
        else switch (x.op) {
            .cmp_ult => .{ .cmp_ule, r, l },
            .cmp_ule => .{ .cmp_ult, r, l },
            .cmp_lt => .{ .cmp_le, r, l },
            .cmp_le => .{ .cmp_lt, r, l },
            .cmp_eq => .{ .cmp_ne, l, r },
            .cmp_ne => .{ .cmp_eq, l, r },
            else => unreachable,
        };
        return .{ .to = e.to, .op = stay_op, .lhs = lhs, .rhs = rhs };
    }

    fn evalAt(d: *Draft, s: Sum, turn: Id) Error!Id {
        const base = try d.sumAt(s);
        if (s.turn.none()) return base;
        return d.binary(.add, base, try d.binary(.mul, turn, try d.word(s.turn.at)));
    }

    fn groups(d: *Draft, turns: Id, bottom: ?BottomExit) Error!void {
        const two = d.most != d.lanes();
        const checks = d.checked();
        // From where the old loop goes on, each with what it goes on from.
        var ends: ArrayList(struct { from: Block, state: State }) = .empty;
        const enter = d.now;
        const sums = try d.a.alloc([]const Id, d.growths.len);
        for (d.growths, sums) |g, *s| {
            const all = try d.a.alloc(Id, @max(1, g.vectors));
            const init_vec = if (g.vectors == 0)
                d.start(g.phi)
            else switch (g.kind) {
                .bit_and => try d.every(full, 64),
                // Unsigned min/max accumulators stay in sign-flipped (signed) domain inside the loop.
                .least => try d.every((@as(u64, 1) << @intCast(g.width - 1)) - 1, g.width),
                .most => try d.every(@as(u64, 1) << @intCast(g.width - 1), g.width),
                else => try d.every(0, 64),
            };
            @memset(all, init_vec);
            s.* = all;
        }
        var state: State = .{ .turn = try d.word(0), .sums = sums };
        const large = if (two) try d.binary(.bit_and, turns, try d.word(~@as(u64, d.most - 1))) else NONE;
        const small = try d.binary(.bit_and, turns, try d.word(~@as(u64, d.lanes() - 1)));
        const some = try d.binary(.cmp_ne, if (two) large else small, state.turn);
        var from = enter;
        // The largest groups first, then those of one register.
        for (0..@as(usize, 1) + @intFromBool(two)) |level| {
            const last = level == @intFromBool(two);
            const end = if (last) small else large;
            const n = if (last) d.lanes() else d.most;
            // When this level runs a compile-time constant 0 or 1 group (with no overflow checks),
            // emit straight-line code so `turn` stays constant and exposes fixed-offset vector accesses.
            if (!checks) {
                if (d.constant(state.turn)) |start_c| {
                    if (d.constant(end)) |end_c| {
                        if (end_c == start_c) {
                            if (last) {
                                d.now = from;
                                try ends.append(d.a, .{ .from = d.number(from), .state = state });
                                try d.jump(NONE);
                            }
                            continue;
                        }
                        if (end_c > start_c and end_c - start_c == n) {
                            d.now = from;
                            state = try d.group(n, state);
                            from = d.now;
                            if (last) {
                                try ends.append(d.a, .{ .from = d.number(from), .state = state });
                                try d.jump(NONE);
                            }
                            continue;
                        }
                    }
                }
            }
            const top = d.block();
            const work = if (checks) d.block() else top;
            const after = if (last) NONE else d.block();
            // Whether there is a group of this kind.
            d.now = from;
            const go = if (level == 0) some else try d.binary(.cmp_ne, state.turn, end);
            if (last) {
                try ends.append(d.a, .{ .from = d.number(from), .state = state });
                try d.branch(go, d.number(top), NONE);
            } else try d.branch(go, d.number(top), d.number(after));
            d.now = top;
            const here = try d.meeting();
            try d.joins(here, d.number(from), state);
            if (checks) {
                try ends.append(d.a, .{ .from = d.number(top), .state = here });
                var any: Id = NONE;
                for (d.growths, here.sums) |g, s| {
                    if (g.asked != 0) {
                        const low = if (g.asked == 64)
                            s[0]
                        else
                            try d.binary(.bit_and, s[0], try d.word(@as(u64, full) >> @intCast(64 - g.asked)));
                        const large_ = try d.binary(
                            .cmp_ule,
                            try d.word(if (plant(.small)) full else smallEnd(if (plant(.narrow)) 64 else g.asked)),
                            low,
                        );
                        any = if (any == NONE) large_ else try d.binary(.bit_or, any, large_);
                    }
                }
                try d.branch(any, NONE, d.number(work));
                d.now = work;
            }
            const next = try d.group(n, here);
            try d.joins(here, d.number(work), next);
            const more = try d.binary(.cmp_ne, next.turn, end);
            if (last) {
                try ends.append(d.a, .{ .from = d.number(work), .state = next });
                try d.branch(more, d.number(top), NONE);
                continue;
            }
            try d.branch(more, d.number(top), d.number(after));
            // Without a group of the larger kind nothing has happened yet.
            d.now = after;
            const joined = try d.meeting();
            try d.joins(joined, d.number(from), state);
            try d.joins(joined, d.number(work), next);
            state = joined;
            from = after;
        }
        // Back to the old loop.
        const back = d.block();
        for (d.insts.items) |*i| {
            if (i.x.op == .branch) {
                if (i.x.rhs == NONE) i.x.rhs = d.number(back);
                if (i.x.aux == NONE) i.x.aux = d.number(back);
            } else if (i.x.op == .jump and i.x.aux == NONE) {
                i.x.aux = d.number(back);
            }
        }
        d.now = back;
        const done = try d.meeting();
        for (ends.items) |e| try d.joins(done, e.from, e.state);
        const values = try d.a.alloc(Id, d.starts.items.len);
        for (d.starts.items, values) |*s, *value| {
            value.* = for (d.growths, done.sums) |g, sum| {
                if (g.phi != s.phi) continue;
                switch (g.kind) {
                    .add => {
                        if (g.vectors == 0) break sum[0];
                        const added = try d.binary(.mul, try d.whole(sum, 64), try d.word(g.terms[0].times));
                        const fixed = try d.binary(.mul, done.turn, try d.sumAt(g.fixed));
                        break try d.binary(.add, s.value, try d.binary(.add, fixed, added));
                    },
                    .bit_xor, .bit_or, .bit_and => {
                        const reduced = try d.reduceBitwise(g.kind, g.width, sum);
                        const op: ssa.Op = switch (g.kind) {
                            .bit_xor => .bit_xor,
                            .bit_or => .bit_or,
                            .bit_and => .bit_and,
                            else => unreachable,
                        };
                        const combined = try d.binary(op, s.value, reduced);
                        if (g.kind == .bit_and and g.width < 64) {
                            break try d.select(try d.binary(.cmp_ne, done.turn, try d.word(0)), combined, s.value);
                        }
                        break combined;
                    },
                    .least, .most => {
                        const reduced = try d.reduceExtreme(g.kind, g.width, sum);
                        const less = try d.binary(.cmp_ult, reduced, s.value);
                        const combined = if (g.kind == .least)
                            try d.select(less, reduced, s.value)
                        else
                            try d.select(less, s.value, reduced);
                        break try d.select(try d.binary(.cmp_ne, done.turn, try d.word(0)), combined, s.value);
                    },
                    else => unreachable,
                }
            } else for (d.form.counters) |c| {
                if (c.phi != s.phi) continue;
                if (c.step.by != null) return keep(.counter);
                break try d.binary(.add, s.value, try d.binary(.mul, done.turn, try d.word(c.step.at)));
            } else return keep(.counter);
        }
        // Without a group it is entered from the first block.
        try d.enters(0, try d.before());
        try d.enters(back, values);
        if (bottom) |be| {
            const ran_none = try d.binary(.cmp_eq, done.turn, try d.word(0));
            const last_turn = try d.binary(.sub, done.turn, try d.word(1));
            const stays_last = try d.binary(
                be.op,
                try d.evalAt(be.lhs, last_turn),
                try d.evalAt(be.rhs, last_turn),
            );
            try d.branch(try d.binary(.bit_or, ran_none, stays_last), d.form.head, be.to);
        } else {
            try d.jump(d.form.head);
        }
    }

    /// The old loop is entered from the new block `from`.
    pub fn enters(d: *Draft, from: u32, values: []const Id) !void {
        try d.ways.append(d.a, .{ .from = from, .values = values });
    }

    /// What it was entered with before.
    pub fn before(d: *const Draft) ![]const Id {
        const values = try d.a.alloc(Id, d.starts.items.len);
        for (values, d.starts.items) |*v, s| v.* = s.value;
        return values;
    }

    /// Whether the phi is the same word in every turn, which `start` is too: an answer that keeps the loop going.
    pub fn settled(d: *const Draft, phi_: Id, start_: Id) bool {
        const f = d.f;
        for (f.phiArgsOf(phi_)) |arg| {
            if (!d.form.has(arg.block)) continue;
            const v = arg.value;
            if (v == start_ or v == phi_) continue;
            const c = d.r.store.settled[v].single() orelse for (d.form.exits) |e| {
                if (e.cond == v and e.always) break @as(u64, @intFromBool(e.stays));
            } else return false;
            if (start_ < d.base and d.r.store.settled[start_].single() == c) continue;
            // The branch in front of the loop has asked the same.
            for (f.predsOf(d.form.head)) |p| {
                if (d.form.has(p)) continue;
                const end = f.terminator(p);
                if (end.op != .branch or
                    end.lhs != start_ or
                    end.rhs == end.aux or
                    !f.insts.items(.op)[start_].isCompare())
                {
                    return false;
                }
                if (@intFromBool(end.rhs == d.form.head) != c) return false;
            }
        }
        return true;
    }

    fn joins(d: *Draft, to: State, from: Block, state: State) Error!void {
        try d.give(to.turn, from, state.turn);
        for (to.sums, state.sums) |s, all| for (s, all) |id, v| try d.give(id, from, v);
    }

    /// The sum of all lanes of all registers, each lane of so many bits. The registers must not hold more than a lane
    /// can when they are added up.
    fn whole(d: *Draft, regs: []const Id, width: u32) Error!Id {
        var all_ = try d.a.dupe(Id, regs);
        const op: V = switch (width) {
            8 => .vadd_u8x16,
            32 => .vadd_u32x4,
            else => .vadd_u64x2,
        };
        while (all_.len > 1) {
            const half = all_.len / 2;
            for (0..half) |k| all_[k] = try d.v128(op, all_[2 * k], all_[2 * k + 1]);
            if (all_.len % 2 == 1) all_[half] = all_[all_.len - 1];
            all_ = all_[0 .. half + all_.len % 2];
        }
        return d.v128(switch (width) {
            8 => .vsum_u8x16,
            32 => .vsum_u32x4,
            else => .vsum_u64x2,
        }, all_[0], all_[0]);
    }

    fn window(d: *Draft, x: Id, bytes: u32) Error!Id {
        const t: V.Turn = .{ .width = 16, .by = @intCast(bytes) };
        return d.put(.{ .op = .v128, .ty = V.vwindow.valueType(), .lhs = x, .rhs = x, .aux = t.encode(.vwindow) });
    }

    /// Combines two sign-flipped (`x ^ sign_bit`) unsigned lane vectors into their element-wise min or max.
    fn vecExtremeSigned(d: *Draft, kind: loop_form.Carried.Kind, width: u32, a_s: Id, b_s: Id) Error!Id {
        assert(kind == .least or kind == .most);
        assert(width == 8 or width == 16 or width == 32);
        const gt_op = Group.lane(width, .{ .vgt_i8x16, .vgt_i16x8, .vgt_i32x4, .vgt_i32x4 });
        const gt = try d.v128(gt_op, a_s, b_s);
        const base_v = if (kind == .most) b_s else a_s;
        const diff = try d.v128(.vxor128, a_s, b_s);
        return d.v128(.vxor128, base_v, try d.v128(.vand128, gt, diff));
    }

    fn reduceBitwise(d: *Draft, kind: loop_form.Carried.Kind, width: u32, regs: []const Id) Error!Id {
        const vop: V = switch (kind) {
            .bit_xor => .vxor128,
            .bit_or => .vor128,
            .bit_and => .vand128,
            else => unreachable,
        };
        const sop: ssa.Op = switch (kind) {
            .bit_xor => .bit_xor,
            .bit_or => .bit_or,
            .bit_and => .bit_and,
            else => unreachable,
        };
        var all_ = try d.a.dupe(Id, regs);
        while (all_.len > 1) {
            const half = all_.len / 2;
            for (0..half) |k| all_[k] = try d.v128(vop, all_[2 * k], all_[2 * k + 1]);
            if (all_.len % 2 == 1) all_[half] = all_[all_.len - 1];
            all_ = all_[0 .. half + all_.len % 2];
        }
        const lo = try d.v128(.vword0, all_[0], all_[0]);
        const hi = try d.v128(.vword1, all_[0], all_[0]);
        var acc = try d.binary(sop, lo, hi);
        if (width <= 32) acc = try d.binary(sop, acc, try d.immediate(.lsr, acc, 32));
        if (width <= 16) acc = try d.binary(sop, acc, try d.immediate(.lsr, acc, 16));
        if (width == 8) acc = try d.binary(sop, acc, try d.immediate(.lsr, acc, 8));
        if (width < 64) acc = try d.binary(.bit_and, acc, try d.word((@as(u64, 1) << @intCast(width)) - 1));
        return acc;
    }

    fn reduceExtreme(d: *Draft, kind: loop_form.Carried.Kind, width: u32, regs: []const Id) Error!Id {
        var all_ = try d.a.dupe(Id, regs);
        while (all_.len > 1) {
            const half = all_.len / 2;
            for (0..half) |k| all_[k] = try d.vecExtremeSigned(kind, width, all_[2 * k], all_[2 * k + 1]);
            if (all_.len % 2 == 1) all_[half] = all_[all_.len - 1];
            all_ = all_[0 .. half + all_.len % 2];
        }
        var v = all_[0];
        v = try d.vecExtremeSigned(kind, width, v, try d.window(v, 8));
        if (width <= 32) v = try d.vecExtremeSigned(kind, width, v, try d.window(v, 4));
        if (width <= 16) v = try d.vecExtremeSigned(kind, width, v, try d.window(v, 2));
        if (width == 8) v = try d.vecExtremeSigned(kind, width, v, try d.window(v, 1));
        const lo = try d.v128(.vword0, v, v);
        const unflipped = try d.binary(.bit_xor, lo, try d.word(@as(u64, 1) << @intCast(width - 1)));
        return d.binary(.bit_and, unflipped, try d.word((@as(u64, 1) << @intCast(width)) - 1));
    }

    /// `n` turns, from the one with the number `at.turn` on.
    fn group(d: *Draft, n: u32, at: State) Error!State {
        var g: Group = .{ .d = d, .n = n, .turn = at.turn };
        const form = d.form;
        // All that is read and computed comes before the first write.
        const values = try d.a.alloc([]const Id, form.accesses.len);
        for (form.accesses, values) |*x, *v| {
            if (x.write) {
                const value = d.f.insts.items(.rhs)[x.inst];
                if (!d.word_(value) and !(d.f.insts.items(.ty)[value].byteWidth() == x.width)) return keep(.type);
                v.* = try g.low(value, 8 * @as(u32, x.width));
            }
        }
        const next = try d.a.alloc([]const Id, d.growths.len);
        for (d.growths, at.sums, next) |grown, sum, *s| s.* = try g.add(grown, sum);
        for (form.accesses, values) |*x, regs| {
            if (x.write) {
                const address = try g.address(x);
                for (regs, 0..) |v, i| {
                    _ = try d.put(.{ .op = .store128, .ty = .void, .lhs = address, .rhs = v, .aux = @intCast(16 * i) });
                }
            }
        }
        return .{ .turn = try d.binary(.add, at.turn, try d.word(n)), .sums = next };
    }

    /// Whether the value is a word or a bit, and no float.
    fn word_(d: *const Draft, v: Id) bool {
        return switch (d.f.insts.items(.ty)[v]) {
            .u64, .ptr, .i1 => true,
            else => false,
        };
    }

    /// The width of lanes that hold every word that the value can be, and no less than the least of all.
    fn bits(d: *const Draft, v: Id) u32 {
        const x = d.f.insts.get(v);
        const n: u32 = if (x.op.isLoad())
            8 * @as(u32, x.op.accessWidth())
        else if (x.ty == .f32)
            32
        else if (!d.word_(v))
            64
        else
            @as(u32, 64) - @clz(d.r.store.settled[v].umax);
        return @max(d.least, 8, math.ceilPowerOfTwoAssert(u32, @max(n, 1)));
    }

    // Vectors that do not change

    pub fn packet(d: *Draft, words: [2]u64) Error!Id {
        const entry = try d.still.getOrPut(d.a, .{ words[0], words[1] });
        if (entry.found_existing) return entry.value_ptr.*;
        const now = d.now;
        defer d.now = now;
        d.now = d.ready;
        const low_ = try d.word(words[0]);
        const id = if (words[0] == words[1])
            try d.v128(.vsplat64, low_, low_)
        else
            try d.v128(.vwords, low_, try d.word(words[1]));
        // The map may have grown.
        try d.still.put(d.a, .{ words[0], words[1] }, id);
        return id;
    }

    fn repeated(c: u64, width: u32) u64 {
        return switch (width) {
            8 => (c & 0xff) *% 0x0101_0101_0101_0101,
            16 => (c & 0xffff) *% 0x0001_0001_0001_0001,
            32 => (c & 0xffff_ffff) *% 0x0000_0001_0000_0001,
            else => c,
        };
    }

    pub fn every(d: *Draft, c: u64, width: u32) Error!Id {
        return d.packet(@splat(repeated(c, width)));
    }

    pub fn splat(d: *Draft, v: Id, width: u32) Error!Id {
        if (d.constant(v)) |c| return d.every(c, width);
        return switch (width) {
            8 => d.v128(.splat, v, v),
            16 => blk: {
                const one = try d.binary(
                    .mul,
                    try d.binary(.bit_and, v, try d.word(0xffff)),
                    try d.word(0x0001_0001_0001_0001),
                );
                break :blk d.v128(.vsplat64, one, one);
            },
            32 => blk: {
                const src = if (d.inst(v).ty == .f32)
                    try d.put(.{ .op = .reinterpret, .ty = .u64, .lhs = v })
                else
                    v;
                break :blk d.v128(.vsplat32, src, src);
            },
            else => d.v128(.vsplat64, v, v),
        };
    }

    // The end

    pub fn commit(d: *const Draft, a: A, f: *F) !void {
        const last: Block = @intCast(f.blocks.items.len);
        // Others may have come before, so their numbers move.
        const moved = last - d.start_block;
        const ids = try d.a.alloc(Id, d.insts.items.len);
        for (0..d.blocks) |b| {
            const first: u32 = @intCast(f.insts.len);
            try f.insts.append(a, .{ .op = .block, .ty = .void, .aux = last + @as(Block, @intCast(b)) });
            // What is the same in all groups went to its block when a group asked for it, after the branch.
            for ([_]bool{ false, true }) |ends| {
                for (d.insts.items, ids) |i, *id| {
                    if (i.block != b or (i.x.op.terminator() != null) != ends) continue;
                    id.* = @intCast(f.insts.len);
                    try f.insts.append(a, i.x);
                }
            }
            try f.blocks.append(a, .{ .inst_start = first, .inst_end = @intCast(f.insts.len) });
        }
        const there = struct {
            fn of(from: *const Draft, all: []const Id, v: Id) Id {
                return if (v != NONE and v >= from.base) all[v - from.base] else v;
            }
        }.of;
        for (d.insts.items, ids) |i, id| {
            var x = i.x;
            if (x.op.operands() == .arguments) {
                const arg_start: u32 = @intCast(f.call_args.items.len);
                for (d.call_args.items[x.lhs..][0..x.rhs]) |arg| {
                    try f.call_args.append(a, there(d, ids, arg));
                }
                x.lhs = arg_start;
            } else {
                assert(x.op.operands() != .indirect);
                var inputs = i.x.directOperands();
                while (inputs.next()) |input| input.setDirect(&x, there(d, ids, input.value));
            }
            for (x.targets()) |to| {
                if (to) |t| {
                    if (t.* >= d.start_block) {
                        t.* += moved;
                    }
                }
            }
            if (x.op == .phi) x.aux += moved;
            f.insts.set(id, x);
        }
        for (d.phis.items) |p| {
            const id = ids[p.id - d.base];
            f.insts.items(.lhs)[id] = @intCast(f.phi_incomings.items.len);
            f.insts.items(.rhs)[id] = @intCast(p.from.items.len);
            for (p.from.items) |arg| {
                try f.phi_incomings.append(a, .{
                    .block = if (arg.block >= d.start_block) arg.block + moved else arg.block,
                    .value = there(d, ids, arg.value),
                });
            }
        }
        for (d.starts.items, 0..) |s, n| {
            const x = f.insts.get(s.phi);
            const first: u32 = @intCast(f.phi_incomings.items.len);
            for (x.lhs..x.lhs + x.rhs) |k| {
                const arg = f.phi_incomings.items[k];
                if (d.form.has(arg.block)) try f.phi_incomings.append(a, arg);
            }
            for (d.ways.items) |w| {
                try f.phi_incomings.append(a, .{ .block = last + w.from, .value = there(d, ids, w.values[n]) });
            }
            f.insts.items(.lhs)[s.phi] = first;
            f.insts.items(.rhs)[s.phi] = @as(u32, @intCast(f.phi_incomings.items.len)) - first;
        }
        for (d.r.f.predsOf(d.form.head)) |p| {
            if (!d.form.has(p)) cfg.retarget(f, p, d.form.head, last);
        }
    }
};

/// Several turns of the loop at once. A value is a list of registers, whose lanes are the turns.
const Group = struct {
    d: *Draft,
    n: u32,
    /// The number of the first turn.
    turn: Id,
    known: AutoHashMapUnmanaged(struct { Id, u32 }, []const Id) = .empty,
    flags: AutoHashMapUnmanaged(Id, Flag) = .empty,

    const Flag = struct { regs: []const Id, width: u32 };

    fn count(g: *const Group, width: u32) u32 {
        return g.n * width / 128;
    }

    /// The first byte that the group touches.
    fn address(g: *Group, x: *const Access) Error!Id {
        const d = g.d;
        const now = d.now;
        d.now = d.ready;
        // Going down, the last turn has the lowest address.
        var place = x.place;
        if (d.down) place.at -%= (g.n - 1) * @as(u64, x.width);
        const first = try d.sumAt(place);
        d.now = now;
        if (!d.down and d.inst(first).ty == .ptr) {
            return d.put(.{ .op = .gep, .ty = .ptr, .lhs = first, .rhs = g.turn, .aux = x.width });
        }
        return d.binary(if (d.down) .sub else .add, first, try d.binary(.mul, g.turn, try d.word(x.width)));
    }

    /// The low `width` bits of `v` in each turn. If `v` is below `2^width`, that is all of it.
    fn low(g: *Group, v: Id, width: u32) Error![]const Id {
        if (g.known.get(.{ v, width })) |regs| return regs;
        const regs = try g.compute(v, width);
        assert(regs.len == g.count(width));
        try g.known.put(g.d.a, .{ v, width }, regs);
        return regs;
    }

    fn compute(g: *Group, v: Id, width: u32) Error![]const Id {
        const d = g.d;
        const x = d.f.insts.get(v);
        const inside = d.form.has(d.r.store.home[v]);
        const is_float_lane = (x.ty == .f32 and width == 32) or (x.ty == .f64 and width == 64);
        if (!inside) {
            const now = d.now;
            defer d.now = now;
            d.now = d.ready;
            if (!d.word_(v) and !is_float_lane) return keep(.type);
            return g.all(width, try d.splat(d.start(v), width));
        }
        if (d.word_(v) and d.form.regular(d.r, d.sumOf(v))) return g.regular(d.sumOf(v), width);
        if (x.op.isLoad()) return g.load(v, x, width);
        if (is_float_lane) return g.computeFloat(v, x, width);
        if (!d.word_(v)) return keep(.type);
        // Where fewer bits hold it, the rest is zero.
        const own = d.bits(v);
        if (own < width) return g.wider(try g.low(v, own), own, width);
        if (d.ones(v)) |c| {
            return if (c.width < width)
                g.wider(try g.counts(c), c.width, width)
            else
                g.narrower(try g.counts(c), c.width, width);
        }
        switch (x.op) {
            .copy => return g.low(x.lhs, width),
            .reinterpret => {
                const src_ty = d.f.insts.items(.ty)[x.lhs];
                if (src_ty == .f32) {
                    if (width == 32) return g.low(x.lhs, 32);
                    if (width > 32) return g.wider(try g.low(x.lhs, 32), 32, width);
                    return g.narrower(try g.low(x.lhs, 32), 32, width);
                }
                if (src_ty == .f64) {
                    if (width == 64) return g.low(x.lhs, 64);
                    return g.narrower(try g.low(x.lhs, 64), 64, width);
                }
                return g.low(x.lhs, width);
            },
            .add, .sub, .mul, .bit_and, .bit_or, .bit_xor => {
                const op: V = switch (x.op) {
                    .add => lane(width, .{ .vadd_u8x16, .vadd_u16x8, .vadd_u32x4, .vadd_u64x2 }),
                    .sub => lane(width, .{ .vsub_u8x16, .vsub_u16x8, .vsub_u32x4, .vsub_u64x2 }),
                    .mul => if (width == 64)
                        return keep(.no_such_lanes)
                    else
                        lane(width, .{ .vmul_u8x16, .vmul_u16x8, .vmul_u32x4, .vmul_u32x4 }),
                    .bit_and => .vand128,
                    .bit_or => .vor128,
                    .bit_xor => .vxor128,
                    else => unreachable,
                };
                return g.pairwise(op, try g.low(x.lhs, width), try g.low(x.rhs, width));
            },
            .shl => {
                const by = d.r.store.settled[x.rhs].single() orelse return keep(.shift);
                if (by >= 64) return keep(.shift);
                if (by >= width) return g.all(width, try d.every(0, 64));
                return g.shifted(.vshli, try g.low(x.lhs, width), width, @intCast(by));
            },
            .lsr => {
                const by = d.r.store.settled[x.rhs].single() orelse return keep(.shift);
                if (by >= 64) return keep(.shift);
                const from = @max(width, d.bits(x.lhs));
                if (by >= from) return g.all(width, try d.every(0, 64));
                return g.narrower(try g.shifted(.vshri, try g.low(x.lhs, from), from, @intCast(by)), from, width);
            },
            .cmp_eq, .cmp_ne, .cmp_ult, .cmp_ule => {
                const one = try d.every(1, width);
                return g.pairwise(.vand128, try g.mask(v, width), try g.all(width, one));
            },
            .select => {
                const m = try g.mask(x.lhs, width);
                const yes = try g.low(x.rhs, width);
                const no = try g.low(x.aux, width);
                return g.pairwise(.vxor128, no, try g.pairwise(.vand128, m, try g.pairwise(.vxor128, yes, no)));
            },
            .phi => {
                const args = d.f.phiArgsOf(v);
                return if (args.len == 1) g.low(args[0].value, width) else keep(.operation);
            },
            else => return keep(.operation),
        }
    }

    fn computeFloat(g: *Group, v: Id, x: ssa.Inst, width: u32) Error![]const Id {
        const d = g.d;
        const is_f32 = x.ty == .f32;
        assert((is_f32 and width == 32) or (x.ty == .f64 and width == 64));
        return switch (x.op) {
            .copy => g.low(x.lhs, width),
            .reinterpret => blk: {
                const src_ty = d.f.insts.items(.ty)[x.lhs];
                const ok = if (is_f32)
                    src_ty == .f32 or src_ty == .u32 or src_ty == .u64 or src_ty == .ptr
                else
                    src_ty == .f64 or src_ty == .u64 or src_ty == .ptr;
                if (!ok) return keep(.type);
                break :blk g.low(x.lhs, width);
            },
            .fadd => g.pairwise(
                if (is_f32) .vadd_f32x4 else .vadd_f64x2,
                try g.low(x.lhs, width),
                try g.low(x.rhs, width),
            ),
            .fsub => g.pairwise(
                if (is_f32) .vsub_f32x4 else .vsub_f64x2,
                try g.low(x.lhs, width),
                try g.low(x.rhs, width),
            ),
            .fmul => g.pairwise(
                if (is_f32) .vmul_f32x4 else .vmul_f64x2,
                try g.low(x.lhs, width),
                try g.low(x.rhs, width),
            ),
            .fdiv => g.pairwise(
                if (is_f32) .vdiv_f32x4 else .vdiv_f64x2,
                try g.low(x.lhs, width),
                try g.low(x.rhs, width),
            ),
            .fneg => g.pairwise(
                .vxor128,
                try g.low(x.lhs, width),
                try g.all(width, try d.every(if (is_f32) 0x8000_0000 else sign, width)),
            ),
            .float_resize => blk: {
                if (is_f32 or d.f.insts.items(.ty)[x.lhs] != .f32) return keep(.operation);
                const src = try g.low(x.lhs, 32);
                const regs = try d.a.alloc(Id, src.len * 2);
                for (src, 0..) |r, i| {
                    regs[2 * i] = try d.v128(.vf32_to_f64_lo, r, r);
                    regs[2 * i + 1] = try d.v128(.vf32_to_f64_hi, r, r);
                }
                break :blk regs;
            },
            .select => blk: {
                const m = try g.mask(x.lhs, width);
                const yes = try g.low(x.rhs, width);
                const no = try g.low(x.aux, width);
                break :blk g.pairwise(.vxor128, no, try g.pairwise(.vand128, m, try g.pairwise(.vxor128, yes, no)));
            },
            .phi => blk: {
                const args = d.f.phiArgsOf(v);
                break :blk if (args.len == 1) g.low(args[0].value, width) else keep(.operation);
            },
            else => keep(.operation),
        };
    }

    fn lane(width: u32, ops: [4]V) V {
        return ops[math.log2_int(u32, width) - 3];
    }

    fn all(g: *Group, width: u32, one: Id) Error![]const Id {
        const regs = try g.d.a.alloc(Id, g.count(width));
        @memset(regs, one);
        return regs;
    }

    fn pairwise(g: *Group, op: V, x: []const Id, y: []const Id) Error![]const Id {
        const regs = try g.d.a.alloc(Id, x.len);
        for (regs, x, y) |*r, p, q| r.* = try g.d.v128(op, p, q);
        return regs;
    }

    fn shifted(g: *Group, op: V, x: []const Id, width: u32, by: u32) Error![]const Id {
        if (by == 0) return x;
        const regs = try g.d.a.alloc(Id, x.len);
        for (regs, x) |*r, p| r.* = try g.d.turned(op, p, width, by);
        return regs;
    }

    /// A counter, or a sum that moves by the same step in each turn.
    fn regular(g: *Group, s: Sum, width: u32) Error![]const Id {
        const d = g.d;
        const now = d.now;
        d.now = d.ready;
        const first = try d.sumAt(s);
        if (s.turn.none()) {
            defer d.now = now;
            return g.all(width, try d.splat(first, width));
        }
        d.now = now;
        const step = if (s.turn.by == null) s.turn.at else return keep(.counter);
        const here = try d.binary(.add, first, try d.binary(.mul, g.turn, try d.word(step)));
        const start = try d.splat(here, width);
        const regs = try d.a.alloc(Id, g.count(width));
        const each: u32 = 128 / width;
        for (regs, 0..) |*r, i| {
            var words: [2]u64 = @splat(0);
            for (0..each) |k| {
                const at: u32 = @intCast(i * each + k);
                const turn = if (d.down and !plant(.order)) g.n - 1 - at else at;
                const value = (turn *% step) & (@as(u64, full) >> @intCast(64 - width));
                words[k * width / 64] |= value << @intCast(k * width % 64);
            }
            r.* = try d.v128(
                lane(width, .{ .vadd_u8x16, .vadd_u16x8, .vadd_u32x4, .vadd_u64x2 }),
                start,
                try d.packet(words),
            );
        }
        return regs;
    }

    fn load(g: *Group, v: Id, x: ssa.Inst, width: u32) Error![]const Id {
        const d = g.d;
        const own = 8 * @as(u32, x.op.accessWidth());
        const acc_idx, const access = for (d.form.accesses, 0..) |*a, idx| {
            if (a.inst == v) break .{ idx, a };
        } else unreachable;
        d.emitted_reads |= @as(u64, 1) << @intCast(acc_idx);
        if (access.how == .fixed) {
            // It is there, as each turn of the group reads it.
            const is_float_lane = (x.ty == .f32 and width == 32) or (x.ty == .f64 and width == 64);
            if (!d.word_(v) and !is_float_lane) return keep(.type);
            const one = try d.put(.{ .op = x.op, .ty = x.ty, .lhs = try g.still(access), .rhs = 0 });
            return g.all(width, try d.splat(one, width));
        }
        if (own < width) return g.wider(try g.low(v, own), own, width);
        if (own > width) return g.narrower(try g.low(v, own), own, width);
        const from = try g.address(access);
        const ty: ssa.IrType = switch (own) {
            8 => .u8x16,
            16 => .u16x8,
            32 => .u32x4,
            else => .u64x2,
        };
        const regs = try d.a.alloc(Id, g.count(own));
        for (regs, 0..) |*r, i| r.* = try d.put(.{ .op = .load128, .ty = ty, .lhs = from, .rhs = @intCast(16 * i) });
        return regs;
    }

    fn still(g: *Group, x: *const Access) Error!Id {
        const now = g.d.now;
        defer g.d.now = now;
        g.d.now = g.d.ready;
        return g.d.sumAt(x.place);
    }

    /// Zeros above.
    fn wider(g: *Group, x: []const Id, from: u32, to: u32) Error![]const Id {
        if (from == to) return x;
        const zero = try g.d.every(0, 64);
        const regs = try g.d.a.alloc(Id, x.len * 2);
        for (x, 0..) |r, i| {
            regs[2 * i] = try g.d.v128(lane(from, .{ .vlow_u8x16, .vlow_u16x8, .vlow_u32x4, .vlow_u64x2 }), r, zero);
            regs[2 * i + 1] = try g.d.v128(
                lane(from, .{ .vhigh_u8x16, .vhigh_u16x8, .vhigh_u32x4, .vhigh_u64x2 }),
                r,
                zero,
            );
        }
        return g.wider(regs, 2 * from, to);
    }

    fn narrower(g: *Group, x: []const Id, from: u32, to: u32) Error![]const Id {
        if (from == to) return x;
        const regs = try g.d.a.alloc(Id, x.len / 2);
        for (regs, 0..) |*r, i| r.* = try g.d.v128(if (plant(.width))
            lane(from / 2, .{ .vodd_u8x16, .vodd_u16x8, .vodd_u32x4, .vodd_u32x4 })
        else
            lane(from / 2, .{ .veven_u8x16, .veven_u16x8, .veven_u32x4, .veven_u32x4 }), x[2 * i], x[2 * i + 1]);
        return g.narrower(regs, from / 2, to);
    }

    /// Ones in the lanes of the turns in which the bit is set.
    fn mask(g: *Group, v: Id, width: u32) Error![]const Id {
        const f = try g.flag(v);
        if (f.width > width) return g.narrower(f.regs, f.width, width);
        var regs = f.regs;
        var w = f.width;
        while (w < width) : (w *= 2) {
            const next = try g.d.a.alloc(Id, regs.len * 2);
            for (regs, 0..) |r, i| {
                next[2 * i] = try g.d.v128(lane(w, .{ .vlow_u8x16, .vlow_u16x8, .vlow_u32x4, .vlow_u64x2 }), r, r);
                next[2 * i + 1] = try g.d.v128(
                    lane(w, .{ .vhigh_u8x16, .vhigh_u16x8, .vhigh_u32x4, .vhigh_u64x2 }),
                    r,
                    r,
                );
            }
            regs = next;
        }
        return regs;
    }

    fn flag(g: *Group, v: Id) Error!Flag {
        if (g.flags.get(v)) |f| return f;
        const d = g.d;
        const x = d.f.insts.get(v);
        const inside = d.form.has(d.r.store.home[v]);
        const f: Flag = if (inside) switch (x.op) {
            .copy => try g.flag(x.lhs),
            .cmp_eq, .cmp_ne, .cmp_ult, .cmp_ule => compare: {
                if (!d.word_(x.lhs) or !d.word_(x.rhs)) return keep(.type);
                const width = @max(d.bits(x.lhs), d.bits(x.rhs));
                if (width == 64) return keep(.no_such_lanes);
                const l = try g.low(x.lhs, width);
                const r = try g.low(x.rhs, width);
                const regs = switch (x.op) {
                    .cmp_eq, .cmp_ne => try g.pairwise(
                        lane(width, .{ .veq_u8x16, .veq_u16x8, .veq_u32x4, .veq_u32x4 }),
                        l,
                        r,
                    ),
                    .cmp_ult => try g.greater(r, l, width),
                    else => try g.greater(l, r, width),
                };
                const not = x.op == .cmp_ne or x.op == .cmp_ule;
                break :compare .{
                    .regs = if (not) try g.pairwise(.vxor128, regs, try g.all(width, try d.every(full, 64))) else regs,
                    .width = width,
                };
            },
            else => try g.bit(v),
        } else try g.bit(v);
        try g.flags.put(d.a, v, f);
        return f;
    }

    /// Of a word that is zero or not.
    fn bit(g: *Group, v: Id) Error!Flag {
        const width = g.d.bits(v);
        if (width == 64) return keep(.no_such_lanes);
        const regs = try g.pairwise(
            lane(width, .{ .veq_u8x16, .veq_u16x8, .veq_u32x4, .veq_u32x4 }),
            try g.low(v, width),
            try g.all(width, try g.d.every(0, 64)),
        );
        return .{ .regs = try g.pairwise(.vxor128, regs, try g.all(width, try g.d.every(full, 64))), .width = width };
    }

    /// Words without a sign. The machine compares those with one, and both sides move by half of all words.
    fn greater(g: *Group, x: []const Id, y: []const Id, width: u32) Error![]const Id {
        const half = try g.all(width, try g.d.every(@as(u64, 1) << @intCast(width - 1), width));
        return g.pairwise(
            lane(width, .{ .vgt_i8x16, .vgt_i16x8, .vgt_i32x4, .vgt_i32x4 }),
            try g.pairwise(.vxor128, x, half),
            try g.pairwise(.vxor128, y, half),
        );
    }

    /// Whether `v` is a stepping load of `width` bits that has not been materialized in this group yet.
    fn streamLoad(g: *const Group, v: Id, width: u32) ?*const Access {
        const d = g.d;
        if (g.known.get(.{ v, width }) != null) return null;
        if (!d.form.has(d.r.store.home[v])) return null;
        const op = d.f.insts.items(.op)[v];
        if (!op.isLoad() or 8 * @as(u32, op.accessWidth()) != width) return null;
        if (d.form.regular(d.r, d.sumOf(v))) return null;
        const access = for (d.form.accesses) |*a| {
            if (a.inst == v) break a;
        } else unreachable;
        return if (access.how == .steps) access else null;
    }

    fn accumulate(d: *Draft, op: V, next: []Id, i: usize, r: Id) Error!void {
        if (plant(.vectors) and i == 1) return;
        const into = &next[i % next.len];
        into.* = try d.v128(op, into.*, r);
    }

    /// The reduction behind the group, or its vectors.
    fn add(g: *Group, grown: Growth, before: []const Id) Error![]const Id {
        const d = g.d;
        if (grown.kind != .add) {
            assert(before.len == grown.vectors);
            const next = try d.a.dupe(Id, before);
            if (grown.kind == .least or grown.kind == .most) {
                assert(grown.terms.len == 1);
                const half = try d.every(@as(u64, 1) << @intCast(grown.width - 1), grown.width);
                for (try g.low(grown.terms[0].value, grown.width), 0..) |r, i| {
                    if (plant(.vectors) and i == 1) continue;
                    const into = &next[i % next.len];
                    const r_s = try d.v128(.vxor128, r, half);
                    into.* = try d.vecExtremeSigned(grown.kind, grown.width, into.*, r_s);
                }
                return next;
            }
            const vop: V = switch (grown.kind) {
                .bit_xor => .vxor128,
                .bit_or => .vor128,
                .bit_and => .vand128,
                else => unreachable,
            };
            if (grown.terms.len == 1) {
                const term = grown.terms[0].value;
                if (g.streamLoad(term, grown.width)) |access| {
                    assert(8 * @as(u32, access.width) == grown.width);
                    assert(g.n * grown.width % 128 == 0);
                    const from = try g.address(access);
                    const ty: ssa.IrType = switch (grown.width) {
                        8 => .u8x16,
                        16 => .u16x8,
                        32 => .u32x4,
                        else => .u64x2,
                    };
                    const regs = try d.a.alloc(Id, g.count(grown.width));
                    for (regs, 0..) |*r, i| {
                        r.* = try d.put(.{ .op = .load128, .ty = ty, .lhs = from, .rhs = @intCast(16 * i) });
                        try accumulate(d, vop, next, i, r.*);
                    }
                    try g.known.put(d.a, .{ term, grown.width }, regs);
                    return next;
                }
            }
            for (grown.terms) |t| {
                for (try g.low(t.value, grown.width), 0..) |r, i| try accumulate(d, vop, next, i, r);
            }
            return next;
        }
        if (grown.vectors != 0) {
            assert(before.len == grown.vectors);
            assert(grown.terms.len == 1);
            const next = try d.a.dupe(Id, before);
            const term = grown.terms[0].value;
            if (g.streamLoad(term, 64)) |access| {
                // Interleave each load with its accumulation so only the accumulators and one
                // loaded vector stay live at once instead of all loads in an unrolled group.
                assert(access.width == 8);
                assert(g.n * 64 % 128 == 0);
                const from = try g.address(access);
                const regs = try d.a.alloc(Id, g.count(64));
                for (regs, 0..) |*r, i| {
                    r.* = try d.put(.{ .op = .load128, .ty = .u64x2, .lhs = from, .rhs = @intCast(16 * i) });
                    try accumulate(d, .vadd_u64x2, next, i, r.*);
                }
                try g.known.put(d.a, .{ term, 64 }, regs);
                return next;
            }
            for (try g.low(term, 64), 0..) |r, i| try accumulate(d, .vadd_u64x2, next, i, r);
            return next;
        }
        const now = d.now;
        d.now = d.ready;
        const fixed = try d.binary(.mul, try d.sumAt(grown.fixed), try d.word(g.n));
        d.now = now;
        var sum = try d.binary(.add, before[0], fixed);
        for (grown.terms, 0..) |t, k| {
            if (plant(.sum) and k == 0) continue;
            const part = if (d.ones(t.value)) |c|
                try g.together(try g.bytes(c), 8, 8)
            else
                try g.together(try g.low(t.value, d.bits(t.value)), d.bits(t.value), d.r.store.settled[t.value].umax);
            sum = try d.binary(.add, sum, try d.binary(.mul, part, try d.word(t.times)));
        }
        return d.a.dupe(Id, &.{sum});
    }

    /// The sum of all lanes, none of which is more than `most`.
    fn together(g: *Group, regs: []const Id, width: u32, most: u64) Error!Id {
        // Neighbours of two bytes make words of four, which the machine adds to one.
        if (width == 16) return g.together(try g.wider(regs, 16, 32), 32, most);
        // Two words make one, as all that is asked is right without what is above it.
        const room = if (width == 64)
            regs.len
        else
            @min(regs.len, (@as(u64, full) >> @intCast(64 - width)) / @max(most, 1));
        if (room >= regs.len) return g.d.whole(regs, width);
        var sum: Id = NONE;
        var i: usize = 0;
        while (i < regs.len) : (i += @max(1, room)) {
            const part = try g.d.whole(regs[i..@min(regs.len, i + @max(1, room))], width);
            sum = if (sum == NONE) part else try g.d.binary(.add, sum, part);
        }
        return sum;
    }

    fn alone(g: *Group, op: V, x: []const Id) Error![]const Id {
        const regs = try g.d.a.alloc(Id, x.len);
        for (regs, x) |*r, p| r.* = try g.d.v128(op, p, p);
        return regs;
    }

    /// In each byte how many of its bits are one.
    fn bytes(g: *Group, c: Draft.Ones) Error![]const Id {
        const all_ = try g.low(c.word, c.width);
        const word = if (c.half and c.width == 64)
            try g.pairwise(.vand128, all_, try g.all(64, try g.d.every(0xffff_ffff, 64)))
        else
            all_;
        return g.alone(.vcnt128, word);
    }

    /// In each lane how many bits of the word are one.
    fn counts(g: *Group, c: Draft.Ones) Error![]const Id {
        const d = g.d;
        const width = c.width;
        var regs = try g.bytes(c);
        // The bytes of a lane add up in its lowest one, which has room for all.
        var by: u32 = 8;
        while (by < width) : (by *= 2) regs = try g.pairwise(.vadd_u8x16, regs, try g.shifted(.vshri, regs, width, by));
        return g.pairwise(.vand128, regs, try g.all(width, try d.every(0x7f, width)));
    }
};

test "loop_lanes vectorizes counted byte loop after diamond if-conversion and select folding" {
    const t = testing;
    const a = t.allocator;
    const Mode = enum { mask_fold, general_select };
    for (std.enums.values(Mode)) |mode| {
        var b = try ssa.SsaBuilder.init(a, "diamond_vec_loop", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        const join = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const ptr = try b.param(0);
        const len = try b.param(1);
        const zero = try b.constU64(0);
        try b.writeVar(0, entry, zero);
        try b.writeVar(1, entry, zero);
        try b.jump(head);
        b.switchToBlock(head);
        const idx = try b.readVar(0, head);
        const acc = try b.readVar(1, head);
        try b.branch(try b.cmp(.cmp_ult, idx, len), body, exit);
        b.switchToBlock(body);
        const byte = try b.load8(try b.gep(ptr, idx, 1), 0);
        try b.branch(try b.cmp(.cmp_ult, byte, try b.constU64(128)), left, right);
        b.switchToBlock(left);
        try b.writeVar(2, left, try b.add(acc, byte));
        try b.jump(join);
        b.switchToBlock(right);
        const alt = switch (mode) {
            .mask_fold => try b.bitAnd(byte, try b.constU64(0x7f)),
            .general_select => try b.bitXor(byte, try b.constU64(0x55)),
        };
        try b.writeVar(2, right, try b.add(acc, alt));
        try b.jump(join);
        b.switchToBlock(join);
        try b.writeVar(0, join, try b.add(idx, try b.constU64(1)));
        try b.writeVar(1, join, try b.readVar(2, join));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(acc);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("pipeline.zig").optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);
        // Also verify full module optimization (settled post-inlining path) flattens and vectorizes the loop.
        var mod_opt: ssa.Module = .{};
        defer mod_opt.deinit(a);
        const mod_fn_id = try mod_opt.addFunction(a, try m.functions.items[orig_id].clone(a));
        _ = try @import("driver.zig").optimizeModule(a, &mod_opt);
        const mod_f = &mod_opt.functions.items[mod_fn_id];
        try ssa.validateFunc(a, mod_f, null);
        for ([_]*const F{ f, mod_f }) |opt_f| {
            const ops = opt_f.insts.items(.op);
            try t.expect(mem.findScalar(ssa.Op, ops, .load128) != null);
            try t.expect(mem.findScalar(ssa.Op, ops, .v128) != null);
            if (mode == .mask_fold) {
                try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops, .select));
            }
        }
        var data: [100]u8 = undefined;
        for (&data, 0..) |*slot, k| slot.* = @truncate(k * 37 + 13);
        for ([_]usize{ 0, 1, 15, 16, 33, 64, 100 }) |n| {
            var vm = ssa.Interp.init(a, &m, .{ .fuel = 100_000 });
            const ptr_val: ssa.Interp.Value = .{ .slot = try vm.allocate(@intCast(@max(n, 1)), 16) };
            for (data[0..n], 0..) |bv, k| try vm.store(ptr_val, @intCast(k), 1, .{ .word = bv });
            const args = [_]ssa.Interp.Value{ ptr_val, .{ .word = n } };
            const want = try (try vm.call(orig_id, &args)).bits();
            try t.expectEqual(want, try (try vm.call(opt_id, &args)).bits());
            var vm_mod = ssa.Interp.init(a, &mod_opt, .{ .fuel = 100_000 });
            const mod_ptr: ssa.Interp.Value = .{ .slot = try vm_mod.allocate(@intCast(@max(n, 1)), 16) };
            for (data[0..n], 0..) |bv, k| try vm_mod.store(mod_ptr, @intCast(k), 1, .{ .word = bv });
            try t.expectEqual(want, try (try vm_mod.call(mod_fn_id, &.{ mod_ptr, .{ .word = n } })).bits());
        }
    }
}

test "loop_lanes eliminates scalar and narrow tails on exact-multiple bottom-tested loops" {
    const t = testing;
    const a = t.allocator;
    // Constant exact multiple (`256` bytes = `64` u32s, `4` groups of `16`): both narrow and scalar tails fold away.
    {
        var b = try ssa.SsaBuilder.init(a, "bottom_exact_const", &.{.ptr}, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const dst = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const next = try b.add(i, try b.constU64(4));
        try b.store32(try b.add(dst, i), try b.constU64(0x11223344), 0);
        try b.writeVar(0, head, next);
        try b.branch(try b.cmp(.cmp_ult, next, try b.constU64(256)), head, exit);
        b.switchToBlock(exit);
        try b.ret(null);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("pipeline.zig").optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);
        const ops = f.insts.items(.op);
        try t.expect(mem.countScalar(ssa.Op, ops, .store128) >= 4);
        try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops, .store32));
        var vm = ssa.Interp.init(a, &m, .{ .fuel = 100_000 });
        const slot_a: ssa.Interp.Value = .{ .slot = try vm.allocate(260, 16) };
        const slot_b: ssa.Interp.Value = .{ .slot = try vm.allocate(260, 16) };
        try vm.store(slot_a, 256, 4, .{ .word = 0xdeadbeef });
        try vm.store(slot_b, 256, 4, .{ .word = 0xdeadbeef });
        _ = try vm.call(orig_id, &.{slot_a});
        _ = try vm.call(opt_id, &.{slot_b});
        for (0..65) |w| {
            const off: u32 = @intCast(w * 4);
            try t.expectEqual(
                try (try vm.load(slot_a, off, 4)).bits(),
                try (try vm.load(slot_b, off, 4)).bits(),
            );
        }
    }
    // Non-divisible constant (`bytes = 257`, step `4` => `65` turns, `stays = 63`): turn `64` must still execute.
    {
        var b = try ssa.SsaBuilder.init(a, "bottom_nondiv_const", &.{.ptr}, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const dst = try b.param(0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const next = try b.add(i, try b.constU64(4));
        try b.store32(try b.add(dst, i), try b.constU64(0x55667788), 0);
        try b.writeVar(0, head, next);
        try b.branch(try b.cmp(.cmp_ult, next, try b.constU64(257)), head, exit);
        b.switchToBlock(exit);
        try b.ret(null);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("pipeline.zig").optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);
        try t.expect(mem.findScalar(ssa.Op, f.insts.items(.op), .store128) != null);
        var vm = ssa.Interp.init(a, &m, .{ .fuel = 100_000 });
        const slot_a: ssa.Interp.Value = .{ .slot = try vm.allocate(264, 16) };
        const slot_b: ssa.Interp.Value = .{ .slot = try vm.allocate(264, 16) };
        try vm.store(slot_a, 260, 4, .{ .word = 0xcafebabe });
        try vm.store(slot_b, 260, 4, .{ .word = 0xcafebabe });
        _ = try vm.call(orig_id, &.{slot_a});
        _ = try vm.call(opt_id, &.{slot_b});
        for (0..66) |w| {
            const off: u32 = @intCast(w * 4);
            try t.expectEqual(
                try (try vm.load(slot_a, off, 4)).bits(),
                try (try vm.load(slot_b, off, 4)).bits(),
            );
        }
    }
    // Dynamic length with inverted exit (`!stays`), plus live-out value guard (keeps SSA dominance intact).
    for ([_]bool{ false, true }) |live_out| {
        var b = try ssa.SsaBuilder.init(a, "bottom_dyn_inv", &.{ .ptr, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const dst = try b.param(0);
        const bytes = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const next = try b.add(i, try b.constU64(4));
        try b.store32(try b.add(dst, i), try b.constU64(0x99aabbcc), 0);
        try b.writeVar(0, head, next);
        try b.branch(try b.cmp(.cmp_ule, bytes, next), exit, head);
        b.switchToBlock(exit);
        try b.ret(if (live_out) next else try b.constU64(0));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("pipeline.zig").optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);
        try t.expect(mem.findScalar(ssa.Op, f.insts.items(.op), .store128) != null);
        for ([_]u64{ 1, 4, 16, 64, 256, 257, 260, 300 }) |n| {
            var vm = ssa.Interp.init(a, &m, .{ .fuel = 100_000 });
            const slot_a: ssa.Interp.Value = .{ .slot = try vm.allocate(320, 16) };
            const slot_b: ssa.Interp.Value = .{ .slot = try vm.allocate(320, 16) };
            for (0..80) |w| {
                const off: u32 = @intCast(w * 4);
                try vm.store(slot_a, off, 4, .{ .word = 0xdead0000 + w });
                try vm.store(slot_b, off, 4, .{ .word = 0xdead0000 + w });
            }
            const r_a = try (try vm.call(orig_id, &.{ slot_a, .{ .word = n } })).bits();
            const r_b = try (try vm.call(opt_id, &.{ slot_b, .{ .word = n } })).bits();
            try t.expectEqual(r_a, r_b);
            for (0..80) |w| {
                const off: u32 = @intCast(w * 4);
                try t.expectEqual(
                    try (try vm.load(slot_a, off, 4)).bits(),
                    try (try vm.load(slot_b, off, 4)).bits(),
                );
            }
        }
    }
    // Descending bottom-tested copy on an exact multiple (`256` bytes = `64` u32s): scalar tail folds away.
    {
        var b = try ssa.SsaBuilder.init(a, "bottom_down_copy", &.{ .ptr, .ptr }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const dst = try b.param(0);
        const src = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const next = try b.add(i, try b.constU64(4));
        const off_v = try b.sub(try b.constU64(256), next);
        const val = try b.load32(try b.add(src, off_v), 0);
        try b.store32(try b.add(dst, off_v), val, 0);
        try b.writeVar(0, head, next);
        try b.branch(try b.cmp(.cmp_ult, next, try b.constU64(256)), head, exit);
        b.switchToBlock(exit);
        try b.ret(null);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("pipeline.zig").optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);
        try t.expect(mem.findScalar(ssa.Op, f.insts.items(.op), .store128) != null);
        // Verify bit-exact results for both disjoint and overlapping (`src < dst`) buffers.
        for ([_]u32{ 0, 12, 260 }) |delta| {
            var vm = ssa.Interp.init(a, &m, .{ .fuel = 100_000 });
            const buf_a: ssa.Interp.Value = .{ .slot = try vm.allocate(540, 16) };
            const buf_b: ssa.Interp.Value = .{ .slot = try vm.allocate(540, 16) };
            for (0..135) |w| {
                const off: u32 = @intCast(w * 4);
                try vm.store(buf_a, off, 4, .{ .word = 0x10000000 + w * 17 });
                try vm.store(buf_b, off, 4, .{ .word = 0x10000000 + w * 17 });
            }
            var dst_a = buf_a;
            dst_a.slot.off += delta;
            var dst_b = buf_b;
            dst_b.slot.off += delta;
            _ = try vm.call(orig_id, &.{ dst_a, buf_a });
            _ = try vm.call(opt_id, &.{ dst_b, buf_b });
            for (0..135) |w| {
                const off: u32 = @intCast(w * 4);
                try t.expectEqual(
                    try (try vm.load(buf_a, off, 4)).bits(),
                    try (try vm.load(buf_b, off, 4)).bits(),
                );
            }
        }
    }
    // Unused trapping `udiv` in a bottom-tested loop must refuse vectorization so writes cannot run before `denom == 0`.
    {
        var b = try ssa.SsaBuilder.init(a, "bottom_dead_udiv", &.{ .ptr, .u64 }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const dst = try b.param(0);
        const denom = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const next = try b.add(i, try b.constU64(4));
        _ = try b.udiv(try b.constU64(1), denom);
        try b.store32(try b.add(dst, i), try b.constU64(0x22334455), 0);
        try b.writeVar(0, head, next);
        try b.branch(try b.cmp(.cmp_ult, next, try b.constU64(256)), head, exit);
        b.switchToBlock(exit);
        try b.ret(null);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("pipeline.zig").optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);
        try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, f.insts.items(.op), .store128));
        try t.expect(mem.findScalar(ssa.Op, f.insts.items(.op), .udiv) != null);
        var vm_a = ssa.Interp.init(a, &m, .{ .fuel = 100_000 });
        var vm_b = ssa.Interp.init(a, &m, .{ .fuel = 100_000 });
        const slot_a: ssa.Interp.Value = .{ .slot = try vm_a.allocate(256, 16) };
        const slot_b: ssa.Interp.Value = .{ .slot = try vm_b.allocate(256, 16) };
        for (0..64) |w| {
            const off: u32 = @intCast(w * 4);
            try vm_a.store(slot_a, off, 4, .{ .word = 0xfeed0000 + w });
            try vm_b.store(slot_b, off, 4, .{ .word = 0xfeed0000 + w });
        }
        try t.expectError(error.Unknown, vm_a.call(orig_id, &.{ slot_a, .{ .word = 0 } }));
        try t.expectError(error.Unknown, vm_b.call(opt_id, &.{ slot_b, .{ .word = 0 } }));
        try t.expectEqual(ssa.Op.udiv, vm_a.stopped.?);
        try t.expectEqual(ssa.Op.udiv, vm_b.stopped.?);
        for (0..64) |w| {
            const off: u32 = @intCast(w * 4);
            try t.expectEqual(
                try (try vm_a.load(slot_a, off, 4)).bits(),
                try (try vm_b.load(slot_b, off, 4)).bits(),
            );
        }
    }
    // Algebraically canceled load (`x - x`) must fall back to non-direct exit so the scalar tail preserves the load.
    {
        var b = try ssa.SsaBuilder.init(a, "bottom_canceled_load", &.{ .ptr, .ptr }, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const dst = try b.param(0);
        const src = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        const next = try b.add(i, try b.constU64(4));
        const val = try b.load32(try b.add(src, i), 0);
        const zero_val = try b.sub(val, val);
        try b.store32(try b.add(dst, i), zero_val, 0);
        try b.writeVar(0, head, next);
        try b.branch(try b.cmp(.cmp_ult, next, try b.constU64(256)), head, exit);
        b.switchToBlock(exit);
        try b.ret(null);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const orig_id = try m.addFunction(a, try b.finish());
        const opt_id = try m.addFunction(a, try m.functions.items[orig_id].clone(a));
        const f = &m.functions.items[opt_id];
        _ = try @import("pipeline.zig").optimizeFunc(a, f);
        try ssa.validateFunc(a, f, null);
        // The load must remain in the scalar tail (`load32` still present).
        try t.expect(mem.findScalar(ssa.Op, f.insts.items(.op), .load32) != null);
    }
}
