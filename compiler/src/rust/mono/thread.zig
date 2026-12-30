//! Follows what the compiler itself put into a graph: the state of a walk and the tag of what its `next` returns. Both
//! are written as constants and tested soon after, so a block is copied for each value that comes to it, and the tests
//! go. What stays is a loop with the body in it.
//!
//! This keeps the meaning, whatever is copied: a copy of a block does what the block does, and a test is left out only
//! on a way on which its value is known. Where too many copies would be made, nothing is known and the test stays.
const std = @import("std");
const g = @import("../flow/graph.zig");
const numbers = @import("../types/numbers.zig");
const graft = @import("graft.zig");
const A = std.mem.Allocator;
const Host = graft.Host;
const index = graft.index;
const ArrayList = std.ArrayList;
const DynamicBitSetUnmanaged = std.DynamicBitSetUnmanaged;

/// Where a loop goes on when its walk yields.
pub const Turn = struct {
    state: g.Local,
    /// The first block of the walk's function, which tests the state, and the one behind its call.
    entry: g.Block,
    after: ?g.Block,
    /// In how many places the walk yields.
    yields: u32,
    /// The states from here on are those of a walk that yielded.
    fixed: u32,
};

pub const limits = struct {
    /// The locals that are followed at once. Each is one bit.
    pub const followed = 64;
    /// The copies of one block.
    pub const copies = 16;
    /// The statements that copies of a loop's body may add. A larger body stays one, and the walk keeps its state.
    pub const body = 96;
};

/// What is known of one local.
const Fact = packed struct(u64) {
    value: u32 = 0,
    kind: enum(u32) { nothing, number, variant, tag_of_variant } = .nothing,

    const none: Fact = .{};
};

const Slots = struct {
    of: []u8,
    locals: []const g.Local,
    const no: u8 = 255;

    fn get(s: Slots, l: g.Local) ?u8 {
        const i = @backingInt(l);
        if (i >= s.of.len or s.of[i] == no) return null;
        return s.of[i];
    }

    fn whole(s: Slots, p: g.Place) ?u8 {
        return if (p.path.len == 0) s.get(p.local) else null;
    }
};

/// `answers` are the locals that hold what a `next` gave.
pub fn run(h: *Host, turns: []const Turn, answers: []const g.Local) !void {
    const slots = try choose(h, turns, answers);
    if (slots.locals.len == 0) return;
    var t: Threads = .{
        .h = h,
        .slots = slots,
        .wanted = try wanted(h, slots),
        .made = try h.a.alloc(u8, h.blocks.items.len),
        .most = 4 * h.blocks.items.len + 1024,
    };
    @memset(t.made, 0);
    t.forget = try h.a.alloc(u64, h.blocks.items.len);
    @memset(t.forget, 0);
    t.fixed = try h.a.alloc(u32, slots.locals.len);
    @memset(t.fixed, 0);
    for (turns) |turn| {
        const after = turn.after orelse continue;
        if (turn.yields < 2 or (turn.yields - 1) *| try size(h, after, turn.entry) <= limits.body) continue;
        const slot = slots.get(turn.state) orelse continue;
        t.forget[@backingInt(after)] |= @as(u64, 1) << @intCast(slot);
        t.fixed[slot] = turn.fixed;
    }
    try t.all();
    try sweep(h, slots);
    try unwrap(h, answers);
}

/// A state is only ever read and written whole. An answer can be followed if nothing borrows it whole, and so can each
/// local that takes the tag of one.
fn choose(h: *Host, turns: []const Turn, answers: []const g.Local) !Slots {
    const a = h.a;
    const of = try a.alloc(u8, h.locals.items.len);
    @memset(of, Slots.no);
    const Lent = struct {
        lent: DynamicBitSetUnmanaged,
        b: *const g.Body,

        pub fn at(s: *@This(), p: g.Place, how: graft.How) !void {
            if (how != .borrow) return;
            const steps = s.b.projection(p);
            // Who borrows what is in a variant cannot change which variant it is.
            if (steps.len == 0 or steps[0] != .downcast and steps[0] != .deref) s.lent.set(@backingInt(p.local));
        }
    };
    const b = h.view();
    var lent: Lent = .{ .b = &b, .lent = try .initEmpty(a, h.locals.items.len) };
    for (h.blocks.items) |block| {
        for (h.list(block.statements)) |st| try graft.visit(&b, st, &lent);
        try graft.visit(&b, block.terminator, &lent);
    }
    var found: ArrayList(g.Local) = .empty;
    const Add = struct {
        fn one(to: *ArrayList(g.Local), all: []u8, bad: *const DynamicBitSetUnmanaged, gpa: A, l: g.Local) !void {
            const i = @backingInt(l);
            // The return place is read by whoever called, which no statement shows.
            if (l == .ret or all[i] != Slots.no or bad.isSet(i) or to.items.len == limits.followed) return;
            all[i] = @intCast(to.items.len);
            try to.append(gpa, l);
        }
    };
    for (turns) |x| try Add.one(&found, of, &lent.lent, a, x.state);
    for (answers) |l| try Add.one(&found, of, &lent.lent, a, l);
    for (h.blocks.items) |block| {
        for (h.list(block.statements)) |st| {
            if (st != .assign or st.assign.value != .discriminant or st.assign.place.path.len != 0) continue;
            const from = st.assign.value.discriminant;
            if (from.path.len == 0 and of[@backingInt(from.local)] != Slots.no) {
                try Add.one(&found, of, &lent.lent, a, st.assign.place.local);
            }
        }
    }
    return .{ .of = of, .locals = found.items };
}

/// For each block, the followed locals whose value something may still test when control enters it. Copies differ only
/// in these.
fn wanted(h: *Host, slots: Slots) ![]const u64 {
    const n = h.blocks.items.len;
    const asks = try h.a.alloc(u64, n);
    const ends = try h.a.alloc(u64, n);
    for (h.blocks.items, asks, ends) |block, *ask, *end| {
        ask.* = 0;
        end.* = 0;
        for (h.list(block.statements)) |st| switch (st) {
            .assign => |x| {
                const from: ?u8 = switch (x.value) {
                    .discriminant => |p| slots.whole(p),
                    .use => |op| if (op == .constant) null else slots.whole(if (op == .copy) op.copy else op.move),
                    else => null,
                };
                if (from) |s| ask.* |= bit(s) & ~end.*;
                if (slots.whole(x.place)) |s| end.* |= bit(s);
            },
            .storage_live, .storage_dead => |l| if (slots.get(l)) |s| {
                end.* |= bit(s);
            },
            else => {},
        };
        if (block.terminator == .switch_int) switch (block.terminator.switch_int.value) {
            .copy, .move => |p| if (slots.whole(p)) |s| {
                ask.* |= bit(s) & ~end.*;
            },
            .constant => {},
        };
    }
    const live = try h.a.dupe(u64, asks);
    const Join = struct {
        live: []const u64,
        sum: u64 = 0,

        fn each(j: *@This(), to: g.Block) A.Error!void {
            j.sum |= j.live[@backingInt(to)];
        }
    };
    var changed = true;
    while (changed) {
        changed = false;
        var i = n;
        while (i != 0) {
            i -= 1;
            var join: Join = .{ .live = live };
            try graft.successors(h.targets.items, h.blocks.items[i].terminator, &join, Join.each);
            const next = asks[i] | (join.sum & ~ends[i]);
            if (next == live[i]) continue;
            live[i] = next;
            changed = true;
        }
    }
    return live;
}

fn bit(slot: u8) u64 {
    return @as(u64, 1) << @intCast(slot);
}

/// The statements that run from `from` until control comes to `end`.
fn size(h: *Host, from: g.Block, end: g.Block) !u32 {
    var seen: DynamicBitSetUnmanaged = try .initEmpty(h.a, h.blocks.items.len);
    const Walk = struct {
        a: A,
        seen: *DynamicBitSetUnmanaged,
        work: ArrayList(g.Block) = .empty,

        fn each(w: *@This(), to: g.Block) A.Error!void {
            if (w.seen.isSet(@backingInt(to))) return;
            w.seen.set(@backingInt(to));
            try w.work.append(w.a, to);
        }
    };
    var walk: Walk = .{ .a = h.a, .seen = &seen };
    seen.set(@backingInt(end));
    if (from == end) return 0;
    seen.set(@backingInt(from));
    try walk.work.append(h.a, from);
    var n: u32 = 0;
    while (walk.work.pop()) |b| {
        const block = h.blocks.items[@backingInt(b)];
        if (!block.cleanup) n +|= block.statements.len + 1;
        try graft.successors(h.targets.items, block.terminator, &walk, Walk.each);
    }
    return n;
}

const Threads = struct {
    h: *Host,
    slots: Slots,
    wanted: []const u64,
    /// The copies made of each block.
    made: []u8,
    /// The blocks that may be made before nothing is known any more.
    most: usize,
    forget: []u64 = &.{},
    fixed: []u32 = &.{},
    ids: std.StringHashMapUnmanaged(u32) = .empty,
    nodes: ArrayList(Node) = .empty,

    const Node = struct { block: g.Block, facts: []const Fact };

    fn all(t: *Threads) !void {
        const h = t.h;
        const nothing = try h.a.alloc(Fact, t.slots.locals.len);
        @memset(nothing, Fact.none);
        _ = try t.enter(.entry, nothing);
        var blocks: ArrayList(g.BlockInfo) = .empty;
        const facts = try h.a.alloc(Fact, nothing.len);
        var i: usize = 0;
        while (i < t.nodes.items.len) : (i += 1) {
            const node = t.nodes.items[i];
            @memcpy(facts, node.facts);
            var block = h.blocks.items[@backingInt(node.block)];
            for (h.list(block.statements)) |st| t.learn(st, facts);
            block.terminator = try t.leave(block.terminator, facts);
            try blocks.append(h.a, block);
        }
        h.blocks = blocks;
    }

    fn enter(t: *Threads, to: g.Block, facts: []const Fact) !g.Block {
        const a = t.h.a;
        const i = @backingInt(to);
        const mine = try a.dupe(Fact, facts);
        for (mine, 0..) |*fact, s| {
            const of = bit(@intCast(s));
            if (t.wanted[i] & of == 0 or t.forget[i] & of != 0 and fact.kind == .number and fact.value >= t.fixed[s]) {
                fact.* = .none;
            }
        }
        if (t.made[i] >= limits.copies or t.nodes.items.len >= t.most) @memset(mine, Fact.none);
        const name = try a.alloc(u8, 4 + 8 * mine.len);
        std.mem.writeInt(u32, name[0..4], i, .little);
        @memcpy(name[4..], std.mem.sliceAsBytes(mine));
        const slot = try t.ids.getOrPut(a, name);
        if (!slot.found_existing) {
            slot.value_ptr.* = try index(t.nodes.items.len);
            try t.nodes.append(a, .{ .block = to, .facts = mine });
            t.made[i] +|= 1;
        }
        return @fromBackingInt(slot.value_ptr.*);
    }

    fn known(t: *const Threads, op: g.Operand, facts: []const Fact) Fact {
        const p = switch (op) {
            .copy, .move => |p| p,
            .constant => |k| {
                if (k.value != .term or t.h.ts.tag(k.value.term) != .ct_int) return .none;
                const n = t.h.ts.get(k.value.term).ct_int;
                // As a target has it.
                const low = numbers.lowBits(t.h.ts, n.ty, numbers.bitsOf(n));
                return .{ .kind = .number, .value = std.math.cast(u32, low) orelse return .none };
            },
        };
        return if (t.slots.whole(p)) |s| facts[s] else .none;
    }

    fn learn(t: *const Threads, st: g.Statement, facts: []Fact) void {
        switch (st) {
            .assign => |x| {
                const s = t.slots.get(x.place.local) orelse return;
                if (x.place.path.len != 0) {
                    // What is in a variant says nothing about which one it is.
                    if (t.h.projections.items[x.place.path.start] != .downcast) facts[s] = .none;
                    return;
                }
                facts[s] = switch (x.value) {
                    .use => |op| t.known(op, facts),
                    .aggregate => |made| if (made.kind == .adt)
                        .{ .kind = .variant, .value = made.kind.adt.variant }
                    else
                        .none,
                    .discriminant => |p| if (t.slots.whole(p)) |from|
                        if (facts[from].kind == .variant)
                            .{ .kind = .tag_of_variant, .value = facts[from].value }
                        else
                            .none
                    else
                        .none,
                    else => .none,
                };
            },
            .set_discriminant => |x| if (t.slots.get(x.place.local)) |s| {
                facts[s] = if (x.place.path.len == 0) .{ .kind = .variant, .value = x.variant } else .none;
            },
            .storage_live, .storage_dead => |l| if (t.slots.get(l)) |s| {
                facts[s] = .none;
            },
            else => {},
        }
    }

    fn leave(t: *Threads, term: g.Terminator, facts: []Fact) !g.Terminator {
        var out = term;
        switch (out) {
            .goto => |*to| to.* = try t.enter(to.*, facts),
            .switch_int => |*x| {
                const targets = t.h.targets.items[x.targets.start..][0..x.targets.len];
                const fact = t.known(x.value, facts);
                const tests = fact.kind == .tag_of_variant and x.names == .variants or
                    fact.kind == .number and x.names == .values;
                if (tests) {
                    const to = for (targets) |target| {
                        if (target.value == fact.value) break target.block;
                    } else x.otherwise orelse return .unreachable_;
                    return .{ .goto = try t.enter(to, facts) };
                }
                const from = x.targets.start;
                x.targets.start = try index(t.h.targets.items.len);
                for (0..x.targets.len) |i| {
                    // `enter` can add no target, but this list can move.
                    const target = t.h.targets.items[from + i];
                    try t.h.targets.append(t.h.a, .{
                        .value = target.value,
                        .block = try t.enter(target.block, facts),
                    });
                }
                if (x.otherwise) |to| x.otherwise = try t.enter(to, facts);
            },
            .call => |*x| {
                if (t.slots.get(x.dest.local)) |s| facts[s] = .none;
                if (x.target) |to| x.target = try t.enter(to, facts);
                try t.unwind(&x.unwind, facts);
            },
            inline .drop, .assert => |*x| {
                x.target = try t.enter(x.target, facts);
                try t.unwind(&x.unwind, facts);
            },
            .return_, .tail_call, .unwind_resume, .unwind_terminate, .unreachable_ => {},
            .yield, .canceled, .false_edge, .false_unwind => return error.InvalidLoweredTerminator,
        }
        return out;
    }

    fn unwind(t: *Threads, u: *g.Unwind, facts: []const Fact) !void {
        if (u.* == .cleanup) u.cleanup = try t.enter(u.cleanup, facts);
    }
};

/// Leaves out each write of a followed local that nothing reads any more. What such a write computes has no effect.
fn sweep(h: *Host, slots: Slots) !void {
    const Used = struct {
        bits: DynamicBitSetUnmanaged,
        more: bool = false,

        pub fn at(s: *@This(), p: g.Place, how: graft.How) !void {
            if (how == .live or how == .dead or s.bits.isSet(@backingInt(p.local))) return;
            s.bits.set(@backingInt(p.local));
            s.more = true;
        }
    };
    var used: Used = .{ .bits = try .initEmpty(h.a, h.locals.items.len) };
    while (true) {
        used.more = false;
        const b = h.view();
        for (h.blocks.items) |block| {
            for (h.list(block.statements)) |st| {
                if (own(slots, st)) |l| {
                    if (used.bits.isSet(@backingInt(l))) try graft.reads(&b, st.assign.value, &used);
                } else try graft.visit(&b, st, &used);
            }
            try graft.visit(&b, block.terminator, &used);
        }
        if (!used.more) break;
    }
    var kept: ArrayList(g.Statement) = .empty;
    for (h.blocks.items) |*block| {
        const start = try index(kept.items.len);
        for (h.list(block.statements)) |st| {
            const l = own(slots, st) orelse switch (st) {
                .storage_live, .storage_dead => |l| if (slots.get(l) != null) l else null,
                else => null,
            };
            if (l) |x| if (!used.bits.isSet(@backingInt(x))) continue;
            try kept.append(h.a, st);
        }
        block.statements = .{ .start = start, .len = (try index(kept.items.len)) - start };
    }
    h.statements = kept;
}

fn own(slots: Slots, st: g.Statement) ?g.Local {
    if (st != .assign) return null;
    return if (slots.whole(st.assign.place) != null) st.assign.place.local else null;
}

/// An answer that nobody asks for its tag any more is only its value. So a loop has no `Option` in it.
fn unwrap(h: *Host, answers: []const g.Local) !void {
    for (answers, 0..) |l, n| {
        if (std.mem.findScalar(g.Local, answers[0..n], l) != null) continue;
        try unwrapOne(h, l);
    }
}

fn unwrapOne(h: *Host, answer: g.Local) !void {
    if (@backingInt(answer) <= h.b.args) return;
    const b = h.view();
    var value: ?@import("../types/ty.zig").Ty = null;
    const Check = struct {
        b: *const g.Body,
        answer: g.Local,
        ok: bool = true,

        pub fn at(s: *@This(), p: g.Place, how: graft.How) !void {
            if (p.local != s.answer or how == .live or how == .dead) return;
            const steps = s.b.projection(p);
            if (steps.len < 2 or steps[0] != .downcast or steps[1] != .field or steps[1].field.index != 0) s.ok = false;
        }
    };
    var check: Check = .{ .b = &b, .answer = answer };
    for (h.blocks.items) |block| {
        for (h.list(block.statements)) |st| {
            if (st == .assign and st.assign.place.local == answer and st.assign.place.path.len == 0) {
                if (st.assign.value != .aggregate or st.assign.value.aggregate.fields.len > 1) return;
                const fields = st.assign.value.aggregate.fields;
                if (fields.len == 0) continue;
                const t = try g.operandType(h.ts, b.locals, b.projections, b.operands[fields.start]);
                if (value != null and value.? != t) return;
                value = t;
                try graft.reads(&b, st.assign.value, &check);
            } else try graft.visit(&b, st, &check);
        }
        try graft.visit(&b, block.terminator, &check);
        if (!check.ok) return;
    }
    const t = value orelse return;
    const Alone = struct {
        answer: g.Local,
        value: g.Local,

        pub fn at(m: @This(), p: g.Place) !g.Place {
            if (p.local != m.answer) return p;
            // Storage of the whole. Its value has the same.
            if (p.path.len == 0) return .of(m.value);
            return .{ .local = m.value, .path = .{ .start = p.path.start + 2, .len = p.path.len - 2 } };
        }
    };
    const payload = try h.local(t, h.locals.items[@backingInt(answer)].origin);
    var m: graft.Change(Alone) = .{ .h = h, .of = .{ .answer = answer, .value = payload } };
    var kept: ArrayList(g.Statement) = .empty;
    for (h.blocks.items) |*block| {
        const start = try index(kept.items.len);
        for (h.list(block.statements)) |st| {
            if (st == .assign and st.assign.place.local == answer and st.assign.place.path.len == 0) {
                const fields = st.assign.value.aggregate.fields;
                if (fields.len == 0) continue;
                const op = try h.operands.items[fields.start].at(&m);
                try kept.append(h.a, .{ .assign = .{ .place = .of(payload), .value = .{ .use = op } } });
            } else try kept.append(h.a, try graft.mapStatement(&m, st));
        }
        block.statements = .{ .start = start, .len = (try index(kept.items.len)) - start };
        block.terminator = if (block.terminator == .tail_call)
            block.terminator
        else
            try graft.mapTerminator(&m, block.terminator);
    }
    h.statements = kept;
}
