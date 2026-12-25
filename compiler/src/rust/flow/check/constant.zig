//! What a body that runs while compiling may not do with a value: run a destructor that only exists at run time
//! (E0493), and leave in a constant a borrow through which something could change (E0492, E0764).
//! Types alone refuse too much: `None::<Vec<u8>>` owes nothing. So each local remembers whether the values that
//! reached it could owe a drop or hold a cell, by the rules of rustc's const qualification, also where they are coarse.
const std = @import("std");
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const types = @import("../../types/mod.zig");
const IdMap = @import("../../map.zig").Map;
const Fault = @import("../fault.zig").Fault;
const Facts = @import("../build/facts.zig").Facts;
const Order = @import("../order.zig").Order;
const Work = @import("../order.zig").Work;
const States = @import("../states.zig").States;
const Keeps = @import("../../types/query.zig").Keeps;
const meta = std.meta;

const Word = struct {
    drop: u64 = 0,
    stuck: u64 = 0,
    cell: u64 = 0,
    /// Has storage, maybe.
    live: u64 = 0,

    pub fn join(to: *Word, from: Word) bool {
        const old = to.*;
        inline for (comptime meta.fieldNames(Word)) |name| @field(to, name) |= @field(from, name);
        return !meta.eql(old, to.*);
    }
};
/// Owes a drop, owes one that cannot run while compiling, can change behind a shared reference.
const Trait = meta.FieldEnum(Keeps);

pub const Pass = enum { built, elaborated };

/// Whether drops are judged once those that never run are gone. A function that the library promises as const to every
/// program must not depend on that, unless it says so.
fn precise(q: anytype, d: @import("../../ids.zig").Def) !bool {
    const data = @import("../../items/data.zig");
    const name = "const_precise_live_drops";
    if (!try q.enables(d, name)) return false;
    if (!try q.enables(d, "staged_api") or data.lists(q, d, "rustc_allow_const_fn_unstable", name)) return true;
    return !data.hasAttribute(q, d, .rustc_const_stable) and !data.hasAttribute(q, d, .rustc_const_stable_indirect);
}

pub fn check(a: std.mem.Allocator, ts: ty.Types, q: anytype, known: Facts, b: *g.Body, pass: Pass) !?Fault {
    const owner = b.owner;
    const kind = q.kind(owner);
    const constant = switch (kind) {
        .const_, .assoc_const, .static, .anon_const => true,
        // The body of a closure has the owner of its own.
        .fn_, .assoc_fn => if (try @import("../../types/solve/builtin.zig").constBody(q, owner)) false else return null,
        else => return null,
    };
    const late = try precise(q, owner);
    if (pass == .elaborated and !late) return null;

    var facts = known.apart();
    var table = types.infer.Table.init(a, ts, owner.owner());
    table.erased = true;
    var solver = types.solve.Solver(@TypeOf(q)).init(
        q,
        &table,
        known.cache orelse return error.MissingSolverCache,
        .no_args,
    );
    for (b.locals) |l| {
        if (ts.flags(l.ty).has_param) {
            solver.env = try @import("../build/facts.zig").copyBounds(&facts, a, ts, q, owner);
            break;
        }
    }
    var c: Check(@TypeOf(q)) = .{
        .a = a,
        .ts = ts,
        .b = b,
        .around = &known,
        .facts = &facts,
        .solver = &solver,
        .states = undefined,
        .constant = constant and pass == .built,
        .drops = late == (pass == .elaborated),
        .elaborated = pass == .elaborated,
        .destructs = try q.enables(owner, "const_destruct"),
        .open = kind == .static and q.node(owner).item_static.flags.is_mut,
        .condition = if (constant) .const_ else .maybe,
    };
    if (!constant) for (b.blocks) |block| {
        if (!block.cleanup and block.terminator == .drop and try c.ends(block.terminator.drop.place, true)) break;
    } else return null;

    c.states = try .init(a, b.blocks.len, b.locals.len / 64 + 1);
    defer c.states.deinit();
    const order: Order = try .init(a, b);
    defer order.deinit(a);
    const seen = try a.alloc(bool, order.blocks.len);
    defer a.free(seen);
    @memset(seen, false);
    var work: Work = try .init(a, order.blocks.len, .forward);
    defer work.deinit(a);

    for (0..b.locals.len) |i| c.word(@fromBackingInt(@intCast(i))).live |= bit(@fromBackingInt(@intCast(i)));
    for (b.statements) |st| {
        if (st == .storage_live) {
            c.word(st.storage_live).live &= ~bit(st.storage_live);
        }
    }
    for (1..b.args + 1) |i| try c.assign(.of(@fromBackingInt(@intCast(i))), null);
    _ = try c.states.join(0);
    seen[0] = true;
    work.put(0);
    while (work.pop()) |at| {
        const id = order.blocks[at];
        c.states.load(@backingInt(id));
        try c.block(id);
        var next: @import("../order.zig").Next = .of(b, id);
        while (next.next()) |to| {
            // Nothing unwinds while compiling.
            if (b.blocks[@backingInt(to)].cleanup) continue;
            const position = order.at[@backingInt(to)];
            const changed = try c.states.join(@backingInt(to));
            if (changed or !seen[position]) work.put(position);
            seen[position] = true;
        }
    }
    // What the constant keeps can have storage where it returns.
    c.kept = try a.alloc(u64, b.locals.len / 64 + 1);
    @memset(c.kept, 0);
    var keeps: ?Keeps = null;
    if (c.constant) {
        for (order.blocks, seen) |id, met| {
            if (met and b.blocks[@backingInt(id)].terminator == .return_) {
                c.states.load(@backingInt(id));
                try c.block(id);
                for (c.kept, 0..) |*k, i| k.* |= c.states.get(i).live;
                const end = c.word(.ret);
                if (keeps == null) keeps = .{ .drop = false, .stuck = false, .cell = false };
                inline for (comptime meta.fieldNames(Keeps)) |name| {
                    @field(keeps.?, name) = @field(keeps.?, name) or @field(end, name) & 1 != 0;
                }
            }
        }
    }
    if (c.constant) b.keeps = keeps orelse .{};
    c.reporting = true;
    for (order.blocks, seen) |id, met| {
        if (met) {
            c.states.load(@backingInt(id));
            try c.block(id);
            if (c.fault) |f| return f;
        }
    }
    return null;
}

fn bit(l: g.Local) u64 {
    return @as(u64, 1) << @truncate(@backingInt(l));
}

fn Check(comptime Q: type) type {
    return struct {
        const C = @This();
        a: std.mem.Allocator,
        ts: ty.Types,
        b: *const g.Body,
        /// What the whole body knows, which only its maker writes, and what this check learns.
        around: *const Facts,
        facts: *Facts,
        solver: *types.solve.Solver(Q),
        states: States(Word),
        /// Of a constant or static, whose borrows are judged.
        constant: bool,
        drops: bool,
        elaborated: bool,
        /// Whether a destructor may run here at all.
        destructs: bool,
        /// Of a `static mut`.
        open: bool,
        condition: ty.Constness,
        kept: []u64 = &.{},
        /// A pointer that can give the local such a value was made in this block, so a move does not empty it. rustc
        /// loses this at most edges between blocks, and programs rely on that, so here no edge has it: a value that
        /// was moved out runs no destructor.
        lent: [2]IdMap(g.Local, void) = @splat(.empty),
        reporting: bool = false,
        fault: ?Fault = null,
        known: [3]IdMap(ty.Ty, bool) = @splat(.empty),

        fn word(c: *C, l: g.Local) *Word {
            return c.states.at(@backingInt(l) / 64);
        }

        fn has(c: *C, comptime trait: Trait, l: g.Local) bool {
            return @field(c.states.get(@backingInt(l) / 64), @tagName(trait)) & bit(l) != 0;
        }

        fn place(c: *C, p: g.Place) !ty.Ty {
            return g.placeType(c.ts, c.b.locals, c.b.projections, p);
        }

        /// Whether some value of the type owes a drop that cannot run here, or can change behind a shared reference.
        fn byType(c: *C, comptime trait: Trait, whole: ty.Ty) anyerror!bool {
            const t = try types.fold.erase(c.ts, whole);
            const slot = try c.known[@backingInt(trait)].getOrPut(c.a, t);
            if (slot.found_existing) return slot.value_ptr.*;
            slot.value_ptr.* = false;
            const answer = switch (trait) {
                .drop => try c.owes(t),
                // Where no destructor may run, and nothing outlives the body, nobody asks which could.
                .stuck => (c.destructs or c.constant) and try c.byType(.drop, t) and !try c.destroys(t),
                .cell => blk: {
                    if (c.ts.tag(t) == .prim) break :blk false;
                    const freeze = c.solver.q.lang(.freeze) orelse break :blk c.solver.q.lang(.unsafe_cell) != null;
                    break :blk (try c.solver.require(freeze, t)).status != .yes;
                },
            };
            c.known[@backingInt(trait)].getPtr(t).?.* = answer;
            return answer;
        }

        fn owes(c: *C, t: ty.Ty) anyerror!bool {
            const mode = switch (c.ts.get(t)) {
                .slice => |x| return c.byType(.drop, x.elem),
                .prim => return false,
                else => c.around.behavior.get(t) orelse
                    try c.facts.classify(c.solver, t, 0) orelse
                    return c.facts.unknown(c.ts, t),
            };
            return mode == .drop;
        }

        /// Whether evaluation can run the drop. A type that owns more of itself, as `struct R(Vec<R>)`, has no proof of
        /// it, and that is a no, as for rustc.
        fn destroys(c: *C, t: ty.Ty) anyerror!bool {
            const destruct = c.solver.q.lang(.destruct) orelse return false;
            const args = try c.ts.list(&.{.of(.ty, t)});
            const goal = try c.ts.make(.{ .is_trait = .{
                .regions = 0,
                .args = args,
                .trait = destruct,
                .constness = c.condition,
                .polarity = .positive,
            } });
            const answer = c.solver.prove(goal) catch |err| return if (err == error.ConstCoroutineDrop) false else err;
            return switch (answer.status) {
                .yes => true,
                .no, .ambiguous => false,
                .overflow => error.GapConstantDrop,
            };
        }

        /// Whether the value in a place can be such a one.
        fn holds(c: *C, comptime trait: Trait, p: g.Place) anyerror!bool {
            var i = p.path.len;
            const steps = c.b.projection(p);
            while (i != 0) {
                i -= 1;
                if (steps[i] == .index and c.has(trait, steps[i].index)) return true;
                if (!try c.byType(
                    trait,
                    try c.place(.{ .local = p.local, .path = .{ .start = p.path.start, .len = i + 1 } }),
                )) {
                    return false;
                }
                if (steps[i] == .deref) return true;
            }
            return c.has(trait, p.local);
        }

        fn operand(c: *C, comptime trait: Trait, op: g.Operand) anyerror!bool {
            const constant = switch (op) {
                inline .copy, .move => |p| return c.holds(trait, p),
                .constant => |x| x,
            };
            if (!try c.byType(trait, constant.ty)) return false;
            if (constant.value != .item or constant.value.item.promoted != null) return true;
            const d = constant.value.item.def;
            const q = c.solver.q;
            // What a trait's constant is depends on the impl.
            if (q.kind(d) == .assoc_const and q.kind(q.parent(d) orelse return error.MissingConstantOwner) == .trait) {
                return true;
            }
            return @field(try q.keeps(d), @tagName(trait));
        }

        fn value(c: *C, comptime trait: Trait, v: g.Rvalue) anyerror!bool {
            switch (v) {
                inline .use => |op| return c.operand(trait, op),
                inline .unary, .cast, .repeat => |x| return c.operand(trait, x.value),
                inline .binary, .checked, .unchecked => |x| return try c.operand(trait, x.lhs) or
                    try c.operand(trait, x.rhs),
                .discriminant => |p| return c.holds(trait, p),
                inline .ref, .raw_ref => |x| {
                    // `&*r` is a copy of `r`.
                    const steps = c.b.projection(x.place);
                    if (steps.len != 0 and steps[steps.len - 1] == .deref) {
                        const base: g.Place = .{
                            .local = x.place.local,
                            .path = .{ .start = x.place.path.start, .len = x.place.path.len - 1 },
                        };
                        if (c.ts.tag(try c.place(base)) == .ref) return c.holds(trait, base);
                    }
                    return c.holds(trait, x.place);
                },
                .aggregate => |x| {
                    if (x.kind == .adt) {
                        const info = try c.solver.q.adt(x.kind.adt.def);
                        const itself = switch (trait) {
                            .cell => info.flags.unsafe_cell,
                            .drop, .stuck => try c.destructor(x.kind.adt.def, x.kind.adt.args),
                        };
                        if (itself or info.kind == .union_) {
                            if (try c.byType(
                                trait,
                                try c.ts.make(.{ .adt = .{ .def = x.kind.adt.def, .args = x.kind.adt.args } }),
                            )) {
                                return true;
                            }
                        }
                    }
                    for (c.b.operands[x.fields.start..][0..x.fields.len]) |op| {
                        if (try c.operand(trait, op)) return true;
                    }
                    return false;
                },
                .thread_local, .size_of, .align_of, .runtime_check => return false,
            }
        }

        /// Whether a drop of the place is one that cannot run, for the value in it or for any.
        fn ends(c: *C, p: g.Place, any: bool) !bool {
            // What is left of a value taken apart is judged by the value that was there.
            const by = !any and (p.path.len == 0 or c.elaborated and c.direct(p));
            if (c.destructs) {
                return if (by)
                    c.has(.stuck, p.local) and (p.path.len == 0 or try c.byType(.stuck, try c.place(p)))
                else
                    c.byType(.stuck, try c.place(p));
            }
            return if (by)
                c.has(.drop, p.local) and (p.path.len == 0 or try c.byType(.drop, try c.place(p)))
            else
                c.byType(.drop, try c.place(p));
        }

        /// Whether the type has a destructor of its own.
        fn destructor(c: *C, d: @import("../../ids.zig").Def, args: ty.List) !bool {
            const q = c.solver.q;
            var impls = q.implsOf(
                c.solver.table.home,
                q.lang(.drop) orelse return false,
                .of(c.ts, try c.ts.make(.{ .adt = .{ .def = d, .args = args } })),
            );
            return impls.next() != null;
        }

        /// Null: any value of the place's type.
        fn assign(c: *C, p: g.Place, v: ?g.Rvalue) anyerror!void {
            inline for (comptime std.enums.values(Trait)) |trait| {
                const holds_ = if (v) |x| try c.value(trait, x) else try c.byType(trait, try c.place(p));
                try c.mark(trait, p, holds_);
            }
        }

        fn mark(c: *C, comptime trait: Trait, p: g.Place, holds_: bool) anyerror!void {
            var found = holds_;
            const steps = c.b.projection(p);
            for (steps) |step| if (step == .deref) return;
            // Any field of a union is all of them.
            for (0..steps.len) |i| {
                if (found) break;
                const t = try c.place(.{ .local = p.local, .path = .{ .start = p.path.start, .len = @intCast(i) } });
                found = c.ts.tag(t) == .adt and
                    (try c.solver.q.adt(c.ts.get(t).adt.def)).kind == .union_ and
                    try c.byType(trait, t);
            }
            // What was in a local before still counts.
            if (found) @field(c.word(p.local), @tagName(trait)) |= bit(p.local);
        }

        fn moved(c: *C, op: g.Operand) void {
            if (op != .move or op.move.path.len != 0) return;
            const l = op.move.local;
            const w = c.word(l);
            inline for (.{ Trait.drop, Trait.stuck }, &c.lent) |trait, *lent| {
                if (!lent.contains(l)) @field(w, @tagName(trait)) &= ~bit(l);
            }
            w.cell &= ~bit(l);
        }

        fn range(c: *C, r: g.Range) void {
            for (c.b.operands[r.start..][0..r.len]) |op| c.moved(op);
        }

        fn direct(c: *C, p: g.Place) bool {
            for (c.b.projection(p)) |step| if (step == .deref) return false;
            return true;
        }

        /// The place was borrowed so that it can change.
        fn lend(c: *C, p: g.Place) !void {
            if (!c.direct(p)) return;
            try c.assign(p, null);
            const t = try c.place(p);
            inline for (.{ Trait.drop, Trait.stuck }, &c.lent) |trait, *lent| {
                if (try c.byType(trait, t)) try lent.put(c.a, p.local, {});
            }
        }

        fn borrow(c: *C, p: g.Place, changes: bool, origin: @FieldType(Fault, "origin")) !void {
            if (c.constant and
                c.reporting and
                c.fault == null and
                c.direct(p) and
                c.kept[@backingInt(p.local) / 64] & bit(p.local) != 0)
            {
                if (changes) {
                    const tag = c.ts.tag(try c.place(p));
                    if (!c.open or tag != .array and tag != .slice) c.fault = .{ .origin = origin, .code = .kept_mut };
                } else if (try c.holds(.cell, p)) c.fault = .{ .origin = origin, .code = .kept_cell };
            }
        }

        fn block(c: *C, id: g.Block) !void {
            for (&c.lent) |*lent| if (lent.count() != 0) lent.clearRetainingCapacity();
            const at = &c.b.blocks[@backingInt(id)];
            const r = at.statements;
            for (c.b.statements[r.start..][0..r.len], c.b.statement_origins[r.start..][0..r.len]) |st, origin| {
                switch (st) {
                    .assign => |x| {
                        switch (x.value) {
                            .ref => |y| try c.borrow(y.place, y.kind != .shared and y.kind != .fake, origin),
                            .raw_ref => |y| try c.borrow(y.place, y.mutability == .mut, origin),
                            else => {},
                        }
                        try c.assign(x.place, x.value);
                        switch (x.value) {
                            .use => |op| c.moved(op),
                            inline .unary, .cast, .repeat => |y| c.moved(y.value),
                            inline .binary, .checked, .unchecked => |y| {
                                c.moved(y.lhs);
                                c.moved(y.rhs);
                            },
                            .aggregate => |y| c.range(y.fields),
                            .ref => |y| if (y.kind != .shared and y.kind != .fake or
                                try c.byType(.cell, try c.place(y.place))) try c.lend(y.place),
                            .raw_ref => |y| try c.lend(y.place),
                            .discriminant, .thread_local, .size_of, .align_of, .runtime_check => {},
                        }
                    },
                    .storage_live => |l| c.word(l).live |= bit(l),
                    .storage_dead => |l| {
                        const w = c.word(l);
                        inline for (comptime meta.fieldNames(Word)) |name| @field(w, name) &= ~bit(l);
                        for (&c.lent) |*lent| _ = lent.remove(l);
                    },
                    .assume => |op| c.moved(op),
                    .copy_nonoverlapping => |x| {
                        c.moved(x.from);
                        c.moved(x.to);
                        c.moved(x.count);
                    },
                    .set_discriminant, .fake_read, .ascribe, .mention => {},
                }
            }
            switch (at.terminator) {
                .drop => |x| if (c.reporting and c.drops and c.fault == null) {
                    const p = x.place;
                    if (try c.ends(p, false))
                        c.fault = .{ .origin = at.origin, .code = .constant_drop };
                },
                .call => |x| {
                    c.moved(x.callee);
                    c.range(x.args);
                    if (x.target != null) try c.assign(x.dest, null);
                },
                .switch_int => |x| c.moved(x.value),
                .assert => |x| c.moved(x.cond),
                .yield => |x| {
                    c.moved(x.value);
                    try c.assign(x.resume_arg, null);
                },
                .goto,
                .return_,
                .unwind_resume,
                .unwind_terminate,
                .unreachable_,
                .canceled,
                .tail_call,
                .false_edge,
                .false_unwind,
                => {},
            }
        }
    };
}
