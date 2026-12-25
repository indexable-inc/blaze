//! Proves that no access conflicts with a live loan, and that the lifetimes of
//! the caller relate only as the signature promises. `constrain.zig` gives each
//! region of the body a node; a node gets the loans and the caller's lifetimes
//! that reach it.
//!
//! A loan holds from its borrow for as long as a live local has it in a
//! position of its type, or the caller could keep it. It ends early where the
//! reference that its path goes through is overwritten. A local is live while
//! it can be used, and for what its destructor looks at while it can be ended.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const ids = @import("../../ids.zig");
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const Shapes = @import("shapes.zig").Shapes;
const constrain = @import("constrain.zig");
const fold = @import("../../types/fold.zig");
const Facts = @import("../build/facts.zig").Facts;
const reach = @import("reach.zig");
const bounds = @import("promises.zig");
const solve = @import("../../types/solve/root.zig");
const fault = @import("../fault.zig");
const Fault = fault.Fault;
const T = ty.Term;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const assert = std.debug.assert;
const math = std.math;
const mem = std.mem;

pub const Proof = struct {
    loans: Loans = .accepted,
    /// Null if each lifetime of the caller got only what may outlive it.
    refuted: ?Reason = null,
};
/// Every proof that does not hold says where. `unproved`: the constraint is stricter than the language there, so the
/// body may be right.
pub const Reason = union(enum) { fault: Fault, unproved: Fault };
/// `unproved`: as for a `Reason`.
pub const Loans = union(enum) { accepted, fault: Fault, unproved: Fault, gap: anyerror };

const Node = constrain.Node;
const Origin = @FieldType(Fault, "origin");
const none = math.maxInt(u32);
const Link = struct { to: u32, next: u32, guess: bool = false };
/// `unwritten`: what a call along this edge did not fill, for it panicked.
const Edge = struct { from: u32, to: u32, unwritten: ?g.Local = null };
const Loan = struct {
    place: g.Place,
    path: u32,
    /// Below a reference or a box, so the end of the local does not end it.
    through: bool,
    kind: g.BorrowKind,
    region: Node,
    origin: Origin,
    /// The local that the reference is first put into.
    holder: g.Local,
    /// A closure or an `async` block captures it.
    captured: bool = false,
    /// Its closure alone may use the place, though the place could not be borrowed as `&mut` by name.
    unique: bool,
    /// The event that starts it.
    issue: u32 = none,
    /// The next two-phase loan of the same temporary.
    next: u32 = none,
};
const Access = enum {
    read,
    peek,
    length,
    move,
    shared,
    reserve,
    exclusive,
    write,
    live,
    dead,
    drop,
    use,
    activate,
    issue,
    returned,
    unwound,
    suspended,
};
const Event = struct {
    local: g.Local,
    access: Access,
    /// For `issue`, the loan.
    path: u32,
    place: g.Place,
    origin: Origin,
    /// Of the statement or terminator.
    last: bool = false,
    /// A write that ends the loans below its path.
    cut: bool = false,
    /// A drop that an assignment to the same place follows.
    replaced: bool = false,
    /// The borrow of a `unique` loan that a closure captures.
    capture: bool = false,
    /// A drop of what the local itself owns.
    owned: bool = false,
    /// A drop by a call that gets all of the value, not only what a destructor looks at.
    whole: bool = false,
    use_ends: bool = false,
    use_starts: bool = false,
    drop_ends: bool = false,
    drop_starts: bool = false,

    fn kills(ev: Event) bool {
        return ev.cut and ev.place.path.len == 0;
    }

    fn uses(ev: Event) bool {
        return switch (ev.access) {
            .read, .peek, .length, .move, .shared, .reserve, .exclusive, .use, .returned => true,
            .write, .live, .dead, .drop, .activate, .issue, .unwound, .suspended => false,
        };
    }
};

const Step = struct { parent: u32, deref: bool = false, reference: bool = false, owner: bool = false };
const Key = struct { parent: u32, step: u64 };

/// The fields of two variants never hold a value at the same time.
fn fieldStep(variant: u32, index: u32) u64 {
    return @as(u64, variant) << 32 | index;
}

const deref_step = math.maxInt(u64);
const element_step = deref_step - 1;

const Delta = enum(u32) { add = 1, remove = math.maxInt(u32) };
const Counts = struct {
    total: u32 = 0,
    exclusive: u32 = 0,
    reserved: u32 = 0,
    /// Not in `total`.
    fake: u32 = 0,

    fn add(n: *Counts, c: Counts) void {
        n.total += c.total;
        n.exclusive += c.exclusive;
        n.reserved += c.reserved;
        n.fake += c.fake;
    }

    fn count(c: *Counts, class: Class, change: Delta) void {
        const d = @backingInt(change);
        if (class != .fake) c.total +%= d;
        switch (class) {
            .shared => {},
            .fake => c.fake +%= d,
            .exclusive => c.exclusive +%= d,
            .reserved => c.reserved +%= d,
        }
    }
};
/// Until its temporary is used, a two-phase loan only reads.
/// A fake loan keeps only the value at its own place: it allows any read, a move, which `init`
/// checks, and a change of a part.
const Class = enum { shared, exclusive, reserved, fake };
/// How far below its place an access goes: a write stops at a reference or a
/// box, the end of a value at a reference that no destructor can use, a length at the slice itself.
const Depth = enum { deep, shallow, dropped, itself };
const Totals = struct {
    exact: Counts = .{},
    below: std.enums.EnumArray(Depth, Counts) = .initFill(.{}),
};
const Block = struct {
    pred: u32 = none,
    first: u32 = 0,
    end: u32 = 0,
    edges: u32 = 0,
    edges_end: u32 = 0,
    seen: bool = false,
    queued: bool = false,
};
const Slot = struct { local: g.Local, nodes: g.Range };

const Bits = extern struct {
    x: u64 = 0,

    pub fn join(b: *Bits, other: Bits) bool {
        const old = b.x;
        b.x |= other.x;
        return b.x != old;
    }
};
const Grid = @import("../states.zig").States(Bits);
/// Bits of a row, or without one of the state. They start at a word.
const Set = struct {
    of: *Grid,
    row: ?usize = null,
    base: usize = 0,
    /// In words.
    len: usize,

    fn word(b: Set, i: usize) u64 {
        return (if (b.row) |row| b.of.read(row, b.base + i) else b.of.get(b.base + i)).x;
    }

    fn has(b: Set, i: usize) bool {
        return b.word(i / 64) >> @truncate(i) & 1 != 0;
    }

    /// Of the state only.
    fn put(b: Set, i: usize, on: bool) void {
        if (b.has(i) != on) b.of.at(b.base + i / 64).x ^= @as(u64, 1) << @truncate(i);
    }

    fn iterate(b: Set) Iterator {
        return .{ .set = b };
    }

    /// The first word from `i` on that has a bit, or their number.
    fn after(b: Set, i: usize) usize {
        return @min(b.of.after(b.row, b.base + i) - b.base, b.len);
    }

    /// Of the state only.
    fn set(b: Set, i: usize, to: u64) void {
        b.of.at(b.base + i).x = to;
    }
};
/// Bits in memory that are few beside their number.
const Marks = struct {
    words: []u64 = &.{},
    /// Which words have a bit.
    some: []u64 = &.{},

    fn init(a: A, len: usize) A.Error!Marks {
        const m: Marks = .{ .words = try a.alloc(u64, len), .some = try a.alloc(u64, len / 64 + 1) };
        @memset(m.words, 0);
        @memset(m.some, 0);
        return m;
    }

    fn has(m: Marks, i: usize) bool {
        return m.words[i / 64] >> @truncate(i) & 1 != 0;
    }

    fn put(m: Marks, i: usize, on: bool) void {
        const bit = @as(u64, 1) << @truncate(i);
        m.set(i / 64, if (on) m.words[i / 64] | bit else m.words[i / 64] & ~bit);
    }

    fn set(m: Marks, w: usize, to: u64) void {
        m.words[w] = to;
        const bit = @as(u64, 1) << @truncate(w);
        if (to != 0) m.some[w / 64] |= bit else m.some[w / 64] &= ~bit;
    }

    /// The first word from `w` on that has a bit, or their number.
    fn after(m: Marks, w: usize) usize {
        var at = w / 64;
        var bits = m.some[at] & ~@as(u64, 0) << @truncate(w);
        while (bits == 0) : (bits = m.some[at]) {
            at += 1;
            if (at == m.some.len) return m.words.len;
        }
        return at * 64 + @ctz(bits);
    }
};
/// Looks at each word once, so clearing a bit that it gave is safe.
const Iterator = struct {
    set: Set,
    word: u64 = 0,
    /// Of the next word.
    at: usize = 0,

    fn next(it: *Iterator) ?u32 {
        while (it.word == 0) {
            it.at = it.set.of.after(it.set.row, it.set.base + it.at) - it.set.base;
            if (it.at >= it.set.len) return null;
            it.word = it.set.word(it.at);
            it.at += 1;
        }
        defer it.word &= it.word - 1;
        return @intCast(64 * (it.at - 1) + @ctz(it.word));
    }
};

fn join(to: []u64, from: []const u64) bool {
    var changed = false;
    for (to, from) |*x, y| {
        changed = changed or y & ~x.* != 0;
        x.* |= y;
    }
    return changed;
}

fn Analysis(comptime Q: type) type {
    return struct {
        const S = @This();
        a: A,
        ts: ty.Types,
        q: Q,
        b: *const g.Body,
        shapes: Shapes,
        c: constrain.Constraints(Q),
        movable: bool,
        blocks: []Block,
        steps: ArrayList(Step) = .empty,
        paths: IdMap(Key, u32) = .empty,
        owners: IdMap(ids.Def, bool) = .empty,
        /// Some place names one element or a part of a slice, which `paths` does not tell apart.
        parts: bool = false,
        loans: ArrayList(Loan) = .empty,
        /// The locals that some loan is of. No path below another local can meet a loan.
        lent: std.DynamicBitSetUnmanaged = .{},
        /// A construct that this file cannot follow once there is a loan.
        refusal: ?anyerror = null,
        edges: ArrayList(Edge) = .empty,
        preds: ArrayList(Link) = .empty,
        events: ArrayList(Event) = .empty,
        work: ArrayList(u32) = .empty,
        current: u32 = 0,
        at: Origin,

        // Which loans and lifetimes reach each node.

        /// Set inclusions by source.
        heads: []u32 = &.{},
        flows: ArrayList(Link) = .empty,
        /// The nodes behind each source that `leads` was asked about, one bit each, until `flows` grows.
        behind: IdMap(Node, []u64) = .empty,
        places: ArrayList(Origin) = .empty,
        /// The caller's lifetimes that reach each node, and in the last bit whether any loan does.
        sets: []u64 = &.{},
        width: usize = 0,
        queued: []bool = &.{},
        /// What the signature promises, and what follows for its projections once `projections` has run.
        promised: bounds.Rows = undefined,
        held_projections: bool = false,
        /// What the arguments of each projection hold, by its rigid node.
        named: []ArrayList(Part) = &.{},
        /// The link that `proven` came by to each node, and the nodes that it met.
        came: []u32 = &.{},
        walk: ArrayList(Node) = .empty,

        // Which loans hold where. A slot is a local that can be used, or one that can be ended.

        slots: ArrayList(Slot) = .empty,
        /// By local, then by local that a drop ends.
        kinds: ArrayList(Slot) = .empty,
        /// How many nodes there are once `layout` has run: the rows of every table by node.
        sized: u32 = 0,
        nodes: ArrayList(Node) = .empty,
        used: []u32 = &.{},
        dropped: []u32 = &.{},
        /// What the end of each dropped local looks at.
        ended: std.AutoArrayHashMapUnmanaged(g.Local, []const T) = .empty,
        /// Drop slots start here.
        drops: u32 = 0,
        /// The slots live at the start of each block.
        entries: *Grid = undefined,
        order: ArrayList(u32) = .empty,
        /// The loans of each node, then of each slot, then those that the caller could keep.
        held: *Grid = undefined,
        pinned: Set = undefined,
        /// The first two-phase loan of each temporary.
        reserved: []u32 = &.{},
        /// The loans at or below each path.
        under: []u32 = &.{},
        below: ArrayList(Link) = .empty,
        /// What this closure hands to the body around it.
        needs: std.array_hash_map.Auto(constrain.Need, void) = .empty,

        /// Whether some edge of the graph goes back in `order`.
        loops: bool = false,

        // While a block runs forward. The next block starts from what this one left, and changes only what differs.

        /// Slots that hold their loans.
        on: Marks = .{},
        ending: Marks = .{},
        /// Slots in `on` that hold each loan. The caller counts as one.
        holders: []u32 = &.{},
        /// The loans that have a holder.
        busy: Marks = .{},
        /// The loans that the last block left in `totals`, and which of them it left active.
        counted: Marks = .{},
        sharp: Marks = .{},
        full: Set = undefined,
        scope: Set = undefined,
        active: Set = undefined,
        off: ArrayList(u32) = .empty,
        lost: ArrayList(u32) = .empty,
        /// Null until the scopes are known.
        totals: ?[]Totals = null,
        /// Loans of locals themselves, and those of them that the caller could keep.
        open: u32 = 0,
        kept: u32 = 0,

        fn child(s: *S, step: Step, key: u64) !u32 {
            const entry = try s.paths.getOrPut(s.a, .{ .parent = step.parent, .step = key });
            if (!entry.found_existing) {
                entry.value_ptr.* = @intCast(s.steps.items.len);
                try s.steps.append(s.a, step);
            }
            return entry.value_ptr.*;
        }

        fn overlay(s: *S, t: T) !bool {
            return switch (s.ts.get(t)) {
                .adt => |v| (try s.q.adt(v.def)).kind == .union_,
                else => false,
            };
        }

        /// Whether the destructor of the type itself sees its fields.
        fn owner(s: *S, t: T) !bool {
            const k = s.ts.get(t);
            if (k != .adt) return false;
            const entry = try s.owners.getOrPut(s.a, k.adt.def);
            if (!entry.found_existing) entry.value_ptr.* = reach.destructor(s.q, k.adt.def) != null;
            return entry.value_ptr.*;
        }

        /// The path of a place. Reads its indices on the way.
        fn path(s: *S, p: g.Place) !u32 {
            var at: u32 = @backingInt(p.local);
            if (!s.lent.isSet(at)) {
                for (s.b.projection(p)) |x| if (x == .index) try s.event(.of(x.index), .read);
                return at;
            }
            var t = s.shapes.local(p.local);
            // The fields of a union share their memory, so its path stands for all below it.
            var all = false;
            var variant: u32 = 0;
            for (s.b.projection(p)) |x| {
                if (x == .field and try s.overlay(t)) all = true;
                if (all) {
                    if (x == .index) try s.event(.of(x.index), .read);
                } else switch (x) {
                    .deref => at = try s.child(
                        .{ .parent = at, .deref = true, .reference = s.ts.tag(t) != .adt },
                        deref_step,
                    ),
                    .field => |f| at = try s.child(
                        .{ .parent = at, .owner = try s.owner(t) },
                        fieldStep(variant, f.index),
                    ),
                    .index => |l| {
                        try s.event(.of(l), .read);
                        at = try s.child(.{ .parent = at }, element_step);
                    },
                    .constant_index, .subslice => {
                        s.parts = true;
                        at = try s.child(.{ .parent = at }, element_step);
                    },
                    .downcast => {},
                }
                variant = if (x == .downcast) x.downcast else 0;
                t = try s.shapes.step(t, x);
            }
            return at;
        }

        fn append(s: *S, p: g.Place, access: Access, at: u32) !*Event {
            try s.events.append(s.a, .{ .local = p.local, .access = access, .path = at, .place = p, .origin = s.at });
            return &s.events.items[s.events.items.len - 1];
        }

        /// About a whole local.
        fn event(s: *S, p: g.Place, access: Access) !void {
            const ev = try s.append(.of(p.local), access, @backingInt(p.local));
            ev.cut = switch (access) {
                .write, .live, .dead => true,
                else => false,
            };
        }

        fn touch(s: *S, p: g.Place, access: Access) !void {
            if (p.path.len == 0) return s.event(p, access);
            const at = try s.path(p);
            // A store into a field needs no loan the rest of the value holds.
            if (access == .write and s.derefs(p)) try s.event(p, .use);
            _ = try s.append(p, access, at);
        }

        fn derefs(s: *S, p: g.Place) bool {
            for (s.b.projection(p)) |x| if (x == .deref) return true;
            return false;
        }

        /// The place gets a new value, so what was borrowed through the old one is free.
        fn replace(s: *S, p: g.Place) !void {
            try s.touch(p, .write);
            if (!s.lent.isSet(@backingInt(p.local))) return;
            var t = s.shapes.local(p.local);
            for (s.b.projection(p)) |x| {
                switch (x) {
                    // Which element, only the program knows.
                    .index, .constant_index, .subslice => return,
                    .field => if (try s.overlay(t)) return,
                    .deref, .downcast => {},
                }
                t = try s.shapes.step(t, x);
            }
            s.events.items[s.events.items.len - 1].cut = true;
        }

        fn read(s: *S, op: g.Operand) !void {
            switch (op) {
                .constant => {},
                .copy => |p| try s.touch(p, .read),
                .move => |p| try s.touch(p, .move),
            }
        }

        fn refuse(s: *S, e: anyerror) void {
            s.refusal = s.refusal orelse e;
        }

        /// Null when a borrow of `p` needs no loan, else whether a union hides the reference that it goes through.
        fn lends(s: *S, p: g.Place) !?bool {
            var t = s.shapes.local(p.local);
            var shared = false;
            var hidden = false;
            for (s.b.projection(p)) |x| {
                if (x == .field and try s.overlay(t)) shared = true;
                // Its path would stop at the union, where a write to the reference is not told apart.
                if (x == .deref and shared) hidden = true;
                // Below a shared reference nothing can change, and nobody checks a raw pointer.
                if (x == .deref) switch (s.ts.get(t)) {
                    .ref => |v| if (v.mutability == .not) return null,
                    .ptr => return null,
                    else => {},
                };
                t = try s.shapes.step(t, x);
            }
            return hidden;
        }

        fn lend(s: *S) !bool {
            s.lent = try .initEmpty(s.a, s.b.locals.len);
            var any = false;
            for (s.b.statements) |st| {
                if (st == .assign and st.assign.value == .ref) {
                    const p = st.assign.value.ref.place;
                    if (s.lent.isSet(@backingInt(p.local)) or try s.lends(p) == null) continue;
                    s.lent.set(@backingInt(p.local));
                    any = true;
                }
            }
            return any;
        }

        fn borrow(s: *S, at: usize, dest: g.Place, kind: g.BorrowKind, p: g.Place) !void {
            const to = try s.path(p);
            switch (kind) {
                .shared => _ = try s.append(p, .shared, to),
                // Whoever tests the place reads it.
                .fake => try s.event(p, .use),
                .two_phase => _ = try s.append(p, .reserve, to),
                .mutable, .unique_capture => _ = try s.append(p, .exclusive, to),
            }
            const hidden = try s.lends(p) orelse return;
            if (hidden) s.refuse(error.GapUnionReborrow);
            const id: u32 = @intCast(s.loans.items.len);
            const first = &s.reserved[@backingInt(dest.local)];
            try s.loans.append(s.a, .{
                .place = p,
                .path = to,
                .through = s.derefs(p),
                .kind = kind,
                .region = s.c.borrows[at] orelse return error.GapBorrowType,
                .origin = s.at,
                .holder = dest.local,
                .unique = kind == .unique_capture or kind == .mutable and !s.b.locals[@backingInt(p.local)].mutable,
                .next = if (kind == .two_phase) first.* else none,
            });
            if (kind == .two_phase) first.* = id;
            s.loans.items[id].issue = @intCast(s.events.items.len);
            _ = try s.append(p, .issue, id);
        }

        fn assign(s: *S, at: usize, dest: g.Place, rv: g.Rvalue) !void {
            switch (rv) {
                .ref => |r| try s.borrow(at, dest, r.kind, r.place),
                .raw_ref => |r| try s.touch(r.place, if (r.mutability == .mut) .exclusive else .shared),
                .discriminant => |p| try s.touch(p, .peek),
                .size_of, .align_of, .runtime_check, .thread_local => {},
                .use => |op| try s.read(op),
                .cast => |v| try s.read(v.value),
                .unary => |v| if (v.op == .ptr_metadata and v.value == .copy)
                    try s.touch(v.value.copy, .peek)
                else
                    try s.read(v.value),
                .repeat => |v| try s.read(v.value),
                inline .binary, .checked, .unchecked => |v| {
                    try s.read(v.lhs);
                    try s.read(v.rhs);
                },
                .aggregate => |v| {
                    const parts = s.b.operands[v.fields.start..][0..v.fields.len];
                    for (parts) |op| try s.read(op);
                    switch (v.kind) {
                        // The borrows for it are the last ones made, in the order of the captures.
                        .closure, .coroutine => {
                            var i = parts.len;
                            var left = s.loans.items;
                            while (i > 0 and left.len > 0) {
                                i -= 1;
                                const loan = &left[left.len - 1];
                                const from = switch (parts[i]) {
                                    .copy, .move => |p| p.local,
                                    .constant => continue,
                                };
                                if (from != loan.holder) continue;
                                loan.captured = true;
                                // Its access comes just before its issue.
                                if (loan.unique) s.events.items[loan.issue - 1].capture = true;
                                left.len -= 1;
                            }
                        },
                        else => {},
                    }
                },
            }
            try s.replace(dest);
        }

        fn call(s: *S, callee: g.Operand, args: []const g.Operand) !void {
            for (args) |op| switch (op) {
                .copy, .move => |p| if (p.path.len == 0) try s.event(p, .activate),
                .constant => {},
            };
            try s.read(callee);
            for (args) |op| try s.read(op);
        }

        fn edge(s: *S, to: g.Block) !void {
            const block = &s.blocks[@backingInt(to)];
            try s.edges.append(s.a, .{ .from = s.current, .to = @backingInt(to) });
            if (!block.seen) {
                block.seen = true;
                try s.work.append(s.a, @backingInt(to));
            }
        }

        /// Comes before what the terminator writes: a panic leaves that unwritten.
        fn unwind(s: *S, u: g.Unwind) !void {
            switch (u) {
                .cleanup => |to| try s.edge(to),
                .resume_ => try s.event(.of(.ret), .unwound),
                .unreachable_, .terminate => {},
            }
        }

        fn end(s: *S, first: usize) void {
            if (s.events.items.len != first) s.events.items[s.events.items.len - 1].last = true;
        }

        fn collect(s: *S, block: g.BlockInfo) !void {
            const r = block.statements;
            for (s.b.statements[r.start..][0..r.len], r.start..) |st, at| {
                s.at = s.b.statement_origins[at];
                const first = s.events.items.len;
                defer s.end(first);
                switch (st) {
                    .assign => |v| try s.assign(at, v.place, v.value),
                    .storage_live => |l| try s.event(.of(l), .live),
                    .storage_dead => |l| try s.event(.of(l), .dead),
                    .assume => |op| try s.read(op),
                    .set_discriminant => |v| {
                        try s.touch(v.place, .write);
                        // The fields keep their values.
                        s.events.items[s.events.items.len - 1].cut = false;
                    },
                    .copy_nonoverlapping => |v| {
                        try s.read(v.from);
                        try s.read(v.to);
                        try s.read(v.count);
                    },
                    .fake_read => |f| switch (f.cause) {
                        .measured => try s.touch(f.place, .length),
                        .match_guard, .guard_binding, .let, .index, .destructure => try s.event(f.place, .use),
                    },
                    .mention => |p| try s.event(p, .use),
                    .ascribe => {},
                }
            }
            s.at = block.origin;
            const first = s.events.items.len;
            defer s.end(first);
            switch (block.terminator) {
                .goto => |to| try s.edge(to),
                .switch_int => |v| {
                    try s.read(v.value);
                    for (s.b.targets[v.targets.start..][0..v.targets.len]) |to| try s.edge(to.block);
                    if (v.otherwise) |to| try s.edge(to);
                },
                .assert => |v| {
                    try s.read(v.cond);
                    try s.edge(v.target);
                    try s.unwind(v.unwind);
                },
                .call => |v| {
                    const args = s.b.operands[v.args.start..][0..v.args.len];
                    // A value that its context ends is dropped here: one that has moved holds nothing, and the
                    // way out of a function passes the ends of all.
                    if (@backingInt(v.dest.local) >= s.b.owing) {
                        const ev = try s.finish(args[0].move);
                        ev.whole = true;
                        if (v.target) |to| ev.replaced = ev.place.path.len != 0 or s.assigned(ev.place, to);
                        try s.call(v.callee, args[1..]);
                    } else try s.call(v.callee, args);
                    const panic = s.edges.items.len;
                    try s.unwind(v.unwind);
                    if (s.edges.items.len != panic and v.dest.path.len == 0) {
                        s.edges.items[panic].unwritten = v.dest.local;
                    }
                    try s.replace(v.dest);
                    if (v.target) |to| try s.edge(to);
                },
                .drop => |v| {
                    assert(v.with == null);
                    const ev = try s.finish(v.place);
                    ev.replaced = v.place.path.len != 0 or s.assigned(v.place, v.target);
                    try s.edge(v.target);
                    try s.unwind(v.unwind);
                },
                .false_edge => |v| {
                    try s.edge(v.real);
                    try s.edge(v.imaginary);
                },
                .false_unwind => |v| {
                    try s.edge(v.real);
                    try s.unwind(v.unwind);
                },
                .return_ => try s.event(.of(.ret), .returned),
                .unwind_resume, .canceled => try s.event(.of(.ret), .unwound),
                .unwind_terminate, .unreachable_ => {},
                .yield => |v| {
                    try s.read(v.value);
                    // What holds its locals can move between two of its steps, unless it is pinned.
                    if (s.movable) try s.event(.of(.ret), .suspended);
                    try s.touch(v.resume_arg, .write);
                    try s.edge(v.resume_at);
                    if (v.on_drop) |to| try s.edge(to);
                },
                // Every local ended before: what an argument borrows from one is used after its end.
                .tail_call => |v| try s.call(v.callee, s.b.operands[v.args.start..][0..v.args.len]),
            }
        }

        fn finish(s: *S, p: g.Place) !*Event {
            const at = try s.path(p);
            const derefs_any = s.derefs(p);
            if (derefs_any) try s.event(p, .use);
            const ev = try s.append(p, .drop, at);
            ev.owned = !derefs_any;
            return ev;
        }

        /// Whether `to` starts by filling the place again.
        fn assigned(s: *S, p: g.Place, to: g.Block) bool {
            const r = s.b.blocks[@backingInt(to)].statements;
            if (r.len == 0 or s.b.statements[r.start] != .assign) return false;
            const dest = s.b.statements[r.start].assign.place;
            return dest.local == p.local and dest.path.len == 0 and p.path.len == 0;
        }

        // Solving the constraints.

        fn set(s: *S, n: Node) []u64 {
            return s.sets[@as(usize, n) * s.width ..][0..s.width];
        }

        fn prepare(s: *S) !void {
            s.heads = try s.a.alloc(u32, s.sized);
            @memset(s.heads, none);
            s.queued = try s.a.alloc(bool, s.sized);
            @memset(s.queued, false);
            s.width = (s.c.rigid.items.len + 64) / 64;
            s.sets = try s.a.alloc(u64, try math.mul(usize, s.width, s.sized));
            @memset(s.sets, 0);
        }

        fn start(s: *S, n: Node, bit: usize) !void {
            s.set(n)[bit / 64] |= @as(u64, 1) << @truncate(bit);
            try s.wake(n);
        }

        fn wake(s: *S, n: Node) !void {
            if (s.queued[n]) return;
            s.queued[n] = true;
            try s.work.append(s.a, n);
        }

        fn add(s: *S, edges: []const constrain.Edge) !void {
            s.behind.clearRetainingCapacity();
            for (edges) |e| {
                try s.flows.append(s.a, .{
                    .to = e.to,
                    .next = s.heads[e.from],
                    .guess = e.guess or e.from == constrain.unknown or e.to == constrain.unknown,
                });
                try s.places.append(s.a, e.at);
                s.heads[e.from] = @intCast(s.flows.items.len - 1);
            }
        }

        fn spread(s: *S) !void {
            while (s.work.pop()) |n| {
                s.queued[n] = false;
                var next = s.heads[n];
                while (next != none) {
                    const link = s.flows.items[next];
                    next = link.next;
                    if (join(s.set(link.to), s.set(n))) try s.wake(link.to);
                }
            }
        }

        /// What the signature promises, closed: row `i` has each lifetime that
        /// outlives rigid `i`. The last row is `'static`.
        fn promises(s: *S) !void {
            const n = s.c.rigid.items.len;
            s.promised = try .init(s.a, n);
            var index: IdMap(Node, usize) = .empty;
            try index.put(s.a, constrain.static, n);
            for (s.c.rigid.items, 0..) |r, i| {
                if (r.node != constrain.unknown) try index.put(s.a, r.node, i);
                s.promise(i)[i / 64] |= @as(u64, 1) << @truncate(i);
            }
            // A row with no incoming promise contains only itself. It can neither
            // gain nor contribute a bit during closure, even with many binders.
            var targets: std.array_hash_map.Auto(usize, void) = .empty;
            for (s.c.known.items) |e| {
                const from = index.get(e.from) orelse continue;
                const to = index.get(e.to) orelse continue;
                if (from == n or from == to) continue;
                try targets.put(s.a, to, {});
                s.promise(to)[from / 64] |= @as(u64, 1) << @truncate(from);
            }
            var named_at: IdMap(Node, usize) = .empty;
            s.named = try s.a.alloc(ArrayList(Part), n);
            for (s.c.rigid.items, s.named, 0..) |r, *part, i| {
                part.* = .empty;
                if (r.args) |args| try named_at.put(s.a, args, i);
            }
            if (named_at.count() != 0) for (s.c.hard.items) |e| if (named_at.get(e.to)) |i|
                try s.named[i].append(s.a, if (index.get(e.from)) |k| .{ .rigid = k } else .{ .node = e.from });
            for (targets.keys()) |k| {
                if (k == n) continue;
                for (targets.keys()) |i| {
                    if (i != k and s.promised.known(k, i)) {
                        _ = join(s.promise(i), s.promise(k));
                    }
                }
            }
            // The closed 'static row can be added last. Its members outlive
            // every named lifetime, and it already contains all their predecessors.
            if (targets.contains(n)) {
                for (s.c.rigid.items, 0..) |r, i| {
                    if (r.node != constrain.unknown) _ = join(s.promise(i), s.promise(n));
                }
            }
        }

        /// Why `from` may not reach `to`: a fault of the body, or that the proof could not do without a guess.
        /// Null for `code`: some promise about them may be missing.
        fn blame(s: *S, code: ?@FieldType(Fault, "code"), from: Node, to: Node) !Reason {
            var end_names: IdMap(Origin, ids.Symbol) = .empty;
            if ((code == null or code == .lifetime) and s.b.owing < s.b.locals.len) {
                for (s.b.blocks) |block| {
                    if (block.terminator != .call) continue;
                    const c = block.terminator.call;
                    if (@backingInt(c.dest.local) < s.b.owing) continue;
                    const value = s.b.operands[c.args.start].move;
                    try end_names.put(s.a, block.origin, s.b.locals[@backingInt(value.local)].name);
                }
            }
            if (code) |c| {
                if (!s.c.vague or c == .thread_borrow) {
                    if (try s.proven(from, to, &end_names, false)) |link| {
                        const origin = s.places.items[link];
                        return .{ .fault = .{
                            .code = c,
                            .origin = origin,
                            .through = end_names.get(origin) orelse .empty,
                        } };
                    }
                }
            }
            const origin = if (try s.proven(from, to, &end_names, true)) |link|
                s.places.items[link]
            else
                s.b.blocks[0].origin;
            return .{ .unproved = .{
                .code = .unproved_lifetime,
                .origin = origin,
                .through = end_names.get(origin) orelse .empty,
            } };
        }

        /// Prefer the implicit call on the path over the final link back
        /// into a signature. Its origin names the value being ended.
        fn proven(s: *S, from: Node, to: Node, end_names: *const IdMap(Origin, ids.Symbol), guesses: bool) !?u32 {
            if (s.came.len == 0) {
                s.came = try s.a.alloc(u32, s.sized);
                @memset(s.came, none);
            }
            // The next walk needs it as it was, without a look at every node.
            defer {
                for (s.walk.items) |n| s.came[n] = none;
                s.walk.clearRetainingCapacity();
            }
            try s.walk.append(s.a, from);
            var i: usize = 0;
            while (i < s.walk.items.len) : (i += 1) {
                const n = s.walk.items[i];
                if (n == to and i != 0) return s.came[n];
                var next = s.heads[n];
                while (next != none) : (next = s.flows.items[next].next) {
                    const m = s.flows.items[next].to;
                    if (m == from or s.came[m] != none or s.flows.items[next].guess and !guesses) continue;
                    const prior = s.came[n];
                    s.came[m] = if (prior != none and end_names.contains(s.places.items[prior])) prior else next;
                    try s.walk.append(s.a, m);
                }
            }
            return null;
        }

        /// Whether `proven` has an answer. One walk answers for every target.
        fn leads(s: *S, from: Node, to: Node) !bool {
            const known = try s.behind.getOrPut(s.a, from);
            if (!known.found_existing) {
                const seen = try s.a.alloc(u64, (s.sized + 63) / 64);
                @memset(seen, 0);
                known.value_ptr.* = seen;
                assert(s.work.items.len == 0);
                try s.work.append(s.a, from);
                while (s.work.pop()) |n| {
                    var next = s.heads[n];
                    while (next != none) : (next = s.flows.items[next].next) {
                        const m = s.flows.items[next].to;
                        const bit = @as(u64, 1) << @truncate(m);
                        if (m == from or seen[m / 64] & bit != 0 or s.flows.items[next].guess) continue;
                        seen[m / 64] |= bit;
                        try s.work.append(s.a, m);
                    }
                }
            }
            return known.value_ptr.*[to / 64] >> @truncate(to) & 1 != 0;
        }

        const Part = union(enum) { rigid: usize, node: Node };

        fn promise(s: *S, i: usize) []u64 {
            return s.promised.row(i);
        }

        /// Whether rigid `j` outlives rigid `i`: by a promise, or because all
        /// that the arguments of a projection hold does.
        fn outlives(s: *S, j: usize, i: usize) !bool {
            if (s.promised.known(j, i)) return true;
            if (s.c.rigid.items[j].args == null) return false;
            if (!s.held_projections) {
                s.held_projections = true;
                try s.promised.hold(try s.projections());
            }
            return s.promised.outlives(j, i);
        }

        /// What each projection needs of its arguments. Only once every constraint is there.
        fn projections(s: *S) ![]const bounds.Projection {
            const rigid = s.c.rigid.items;
            var list: ArrayList(bounds.Projection) = .empty;
            for (s.named, 0..) |named, j| {
                if (rigid[j].args == null) continue;
                var parts: ArrayList(bounds.Part) = .empty;
                for (named.items) |part| switch (part) {
                    .rigid => |k| if (k != rigid.len) {
                        const all = try s.a.alloc(u64, s.promised.span);
                        @memset(all, 0);
                        all[k / 64] |= @as(u64, 1) << @truncate(k);
                        try parts.append(s.a, .{ .all = all });
                    },
                    // All that reaches the node has to outlive, and `j` itself is what is asked. Or the node is one
                    // of the caller's lifetimes, and that one does: what must outlive that lifetime reaches the node
                    // too, the projection that holds it included.
                    .node => |n| {
                        const got = s.set(n);
                        const all = try s.a.dupe(u64, got[0..s.promised.span]);
                        const loan = got[rigid.len / 64] >> @truncate(rigid.len) & 1 != 0;
                        if (loan and rigid.len / 64 < all.len) {
                            all[rigid.len / 64] &= ~(@as(u64, 1) << @truncate(rigid.len));
                        }
                        const any = try s.a.alloc(u64, all.len);
                        @memset(any, 0);
                        for (rigid, 0..) |r, k| {
                            if (r.subject != null or
                                r.args != null or
                                r.placeholder or
                                all[k / 64] >> @truncate(k) & 1 == 0)
                            {
                                continue;
                            }
                            if (try s.leads(n, r.node)) any[k / 64] |= @as(u64, 1) << @truncate(k);
                        }
                        try parts.append(s.a, .{
                            .all = all,
                            .any = any,
                            .never = loan or all[j / 64] >> @truncate(j) & 1 != 0,
                        });
                    },
                };
                try list.append(s.a, .{ .of = j, .parts = parts.items });
            }
            return list.items;
        }

        /// Whether the body around this closure can prove it instead.
        fn owe(s: *S, from: usize, to: usize) !bool {
            if (s.c.own_hidden.len == 0) return false;
            const rigid = s.c.rigid.items;
            const x = try s.outside(from) orelse
                try s.outside(try s.longest(from) orelse return false) orelse
                return false;
            const sure = try s.leads(rigid[from].node, if (to == rigid.len) constrain.static else rigid[to].node);
            if (try s.outside(to)) |y| {
                try s.needs.put(s.a, .{ .from = x, .to = y, .guess = !sure }, {});
                return true;
            }
            // A mutable input or result can equate an outer lifetime to a hidden one. If that
            // one already outlives the call, `refuted` checks the stronger obligation separately.
            // Asking for every other upper bound too would order unrelated input lifetimes.
            for (rigid, 0..) |r, i| {
                if (i == from or i == to or !try s.outlives(i, to)) continue;
                if (try s.outside(i) != null and try s.leads(rigid[from].node, r.node)) return true;
            }
            // Only this closure knows `to`, a lifetime of one call. Whatever the body around it can
            // name and is known to outlive `to` is enough: each shortest one.
            var any = false;
            for (rigid, 0..) |_, i| {
                if (i != to and try s.outlives(i, to)) {
                    const y = try s.outside(i) orelse continue;
                    for (rigid, 0..) |_, k| {
                        if (k == i or k == to or try s.outside(k) == null) continue;
                        if (try s.outlives(i, k) and try s.outlives(k, to) and (k < i or !try s.outlives(k, i))) break;
                    } else {
                        try s.needs.put(s.a, .{ .from = x, .to = y, .guess = !sure }, {});
                        any = true;
                    }
                }
            }
            if (!any) try s.needs.put(s.a, .{ .from = x, .to = .static, .guess = !sure }, {});
            return true;
        }

        /// Of what the body around this closure can name and `from`, a lifetime of one call, is known
        /// to outlive, the one that outlives the others. Null if no single one does.
        fn longest(s: *S, from: usize) !?usize {
            const n = s.c.rigid.items.len;
            next: for (0..n) |i| {
                if (try s.outside(i) == null or !try s.outlives(from, i)) continue;
                for (0..n) |k| {
                    if (try s.outside(k) != null and try s.outlives(from, k) and !try s.outlives(i, k)) continue :next;
                }
                return i;
            }
            return null;
        }

        /// What the body around this closure calls rigid `i`.
        fn outside(s: *S, i: usize) !?constrain.End {
            const own = s.c.own_hidden;
            if (i == s.c.rigid.items.len) return .static;
            if (s.c.rigid.items[i].node == constrain.unknown) return null;
            if (i < s.c.shared) return .{ .shared = @intCast(i) };
            if (s.c.rigid.items[i].subject) |t| {
                var w: Abroad = .{ .s = s, .ts = s.c.ts };
                return .{ .subject = w.visit(t) catch |err| switch (err) {
                    error.Unnamed => return null,
                    else => |e| return e,
                } };
            }
            return if (i >= own.start and i < own.start + own.len) .{ .hidden = @intCast(i - own.start) } else null;
        }

        /// A type with the lifetimes in it as the body around this closure calls them.
        const Abroad = struct {
            s: *S,
            ts: ty.Types,

            pub fn visit(w: *Abroad, t: T) anyerror!T {
                if (!w.ts.flags(t).has_infer) return t;
                const k = w.ts.get(t);
                if (k != .re_infer) return fold.mapChildren(w.ts, t, w);
                const n = k.re_infer.id;
                assert(n != constrain.static);
                for (w.s.c.rigid.items, 0..) |r, i| {
                    if (r.subject != null or r.node != n and (!try w.s.leads(n, r.node) or !try w.s.leads(r.node, n))) {
                        continue;
                    }
                    const e = try w.s.outside(i) orelse continue;
                    return w.ts.make(.{ .re_infer = .{ .id = e.code() orelse continue } });
                }
                return error.Unnamed;
            }
        };

        /// Whether a type outlives a lifetime because it outlives another that has to: `got` holds
        /// that one too, so it is checked on its own. Never the other way, or two could excuse each other.
        fn follows(s: *S, j: usize, got: []const u64) !bool {
            const rigid = s.c.rigid.items;
            if (rigid[j].subject == null) return false;
            for (rigid, 0..) |r, k| {
                if (r.subject == null and got[k / 64] >> @truncate(k) & 1 != 0 and try s.outlives(j, k)) return true;
            }
            return false;
        }

        /// Null if each lifetime of the caller got only what may outlive it. A fault of the body goes before what is
        /// only not proved.
        fn refuted(s: *S) !?Reason {
            const rigid = s.c.rigid.items;
            var weak: ?Reason = null;
            for (0..rigid.len + 1) |i| {
                const got = s.set(if (i == rigid.len) constrain.static else rigid[i].node);
                var incoming: bounds.Iterator = .{ .words = got };
                while (incoming.next()) |j| {
                    if (j == rigid.len) break; // The last bit records loans.
                    if (try s.outlives(j, i)) continue;
                    if (try s.follows(j, got)) continue;
                    if (try s.owe(j, i)) continue;
                    const to: constrain.Rigid = if (i == rigid.len) .{ .node = constrain.static } else rigid[i];
                    const code = if (rigid[j].fault) |own|
                        if (to.fault) |other| if (to.placeholder) other else own else null
                    else
                        null;
                    const why = try s.blame(code, rigid[j].node, to.node);
                    if (why == .fault) return why;
                    weak = weak orelse why;
                }
            }
            if (weak) |why| return why;
            if (try s.choosesAll()) |why| return why;
            // A placeholder is any lifetime, so nothing older can depend on it.
            var last: usize = rigid.len;
            while (last != 0 and !rigid[last - 1].placeholder) last -= 1;
            if (last == 0) return null;
            const mask = try s.a.alloc(u64, s.width);
            @memset(mask, 0);
            for (rigid, 0..) |r, bit| {
                if (r.placeholder) {
                    mask[bit / 64] |= @as(u64, 1) << @truncate(bit);
                }
            }
            var next: usize = 0;
            for (0..rigid[last - 1].node) |n| {
                while (rigid[next].node <= n) : (next += 1) {
                    if (rigid[next].placeholder) {
                        mask[next / 64] &= ~(@as(u64, 1) << @truncate(next));
                    }
                }
                for (s.set(@intCast(n)), mask, 0..) |word, m, i| {
                    if (word & m != 0) {
                        const r = rigid[i * 64 + @ctz(word & m)];
                        return try s.blame(r.fault, r.node, @intCast(n));
                    }
                }
            }
            return null;
        }

        /// Each lifetime in the value of an opaque type is one that the type captures, or `'static`. Which one, rustc
        /// says: it asks for the lifetimes from the shortest up, and takes the shortest that fits if it compares with
        /// all that fit.
        fn choosesAll(s: *S) !?Reason {
            const all = s.c.choices.items;
            if (all.len == 0) return null;
            var nodes: IdMap(Node, Chosen) = .empty;
            for (all) |x| {
                const entry = try nodes.getOrPut(s.a, x.node);
                if (!entry.found_existing) entry.value_ptr.* = try s.beyond(x.node);
            }
            const order = try s.a.alloc(u32, all.len);
            for (order, 0..) |*o, i| o.* = @intCast(i);
            // What a node leads to leads to no more than the node.
            const By = struct {
                all: []const constrain.Choice,
                nodes: *const IdMap(Node, Chosen),

                fn less(by: @This(), x: u32, y: u32) bool {
                    return by.nodes.getPtr(by.all[x].node).?.count < by.nodes.getPtr(by.all[y].node).?.count;
                }
            };
            mem.sort(u32, order, By{ .all = all, .nodes = &nodes }, By.less);
            var done: ArrayList(Node) = .empty;
            for (order) |o| {
                const x = all[o];
                const own = nodes.getPtr(x.node).?;
                for (done.items) |n| {
                    if (n != x.node and own.reach[n / 64] >> @truncate(n) & 1 != 0) {
                        for (nodes.get(n).?.least.items) |l| try own.need(s.a, l);
                    }
                }
                const to = switch (try s.choose(x, own.least.items)) {
                    .rigid => |i| i,
                    .none => |why| return why,
                };
                if (mem.findScalar(usize, own.least.items, to) == null) {
                    if (own.took == 0) try done.append(s.a, x.node);
                    own.took += 1;
                    try own.need(s.a, to);
                }
            }
            return null;
        }

        const Chose = union(enum) { rigid: usize, none: Reason };
        const Chosen = struct {
            /// The nodes that the node leads to, and how many.
            reach: []u64,
            count: usize = 0,
            /// The rigid lifetimes that the node outlives.
            least: ArrayList(usize) = .empty,
            took: u32 = 0,

            fn need(c: *Chosen, a: A, i: usize) !void {
                if (mem.findScalar(usize, c.least.items, i) == null) try c.least.append(a, i);
            }
        };

        fn beyond(s: *S, from: Node) !Chosen {
            var out: Chosen = .{ .reach = try s.a.alloc(u64, (s.sized + 63) / 64) };
            @memset(out.reach, 0);
            out.reach[from / 64] |= @as(u64, 1) << @truncate(from);
            assert(s.work.items.len == 0);
            try s.work.append(s.a, from);
            while (s.work.pop()) |n| {
                out.count += 1;
                var next = s.heads[n];
                while (next != none) : (next = s.flows.items[next].next) {
                    const m = s.flows.items[next].to;
                    const bit = @as(u64, 1) << @truncate(m);
                    if (out.reach[m / 64] & bit != 0) continue;
                    out.reach[m / 64] |= bit;
                    try s.work.append(s.a, m);
                }
            }
            for (s.c.rigid.items, 0..) |r, i| {
                if (r.subject == null and out.reach[r.node / 64] >> @truncate(r.node) & 1 != 0) try out.need(s.a, i);
            }
            if (out.reach[constrain.static / 64] >> @truncate(constrain.static) & 1 != 0) {
                try out.need(s.a, s.c.rigid.items.len);
            }
            return out;
        }

        /// The rigid lifetime that the choice takes, if it has to outlive those of `least`.
        fn choose(s: *S, x: constrain.Choice, least: []const usize) !Chose {
            const rigid = s.c.rigid.items;
            const got = s.set(x.node);
            var fit: ArrayList(usize) = .empty;
            defer fit.deinit(s.a);
            next: for (0..x.from.len + 1) |i| {
                const to = if (i == x.from.len) rigid.len else for (rigid, 0..) |r, j| {
                    if (r.node == x.from[i]) break j;
                } else if (x.from[i] == constrain.static) rigid.len else continue;
                for (rigid, 0..) |r, j| {
                    if (r.subject == null and got[j / 64] >> @truncate(j) & 1 != 0 and !try s.covers(j, to)) {
                        continue :next;
                    }
                }
                for (least) |l| if (!try s.covers(to, l)) continue :next;
                try fit.append(s.a, to);
            }
            var best: ?usize = null;
            next: for (fit.items) |r| {
                for (fit.items) |k| if (!try s.covers(r, k) and !try s.covers(k, r)) continue :next;
                if (best == null or !try s.covers(r, best.?)) best = r;
            }
            const to = best orelse rigid.len;
            for (rigid, 0..) |_, j| {
                if (got[j / 64] >> @truncate(j) & 1 != 0 and !try s.covers(j, to)) {
                    return .{ .none = try s.blame(.lifetime, rigid[j].node, x.node) };
                }
            }
            return if (best) |i|
                .{ .rigid = i }
            else
                .{ .none = try s.blame(
                    .lifetime,
                    x.node,
                    if (least.len == 0 or least[0] == rigid.len) constrain.static else rigid[least[0]].node,
                ) };
        }

        /// Whether rigid `j` is known to outlive rigid `i`; the last one is `'static`.
        fn covers(s: *S, j: usize, i: usize) !bool {
            return j == i or j == s.c.rigid.items.len or try s.outlives(j, i);
        }

        // Where each local is live.

        fn ends(s: *S) !void {
            if (s.loans.items.len == 0) return;
            for (s.events.items) |ev| {
                if (ev.whole and ev.owned) {
                    const entry = try s.ended.getOrPut(s.a, ev.local);
                    if (!entry.found_existing) {
                        entry.value_ptr.* = try s.a.dupe(T, &.{s.c.locals[@backingInt(ev.local)]});
                    }
                }
            }
            for (s.events.items) |ev| {
                if (ev.access == .drop and ev.owned) {
                    const entry = try s.ended.getOrPut(s.a, ev.local);
                    if (entry.found_existing) continue;
                    var seen: ArrayList(T) = .empty;
                    try reach.local(&s.c, s.c.locals[@backingInt(ev.local)], &seen);
                    entry.value_ptr.* = seen.items;
                }
            }
        }

        /// The nodes that each local keeps, and those that its drop does. To ask for them can make nodes and edges, so
        /// it comes before every table by node.
        fn layout(s: *S) !void {
            if (s.loans.items.len == 0 or s.refusal != null) return;
            for (s.c.locals, 0..) |t, l| {
                const from = s.nodes.items.len;
                // The caller chooses what it does with the result.
                for (try if (l == 0) s.c.all(t) else s.c.live(t)) |p| try s.nodes.append(s.a, p.node);
                try s.lasts(@fromBackingInt(@as(u32, @intCast(l))), from);
            }
            for (s.ended.keys(), s.ended.values()) |l, seen| {
                const from = s.nodes.items.len;
                for (seen) |t| for (try s.c.live(t)) |p| try s.nodes.append(s.a, p.node);
                try s.lasts(l, from);
            }
        }

        fn lasts(s: *S, l: g.Local, from: usize) !void {
            try s.kinds.append(s.a, .{
                .local = l,
                .nodes = .{ .start = @intCast(from), .len = @intCast(s.nodes.items.len - from) },
            });
        }

        fn arrange(s: *S) !void {
            s.used = try s.a.alloc(u32, s.b.locals.len);
            s.dropped = try s.a.alloc(u32, s.b.locals.len);
            @memset(s.used, none);
            @memset(s.dropped, none);
            for (s.kinds.items[0..s.used.len], s.used) |x, *out| try s.slot(out, x);
            s.drops = @intCast(s.slots.items.len);
            for (s.kinds.items[s.used.len..]) |x| {
                const l = @backingInt(x.local);
                if (s.used[l] != none) try s.slot(&s.dropped[l], x);
            }
            s.under = try s.a.alloc(u32, s.steps.items.len);
            @memset(s.under, none);
            for (s.loans.items, 0..) |loan, i| {
                var at = loan.path;
                while (at != none) : (at = s.steps.items[at].parent) {
                    try s.below.append(s.a, .{ .to = @intCast(i), .next = s.under[at] });
                    s.under[at] = @intCast(s.below.items.len - 1);
                }
            }
            try s.sort();
            try s.liveness();
        }

        /// A slot of its own when a loan reaches one of the nodes.
        fn slot(s: *S, out: *u32, x: Slot) !void {
            for (s.nodes.items[x.nodes.start..][0..x.nodes.len]) |n| {
                if (s.reached(n)) break;
            } else return;
            out.* = @intCast(s.slots.items.len);
            try s.slots.append(s.a, x);
        }

        fn reached(s: *S, n: Node) bool {
            return s.held.after(n, 0) != s.held.width;
        }

        /// The reached blocks, each before its successors where no loop forbids it.
        fn sort(s: *S) !void {
            const seen = try s.a.alloc(bool, s.blocks.len);
            @memset(seen, false);
            const next = try s.a.alloc(u32, s.blocks.len);
            for (next, s.blocks) |*n, block| n.* = block.edges;
            seen[0] = true;
            try s.work.append(s.a, 0);
            while (s.work.items.len != 0) {
                const i = s.work.items[s.work.items.len - 1];
                if (next[i] == s.blocks[i].edges_end) {
                    _ = s.work.pop();
                    try s.order.append(s.a, i);
                    continue;
                }
                const to = s.edges.items[next[i]].to;
                next[i] += 1;
                if (seen[to]) continue;
                seen[to] = true;
                try s.work.append(s.a, to);
            }
            mem.reverse(u32, s.order.items);
            for (s.order.items, 0..) |i, n| next[i] = @intCast(n);
            for (s.edges.items) |e| {
                s.loops = s.loops or next[e.to] <= next[e.from];
                const block = &s.blocks[e.to];
                try s.preds.append(s.a, .{ .to = e.from, .next = block.pred });
                block.pred = @intCast(s.preds.items.len - 1);
            }
        }

        fn liveness(s: *S) !void {
            // By block: what is live at its start, and after them all what is live at its end.
            const live = try s.grid(2 * s.blocks.len, s.slots.items.len);
            s.entries = live;
            const state: Set = .{ .of = live, .len = live.width };
            for (s.order.items) |i| {
                s.blocks[i].queued = true;
                try s.work.append(s.a, i);
            }
            while (s.work.pop()) |i| {
                const block = &s.blocks[i];
                block.queued = false;
                live.load(s.blocks.len + i);
                // The last run of a block sees the final state, so its marks are final too.
                s.backward(block.*, state);
                try live.store(i);
                var next = block.pred;
                while (next != none) {
                    const link = s.preds.items[next];
                    next = link.next;
                    if (!try live.join(s.blocks.len + link.to) or s.blocks[link.to].queued) continue;
                    s.blocks[link.to].queued = true;
                    try s.work.append(s.a, link.to);
                }
            }
        }

        fn grid(s: *S, rows: usize, bits: usize) !*Grid {
            const out = try s.a.create(Grid);
            out.* = try .init(s.a, rows, try math.divCeil(usize, bits, 64));
            return out;
        }

        fn backward(s: *S, block: Block, live: Set) void {
            var i = block.end;
            while (i != block.first) {
                i -= 1;
                const ev = &s.events.items[i];
                const u = s.used[@backingInt(ev.local)];
                const d = s.dropped[@backingInt(ev.local)];
                if (u != none) {
                    if (ev.uses()) {
                        ev.use_ends = !live.has(u);
                        live.put(u, true);
                    } else if (ev.kills()) {
                        ev.use_starts = live.has(u);
                        live.put(u, false);
                    }
                }
                if (d != none) {
                    if (ev.access == .drop and ev.owned) {
                        ev.drop_ends = !live.has(d);
                        live.put(d, true);
                    } else if (ev.kills()) {
                        ev.drop_starts = live.has(d);
                        live.put(d, false);
                    }
                }
            }
        }

        // Where each loan holds.

        fn holds(s: *S, n: Node, id: u32) bool {
            return (Set{ .of = s.held, .row = n, .len = s.held.width }).has(id);
        }

        fn row(s: *S, i: usize) Set {
            return .{ .of = s.held, .row = s.sized + i, .len = s.held.width };
        }

        /// The first conflict with the loans that reach each node now.
        fn decide(s: *S) !?Fault {
            s.off.clearRetainingCapacity();
            s.lost.clearRetainingCapacity();
            s.open = 0;
            s.kept = 0;
            for (s.slots.items, 0..) |x, i| {
                for (s.nodes.items[x.nodes.start..][0..x.nodes.len]) |node| try s.gather(i, node);
            }
            const keep = s.slots.items.len;
            s.pinned = s.row(keep);
            try s.gather(keep, constrain.static);
            try s.gather(keep, constrain.unknown);
            for (s.c.rigid.items) |r| try s.gather(keep, r.node);

            s.holders = try s.a.alloc(u32, s.loans.items.len);
            @memset(s.holders, 0);
            for ([_]*Marks{ &s.on, &s.ending }) |m| m.* = try .init(s.a, s.entries.width);
            for ([_]*Marks{ &s.busy, &s.counted, &s.sharp }) |m| m.* = try .init(s.a, s.held.width);
            var keeps = s.pinned.iterate();
            while (keeps.next()) |l| s.hold(l);

            // One row per block: the drop slots with a value, the loans in scope, those that are active.
            const slots = s.entries.width;
            const n = s.held.width;
            const in = try s.grid(s.blocks.len, 64 * (slots + 2 * n));
            s.full = .{ .of = in, .len = slots };
            s.scope = .{ .of = in, .base = slots, .len = n };
            s.active = .{ .of = in, .base = slots + n, .len = n };
            for (s.dropped[1..][0..s.b.args]) |d| if (d != none) s.full.put(d, true);
            _ = try in.join(0);

            const totals = try s.a.alloc(Totals, s.steps.items.len);
            @memset(totals, .{});
            // Without a loop each block has its last state when it runs first.
            s.totals = if (s.loops) null else totals;
            for (s.order.items) |i| s.blocks[i].queued = true;
            var again = true;
            while (again) {
                again = false;
                for (s.order.items) |i| {
                    const block = &s.blocks[i];
                    if (!block.queued) continue;
                    block.queued = false;
                    in.load(i);
                    if (try s.forward(i)) |f| return f;
                    for (s.edges.items[block.edges..block.edges_end]) |e| {
                        // A call that panics made no value.
                        const made = if (e.unwritten) |l| s.dropped[@backingInt(l)] else none;
                        const had = made != none and s.full.has(made);
                        if (had) s.full.put(made, false);
                        defer if (had) s.full.put(made, true);
                        if (!try in.join(e.to)) continue;
                        s.blocks[e.to].queued = true;
                        again = true;
                    }
                }
            }
            if (!s.loops) return null;
            s.totals = totals;
            for (s.order.items) |i| {
                in.load(i);
                if (try s.forward(i)) |f| return f;
            }
            return null;
        }

        fn gather(s: *S, slot_: usize, n: Node) !void {
            s.held.load(n);
            _ = try s.held.join(s.sized + slot_);
        }

        fn forward(s: *S, i: u32) !?Fault {
            const block = s.blocks[i];
            s.enter(i);
            for (s.events.items[block.first..block.end]) |ev| {
                if (try s.apply(ev)) |f| return f;
                if (!ev.last) continue;
                try s.settle();
                for (s.lost.items) |l| if (s.holders[l] == 0) s.scope.put(l, false);
                s.lost.clearRetainingCapacity();
            }
            var w = s.active.after(0);
            while (w < s.active.len) : (w = s.active.after(w + 1)) s.active.set(w, s.active.word(w) & s.scope.word(w));
            if (s.totals == null) return null;
            w = 0;
            while (true) : (w += 1) {
                w = @min(s.scope.after(w), s.counted.after(w));
                if (w == s.scope.len) break;
                s.counted.set(w, s.scope.word(w) & s.busy.words[w]);
                s.sharp.set(w, s.active.word(w));
            }
            return null;
        }

        /// Brings the holders and the totals from the end of the last block to the start of this one.
        fn enter(s: *S, i: u32) void {
            const entries: Set = .{ .of = s.entries, .row = i, .len = s.entries.width };
            var w: usize = 0;
            while (true) : (w += 1) {
                w = @min(entries.after(w), s.on.after(w), s.ending.after(w));
                if (w == entries.len) break;
                const live = entries.word(w);
                const first = s.drops / 64;
                const uses = if (w < first)
                    ~@as(u64, 0)
                else if (w > first)
                    0
                else
                    (@as(u64, 1) << @truncate(s.drops)) - 1;
                s.ending.set(w, live & ~uses);
                const want = live & (uses | s.full.word(w));
                var changed = want ^ s.on.words[w];
                s.on.set(w, want);
                while (changed != 0) : (changed &= changed - 1) {
                    const plus = want >> @truncate(@ctz(changed)) & 1 != 0;
                    var it = s.row(64 * w + @ctz(changed)).iterate();
                    while (it.next()) |l| if (plus) s.hold(l) else s.release(l);
                }
            }
            w = 0;
            while (true) : (w += 1) {
                w = @min(s.scope.after(w), s.counted.after(w));
                if (w == s.scope.len) return;
                const scope = s.scope.word(w);
                const now = scope & s.busy.words[w];
                if (scope != now) s.scope.set(w, now);
                if (s.totals == null) continue;
                const counted = s.counted.words[w];
                const sharp = s.sharp.words[w];
                var changed = (counted ^ now) | (counted & (sharp ^ s.active.word(w)));
                while (changed != 0) : (changed &= changed - 1) {
                    const bit = changed & ~(changed - 1);
                    const id: u32 = @intCast(64 * w + @ctz(changed));
                    if (counted & bit != 0) s.tallyAs(id, s.classAs(id, sharp & bit != 0), .remove);
                    if (now & bit != 0) s.tally(id, .add);
                }
            }
        }

        fn hold(s: *S, l: u32) void {
            s.holders[l] += 1;
            if (s.holders[l] == 1) s.busy.put(l, true);
        }

        fn release(s: *S, l: u32) void {
            s.holders[l] -= 1;
            if (s.holders[l] == 0) s.busy.put(l, false);
        }

        /// A statement still has what it uses last until it writes.
        fn settle(s: *S) !void {
            for (s.off.items) |x| try s.turn(x, false);
            s.off.clearRetainingCapacity();
        }

        fn turn(s: *S, x: u32, on: bool) !void {
            if (s.on.has(x) == on) return;
            s.on.put(x, on);
            var it = s.row(x).iterate();
            while (it.next()) |l| {
                if (on) {
                    s.hold(l);
                    if (s.holders[l] == 1 and s.scope.has(l)) s.tally(l, .add);
                } else {
                    s.release(l);
                    if (s.holders[l] != 0 or !s.scope.has(l)) continue;
                    s.tally(l, .remove);
                    try s.lost.append(s.a, l);
                }
            }
        }

        /// A value that can be ended holds what its destructor looks at.
        fn owes(s: *S, d: u32) !void {
            const on = s.full.has(d) and s.ending.has(d);
            if (on) try s.turn(d, true) else if (s.on.has(d)) try s.off.append(s.a, d);
        }

        fn apply(s: *S, ev: Event) !?Fault {
            const l = @backingInt(ev.local);
            const u = s.used[l];
            const d = s.dropped[l];
            switch (ev.access) {
                .issue => {
                    const id = ev.path;
                    const held = s.holders[id] != 0;
                    if (held and s.scope.has(id)) s.tally(id, .remove);
                    s.scope.put(id, true);
                    s.active.put(id, false);
                    if (held) s.tally(id, .add) else try s.lost.append(s.a, id);
                },
                .write, .live, .dead => {
                    try s.settle();
                    if (ev.use_starts) try s.turn(u, true);
                    if (d != none) {
                        if (ev.drop_starts) s.ending.put(d, true);
                        s.full.put(d, ev.access == .write);
                        try s.owes(d);
                    }
                    if (try s.check(ev)) |f| return f;
                    if (!ev.cut) return null;
                    var link = s.under[ev.path];
                    while (link != none) {
                        const x = s.below.items[link];
                        link = x.next;
                        if (!s.scope.has(x.to)) continue;
                        if (s.holders[x.to] != 0) s.tally(x.to, .remove);
                        s.scope.put(x.to, false);
                    }
                },
                else => {
                    if (ev.uses() or ev.access == .activate) if (try s.activate(ev)) |f| return f;
                    if (try s.check(ev)) |f| return f;
                    if (ev.access == .suspended) {
                        try s.settle();
                        var it = s.scope.iterate();
                        // The walk can be moved between two turns, and what it owns moves with it. What lies behind a
                        // reference or in a box stays where it is.
                        while (it.next()) |x| {
                            if (s.holders[x] != 0 and s.class(x) != .fake and !s.loans.items[x].through)
                                return .{
                                    .code = .suspended_borrow,
                                    .origin = s.loans.items[x].origin,
                                    .related = ev.origin,
                                };
                        }
                    }
                    if (ev.use_ends) try s.off.append(s.a, u);
                    if (d == none) return null;
                    if (ev.drop_ends) s.ending.put(d, false);
                    if (ev.place.path.len == 0 and (ev.access == .move or ev.access == .drop)) s.full.put(d, false);
                    try s.owes(d);
                },
            }
            return null;
        }

        /// The first use of its temporary makes a two-phase loan exclusive.
        fn activate(s: *S, ev: Event) !?Fault {
            var next = s.reserved[@backingInt(ev.local)];
            while (next != none) {
                const loan = s.loans.items[next];
                const id = next;
                next = loan.next;
                if (!s.scope.has(id) or s.active.has(id)) continue;
                const held = s.holders[id] != 0;
                if (held) s.tally(id, .remove);
                s.scope.put(id, false);
                const other = s.clash(loan.place, loan.path, .deep, .any);
                s.scope.put(id, true);
                s.active.put(id, true);
                if (held) s.tally(id, .add);
                if (other) |x| return .{ .code = switch (s.class(x)) {
                    .shared => .conflict,
                    .fake => .tested,
                    .exclusive, .reserved => .double_mut,
                }, .origin = ev.origin, .related = s.loans.items[x].origin };
            }
            return null;
        }

        fn class(s: *S, id: u32) Class {
            return s.classAs(id, s.loans.items[id].kind == .two_phase and s.active.has(id));
        }

        fn classAs(s: *S, id: u32, active: bool) Class {
            return switch (s.loans.items[id].kind) {
                .shared => .shared,
                .fake => .fake,
                .mutable, .unique_capture => .exclusive,
                .two_phase => if (active) .exclusive else .reserved,
            };
        }

        /// Adds or removes a loan in scope with a holder.
        fn tally(s: *S, id: u32, change: Delta) void {
            if (s.totals != null) s.tallyAs(id, s.class(id), change);
        }

        fn tallyAs(s: *S, id: u32, c: Class, change: Delta) void {
            const totals = s.totals.?;
            const loan = s.loans.items[id];
            const d = @backingInt(change);
            if (!loan.through) {
                s.open +%= d;
                if (s.pinned.has(id)) s.kept +%= d;
            }
            var at = loan.path;
            var shallow = true;
            var ended = true;
            // An access below the place leaves the value there.
            if (c != .fake) totals[at].exact.count(c, change);
            totals[at].below.getPtr(.itself).count(c, change);
            while (at != none) {
                totals[at].below.getPtr(.deep).count(c, change);
                if (shallow) totals[at].below.getPtr(.shallow).count(c, change);
                if (ended) totals[at].below.getPtr(.dropped).count(c, change);
                const x = s.steps.items[at];
                shallow = shallow and !x.deref;
                ended = x.owner or ended and !x.reference;
                at = x.parent;
            }
        }

        const Against = enum { exclusive, writers, held, any };

        /// A loan that overlaps an access.
        fn clash(s: *S, p: g.Place, path_: u32, depth: Depth, against: Against) ?u32 {
            const totals = s.totals orelse return null;
            var n = totals[path_].below.get(depth);
            var at = s.steps.items[path_].parent;
            while (at != none) : (at = s.steps.items[at].parent) n.add(totals[at].exact);
            if (switch (against) {
                .exclusive => n.exclusive,
                .writers => n.exclusive + n.reserved,
                .held => n.total,
                .any => n.total + n.fake,
            } == 0) return null;
            var tested: ?u32 = null;
            var link = s.under[@backingInt(p.local)];
            while (link != none) : (link = s.below.items[link].next) {
                const id = s.below.items[link].to;
                if (!s.scope.has(id) or s.holders[id] == 0) continue;
                switch (s.class(id)) {
                    .shared => if (against != .any and against != .held) continue,
                    .fake => if (against != .any) continue,
                    .reserved => if (against == .exclusive) continue,
                    .exclusive => {},
                }
                const loan = &s.loans.items[id];
                if (!s.meets(loan.place, p, depth, loan.kind == .fake)) continue;
                // A loan that something holds says more.
                if (loan.kind != .fake) return id;
                tested = tested orelse id;
            }
            if (tested) |id| return id;
            // Only the parts of a slice are finer than a path.
            assert(s.parts);
            return null;
        }

        fn meets(s: *S, loan: g.Place, access: g.Place, depth: Depth, fake: bool) bool {
            const x = s.b.projection(loan);
            const y = s.b.projection(access);
            var t = s.shapes.local(loan.local);
            var i: usize = 0;
            var j: usize = 0;
            while (true) {
                var lent: u32 = 0;
                var used: u32 = 0;
                while (i < x.len and x[i] == .downcast) : (i += 1) {
                    lent = x[i].downcast;
                    t = s.shapes.step(t, x[i]) catch return true;
                }
                while (j < y.len and y[j] == .downcast) : (j += 1) used = y[j].downcast;
                if (i == x.len) return !fake or j == y.len or (s.overlay(t) catch true);
                const p = x[i];
                // The path of a union is all of it.
                if (p == .field and (s.overlay(t) catch return true)) return true;
                if (j < y.len) {
                    if (p == .field and y[j] == .field) {
                        if (p.field.index != y[j].field.index or lent != used) return false;
                    } else if (p != .deref and y[j] != .deref and p != .field and y[j] != .field) {
                        if (apart(p, y[j])) return false;
                    } else if (p != .deref or y[j] != .deref) return true;
                    j += 1;
                } else switch (depth) {
                    .deep => return true,
                    .shallow => if (p == .deref) return false,
                    .itself => return false,
                    .dropped => {
                        if (p == .deref and s.ts.tag(t) != .adt) return false;
                        if (p == .field and (s.owner(t) catch return true)) return true;
                    },
                }
                t = s.shapes.step(t, p) catch return true;
                i += 1;
            }
        }

        fn check(s: *S, ev: Event) !?Fault {
            if (s.totals == null) return null;
            const depth: Depth, const against: Against = switch (ev.access) {
                .read, .shared => .{ .deep, .exclusive },
                .peek => .{ .shallow, .exclusive },
                .length => .{ .itself, .exclusive },
                .reserve => .{ .deep, .writers },
                .move => .{ .deep, .held },
                .exclusive => .{ .deep, .any },
                .write, .live, .dead => .{ .shallow, .any },
                .drop => .{ .dropped, .any },
                .returned, .unwound => return try s.leave(ev.access == .unwound),
                .use, .activate, .issue, .suspended => return null,
            };
            const id = s.clash(ev.place, ev.path, depth, against) orelse return null;
            if (s.class(id) == .fake) return .{ .code = .tested, .origin = ev.origin };
            const code: fault.Code = switch (ev.access) {
                .read, .peek, .length => .borrowed_use,
                .shared => if (s.loans.items[id].captured and s.loans.items[id].unique) .before_capture else .conflict,
                .reserve, .exclusive => if (s.loans.items[id].captured and s.loans.items[id].unique)
                    if (ev.capture) .captured_twice else .before_capture
                else if (ev.capture)
                    .capture_after
                else if (s.class(id) == .shared) .conflict else .double_mut,
                .move => .borrowed_move,
                .write => .borrowed_assign,
                .drop => if (ev.replaced) .borrowed_assign else return try s.outlived(id),
                .live, .dead => return try s.outlived(id),
                .returned, .unwound, .use, .activate, .issue, .suspended => unreachable,
            };
            return .{
                .code = code,
                .origin = ev.origin,
                .related = s.loans.items[id].origin,
                .moved_name = if (ev.access == .move) s.b.locals[@backingInt(ev.place.local)].name else .empty,
                .of = if (ev.access == .move)
                    g.placeType(s.ts, s.b.locals, s.b.projections, ev.place) catch null
                else
                    null,
            };
        }

        /// No local survives the body, except in a constant or a static.
        fn leave(s: *S, unwinds: bool) !?Fault {
            if ((if (unwinds) s.kept else s.open) == 0) return null;
            switch (s.q.kind(s.b.owner)) {
                .static, .const_, .assoc_const, .anon_const => return null,
                else => {},
            }
            var it = s.scope.iterate();
            while (it.next()) |id| {
                if (s.holders[id] == 0 or s.loans.items[id].through) continue;
                if (!unwinds or s.pinned.has(id)) return try s.outlived(id);
            }
            unreachable;
        }

        fn outlived(s: *S, id: u32) !Fault {
            const loan = &s.loans.items[id];
            const u = s.used[0];
            const l = @backingInt(loan.place.local);
            if (s.b.locals[l].head == .ends) return .{ .code = .head_temporary, .origin = s.b.locals[l].origin };
            const temporary = l > s.b.args and s.b.locals[l].name == .empty;
            // A constant returns nothing.
            const returned = u != none and s.row(u).has(id) and switch (s.q.kind(s.b.owner)) {
                .static, .const_, .assoc_const, .anon_const => false,
                else => true,
            };
            const code: fault.Code = if (try s.destroys(loan.place))
                .destroyed
            else if (loan.captured and !temporary and (returned or s.handed(id)))
                .captured_escape
            else if (returned) .escape else if (temporary) .temporary else .dangling;
            return .{ .code = code, .origin = loan.origin };
        }

        /// Whether one of the caller's lifetimes or `'static` holds the loan.
        fn handed(s: *S, id: u32) bool {
            for (s.c.rigid.items) |r| if (!r.placeholder and s.holds(r.node, id)) return true;
            return s.holds(constrain.static, id);
        }

        /// Whether the place lies in a value whose own destructor runs.
        fn destroys(s: *S, p: g.Place) !bool {
            var t = s.shapes.local(p.local);
            for (s.b.projection(p)) |x| {
                if (x == .field and try s.owner(t)) return true;
                t = try s.shapes.step(t, x);
            }
            return false;
        }

        fn judge(s: *S) !Loans {
            if (s.loans.items.len == 0) return .accepted;
            if (s.refusal) |e| return .{ .gap = e };
            // Each local has at most two slots.
            const rows = try math.add(usize, s.sized, 2 * s.b.locals.len + 1);
            s.held = try s.grid(rows, s.loans.items.len);
            try s.carry(true);
            try s.arrange();
            const found = try s.decide() orelse {
                // A placeholder is any lifetime, and no loan lives that long.
                for (s.c.rigid.items) |r| {
                    if (r.placeholder and s.reached(r.node)) return .{ .gap = error.GapPlaceholderLoan };
                }
                return if (s.refusal) |e| .{ .gap = e } else .accepted;
            };
            // A conflict counts only when no guess was needed to find it.
            for (s.flows.items) |link| {
                if (link.guess) break;
            } else if (!s.reached(constrain.unknown)) return .{ .fault = found };
            s.held = try s.grid(rows, s.loans.items.len);
            try s.carry(false);
            if (try s.decide()) |f| return .{ .fault = f };
            return .{ .unproved = .{ .code = .unproved_loan, .origin = found.origin, .related = found.related } };
        }

        /// Brings each loan to the nodes that it reaches.
        fn carry(s: *S, guesses: bool) !void {
            for (s.loans.items, 0..) |loan, i| {
                if (guesses or loan.region != constrain.unknown) {
                    s.held.load(loan.region);
                    s.held.at(i / 64).x |= @as(u64, 1) << @truncate(i);
                    if (try s.held.join(loan.region)) try s.wake(loan.region);
                }
            }
            while (s.work.pop()) |n| {
                s.queued[n] = false;
                s.held.load(n);
                var next = s.heads[n];
                while (next != none) {
                    const link = s.flows.items[next];
                    next = link.next;
                    if (link.guess and !guesses) continue;
                    if (try s.held.join(link.to)) try s.wake(link.to);
                }
            }
        }

        fn trace(s: *S) !void {
            s.reserved = try s.a.alloc(u32, s.b.locals.len);
            @memset(s.reserved, none);
            for (s.b.locals) |_| try s.steps.append(s.a, .{ .parent = none });
            s.blocks[0].seen = true;
            try s.work.append(s.a, 0);
            while (s.work.pop()) |i| {
                s.current = i;
                const block = &s.blocks[i];
                block.first = @intCast(s.events.items.len);
                block.edges = @intCast(s.edges.items.len);
                try s.collect(s.b.blocks[i]);
                block.end = @intCast(s.events.items.len);
                block.edges_end = @intCast(s.edges.items.len);
            }
            try s.ends();
            try s.layout();
        }

        fn run(s: *S) !Proof {
            try s.c.run();
            if (try s.lend()) try s.trace();
            s.sized = s.c.seal();
            try s.prepare();
            try s.promises();
            var proof: Proof = .{};
            try s.add(s.c.hard.items);
            proof.loans = try s.judge();
            try s.add(s.c.returned.items);
            for (s.c.rigid.items, 0..) |r, i| try s.start(r.node, i);
            for (s.loans.items) |loan| try s.start(loan.region, s.c.rigid.items.len);
            try s.spread();
            proof.refuted = try s.refuted();
            if (s.c.own_hidden.len != 0) try s.c.needs.?.put(s.a, s.b.owner, s.needs.keys());
            return proof;
        }

        /// The proof of a body that `prove` need not check. Where asked, the full check has to find the same.
        fn shortcut(s: *S) !Proof {
            if (!@import("builtin").is_test and second == null) return .{};
            const same = if (s.run()) |p| p.refuted == null and p.loans == .accepted else |_| false;
            _ = seconds.fetchAdd(1, .monotonic);
            if (second) |fd| _ = std.c.write(fd, if (same) "." else "X", 1);
            return if (same) .{} else error.ShortcutDiffers;
        }
    };
}

/// Whether two parts of one array or slice have no element in common.
fn apart(x: g.Projection, y: g.Projection) bool {
    return switch (x) {
        .constant_index => |p| switch (y) {
            .constant_index => |k| if (p.from_end == k.from_end) p.offset != k.offset
                // The shortest slice puts them closest.
            else p.offset + k.offset < @max(p.min_len, k.min_len),
            .subslice => |k| if (p.from_end)
                k.from_end and p.offset <= k.to
            else
                p.offset < k.from or !k.from_end and p.offset >= k.to,
            else => false,
        },
        .subslice => |p| switch (y) {
            .constant_index => apart(y, x),
            .subslice => |k| !p.from_end and !k.from_end and (p.to <= k.from or k.to <= p.from),
            else => false,
        },
        else => false,
    };
}

/// `facts.args` instantiate the owner; `facts.paid` gets the outlives predicates that the
/// constraints cover, and is null when the body owes none.
pub fn prove(a: A, types: ty.Types, q: anytype, cache: *solve.Cache, b: *const g.Body, facts: *const Facts) !Proof {
    var ts = types;
    if (ts.local == null) {
        ts.local = try a.create(ty.Types.Local);
        try ts.local.?.init(a);
    }
    const blocks = try a.alloc(Block, b.blocks.len);
    @memset(blocks, .{});
    var s: Analysis(@TypeOf(q)) = .{
        .a = a,
        .ts = ts,
        .q = q,
        .b = b,
        .shapes = .{ .a = a, .ts = ts, .b = b },
        .c = .{
            .a = a,
            .ts = ts,
            .q = q,
            .cache = cache,
            .b = b,
            .at = b.blocks[0].origin,
            .args = facts.args,
            .coroutine = if (facts.coroutine) |c| c.ty else null,
            .guarded = facts.guarded.count() != 0,
            .paid = facts.paid,
            .thorough = facts.thorough,
            .needs = facts.needs,
            .table = facts.part.tableFor(a, ts, b.owner),
        },
        .movable = if (facts.coroutine) |c| c.kind == .gen else false,
        .blocks = blocks,
        .at = b.blocks[0].origin,
    };
    // The synthetic call has no body-check debts to force this pass.
    // Even without a visible region its impl can require `A: 'static`.
    if (b.owing < b.locals.len) return s.run();
    // Without a region nothing can fail.
    if (facts.paid == null) for (b.locals) |l| {
        if (!try s.c.quiet(l.ty)) break;
    } else return .{};
    if (facts.paid == null and
        facts.coroutine == null and
        try chosen(q, b.owner) and
        try constantData(q, ts, b) and
        !try s.lend())
    {
        // Nobody else relates the lifetimes of the promoted constants. Each of them lists them all.
        for (b.promoted) |x| {
            if (!try constantData(q, ts, x)) break;
        } else return s.shortcut();
    }
    return s.run();
}

/// A file that gets a character for each body whose shortcut the full check was asked about. Set: ask. Tests always do.
pub var second: ?std.c.fd_t = null;
/// How many bodies that was here.
pub var seconds: std.atomic.Value(u32) = .init(0);

/// Whether no lifetime around the body is one that it cannot choose, as those of its impl or function are.
fn chosen(q: anytype, owner: ids.Def) !bool {
    var next: ?*const @import("../../types/query.zig").Generics = try q.generics(owner);
    while (next) |of| : (next = of.parent) {
        if (of.late_regions != 0) return false;
        for (of.own) |p| if (p.sort == .region) return false;
    }
    return true;
}

/// Whether the body only puts constants together and nothing in it names a lifetime. `'static` for each lifetime of
/// such a body solves all that `constrain` would ask, so without a loan nothing can fail, whatever the size of the
/// table.
fn constantData(q: anytype, ts: ty.Types, b: *const g.Body) !bool {
    if (b.args != 0 or b.claims.len != 0 or b.written.len != 0 or b.annotations.len != 0 or b.asms.len != 0) {
        return false;
    }
    for (b.blocks) |x| switch (x.terminator) {
        .goto, .return_ => {},
        else => return false,
    };
    for (b.locals) |l| if (!free(ts, l.ty)) return false;
    for (b.statements) |st| switch (st) {
        .storage_live, .storage_dead => {},
        .assign => |x| switch (x.value) {
            .use, .repeat, .ref => {},
            .cast => |v| if (v.kind != .unsize or !slices(ts, v.ty)) return false,
            .aggregate => |v| switch (v.kind) {
                .array, .tuple => {},
                .adt => |of| for (try q.predicates(of.def)) |p| {
                    // `for<'a> T: Tr<'a>` asks for more than `'static`.
                    if (ts.tag(p) != .is_trait or ts.field(p, .is_trait, .trait) != q.lang(.sized)) return false;
                },
                else => return false,
            },
            else => return false,
        },
        else => return false,
    };
    var last: ty.Ty = .err;
    for (b.operands) |op| {
        if (op == .constant) {
            const c = op.constant;
            if (c.value == .item and c.value.item.args != ty.List.no_args) return false;
            if (c.ty == last) continue;
            if (!free(ts, c.ty) or ts.tag(c.ty) == .fn_def and ts.field(c.ty, .fn_def, .args) != ty.List.no_args) {
                return false;
            }
            last = c.ty;
        }
    }
    return true;
}

/// Erased lifetimes are the only ones in `t`, and no binder has any.
fn free(ts: ty.Types, t: ty.Ty) bool {
    const f = ts.flags(t);
    return !(f.has_infer or
        f.has_param or
        f.has_alias or
        f.has_region or
        f.has_placeholder or
        f.has_err or
        f.has_unevaluated) and f.outer == 0;
}

fn slices(ts: ty.Types, t: ty.Ty) bool {
    return switch (ts.get(t)) {
        inline .ref, .ptr => |x| ts.tag(x.ty) == .slice,
        else => false,
    };
}
