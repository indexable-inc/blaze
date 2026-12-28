//! Decides what each scheduled drop of a built body ends. One rule covers whole
//! values, fields, elements, enum payloads and the contents of a box: every part
//! that some move takes is a node, and the analysis knows at each point whether
//! the node may be live and whether it may be gone. A drop of a node that is
//! always live runs, one that is never live disappears, and only a node that
//! can be either has a flag. A destructor consumes its value even when it
//! unwinds, and a call initializes its destination only on the normal edge. After a
//! `match`, an enum is known not to be in the variants whose tests failed, so a drop
//! of what holds nothing in the others disappears too.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const Order = @import("../order.zig").Order;
const Work = @import("../order.zig").Work;
const ty = @import("../../types/ty.zig");
const types = @import("../../types/mod.zig");
const paths = @import("../paths.zig");
const Origin = @import("../../body/hir.zig").Origin;
const Facts = @import("../build/facts.zig").Facts;
const States = @import("../states.zig").States;
const Masks = @import("../states.zig").Masks;
const A = std.mem.Allocator;
const Key = paths.Key;
const Run = paths.Run;
const ArrayList = std.ArrayList;
const assert = std.debug.assert;
const math = std.math;

const live_state = "live";
const none = math.maxInt(u32);

/// `q` is null for a body without items.
pub fn elaborate(a: A, ts: ty.Types, q: anytype, b: *const g.Body, facts: Facts) !g.Body {
    if (b.phase != .built) return error.ExpectedBuiltBody;
    var rewrite = false;
    var drops = false;
    var suspended = facts.coroutine != null;
    for (b.blocks) |block| switch (block.terminator) {
        .false_edge, .false_unwind => rewrite = true,
        .drop => drops = true,
        .yield => suspended = true,
        .assert,
        .goto,
        .switch_int,
        .return_,
        .unwind_resume,
        .unwind_terminate,
        .unreachable_,
        .canceled,
        .call,
        .tail_call,
        => {},
    };
    for (b.statements) |stmt| switch (stmt) {
        .ascribe, .mention, .fake_read => rewrite = true,
        .assign => |x| if (x.value == .ref) {
            rewrite = true;
        },
        .set_discriminant, .storage_dead, .storage_live, .assume, .copy_nonoverlapping => {},
    };
    var out = b.*;
    out.phase = if (suspended) .checked else .lowered;
    out.annotations = &.{};
    out.written = &.{};
    var s = Pass(@TypeOf(q)){
        .a = a,
        .ts = ts,
        .solver = if (@TypeOf(q) == @TypeOf(null)) {} else .{ .q = q },
        .b = b,
        .facts = facts,
    };
    if (!drops and !rewrite) return s.audited(out);

    try s.blocks.resize(a, b.blocks.len);
    try s.stmts.ensureTotalCapacity(a, b.statements.len);
    try s.origins.ensureTotalCapacity(a, b.statements.len);
    if (drops) {
        try s.operands.appendSlice(a, b.operands);
        try s.projections.appendSlice(a, b.projections);
        try s.targets.appendSlice(a, b.targets);
        try s.locals.appendSlice(a, b.locals);
        try s.collect();
        try s.solve();
        if (b.session.len != 0) out.session = try s.sessionFlags();
        try s.assignFlags();
    }
    for (b.blocks, 0..) |block, i| try s.lowerBlock(block, i);
    publishBody(&s, &out, drops);
    out = try s.audited(out);
    if (comptime @TypeOf(q) != @TypeOf(null)) {
        if (drops and facts.endings.count() != 0) {
            try s.expand(0);
            publishBody(&s, &out, true);
            try @import("ending.zig").lower(&s, &out);
            publishBody(&s, &out, true);
        }
    }
    return out;
}

fn publishBody(s: anytype, out: *g.Body, drops: bool) void {
    if (drops) {
        out.projections = s.projections.items;
        out.targets = s.targets.items;
        out.operands = s.operands.items;
        out.locals = s.locals.items;
        out.owing = @intCast(s.b.locals.len);
    }
    out.statements = s.stmts.items;
    out.statement_origins = s.origins.items;
    out.blocks = s.blocks.items;
}

/// Initialization has removed the ends that cannot run. Expose the rest as
/// ordinary calls for checking, preserving false edges and type ascriptions.
/// Elaboration still needs the original drops to decide their flags.
pub fn forLoans(a: A, ts: ty.Types, b: *const g.Body, facts: Facts) !g.Body {
    if (facts.linear.teardown.count() == 0) return b.*;
    var s = Pass(@TypeOf(null)){ .a = a, .ts = ts, .b = b, .facts = facts, .solver = {} };
    for (b.blocks, 0..) |block, i| {
        if (block.terminator != .drop) continue;
        const d = block.terminator.drop;
        const with = d.with orelse continue;
        if (s.blocks.items.len == 0) {
            try s.blocks.appendSlice(a, b.blocks);
            try s.stmts.appendSlice(a, b.statements);
            try s.origins.appendSlice(a, b.statement_origins);
            try s.locals.appendSlice(a, b.locals);
            try s.operands.appendSlice(a, b.operands);
        }
        s.origin = b.locals[@backingInt(d.place.local)].origin;
        const t = try g.placeType(ts, b.locals, b.projections, d.place);
        const call = try s.contextCall(d.place, t, with.call, d.target, d.unwind, block.cleanup);
        s.blocks.items[i].terminator = .{ .goto = call };
    }
    if (s.blocks.items.len == 0) return b.*;
    var out = b.*;
    out.blocks = s.blocks.items;
    out.statements = s.stmts.items;
    out.statement_origins = s.origins.items;
    out.locals = s.locals.items;
    out.operands = s.operands.items;
    out.owing = @intCast(b.locals.len);
    return out;
}

const Node = struct {
    /// An element taken by a run has the run's place here. `placeOf` gives its own.
    place: g.Place,
    t: ty.Ty,
    parent: u32,
    /// Which part of its parent it is, as in its key.
    index: u32 = 0,
    first: u32 = none,
    next: u32 = none,
    /// How the parts below it divide it, once one of them is a node. All divide it the same way.
    division: ?@FieldType(Key, "kind") = null,
    /// Its bit, then the end of the bits below it: parts are numbered in preorder.
    bit: u32 = 0,
    end: u32 = 0,
    flag: ?g.Local = null,
    /// A binding in scope ends this value as a whole, so nothing below it has a node.
    whole: bool = false,
};

/// May be live, may be gone, and may have been taken without what is around it. What lies in a variant that the enum
/// is not in is gone, and its flag stays set: only a test of the variant leads to it.
const Word = struct {
    live: u64 = 0,
    gone: u64 = 0,
    split: u64 = 0,

    pub fn join(self: *Word, src: Word) bool {
        const old = self.*;
        self.live |= src.live;
        self.gone |= src.gone;
        self.split |= src.split;
        return !std.meta.eql(old, self.*);
    }
};
/// What a run of events does to the words it touches.
const Effect = struct { touched: u64 = 0, live: u64 = 0, split: u64 = 0 };
/// A word of the state before some of its parts were ruled out.
const Was = struct { word: usize, state: Word };
const Edit = struct { word: u32, effect: Effect };

const Kind = enum { move, write };
/// With a `run`, the elements of `node` that it holds and that have a node.
const Found = struct { node: u32 = none, below: bool = false, run: ?Run = null };
/// Where a drop continues. The panic edge is that of the last part.
const Exit = struct { target: g.Block, unwind: g.Unwind };

fn Pass(comptime Q: type) type {
    return struct {
        a: A,
        ts: ty.Types,
        b: *const g.Body,
        facts: Facts,
        phase: enum { collect, solve, emit } = .collect,

        roots: []u32 = &.{},
        ids: IdMap(Key, u32) = .empty,
        nodes: ArrayList(Node) = .empty,
        /// The node of each bit.
        order: []u32 = &.{},
        width: usize = 0,
        /// By block.
        states: States(Word) = undefined,
        /// What the statements of the block at hand do so far, and the words of it that are not empty.
        effect: []Effect = &.{},
        touched: ArrayList(u32) = .empty,
        edits: ArrayList(Edit) = .empty,
        /// Where the edits of each block end.
        ends: []usize = &.{},
        flags: usize = 0,
        fields_of: IdMap(struct { t: ty.Ty, variant: u32 }, []const ty.Arg) = .empty,
        solver: if (Q == @TypeOf(null)) void else struct { q: Q, made: ?*Solver = null },

        values: [2]g.Operand = undefined,
        origin: Origin = undefined,
        cleanup: bool = false,
        resume_block: ?g.Block = null,
        expanded: usize = 0,

        operands: ArrayList(g.Operand) = .empty,
        projections: ArrayList(g.Projection) = .empty,
        locals: ArrayList(g.LocalInfo) = .empty,
        blocks: ArrayList(g.BlockInfo) = .empty,
        stmts: ArrayList(g.Statement) = .empty,
        origins: ArrayList(Origin) = .empty,
        targets: ArrayList(g.Target) = .empty,

        const S = @This();
        const Solver = types.solve.Solver(Q);

        /// Tests check every body here, also one that ends nothing.
        fn audited(s: *S, out: g.Body) !g.Body {
            if (!@import("builtin").is_test) return out;
            const audit = @import("audit.zig");
            for (s.nodes.items) |node| {
                if (node.whole and !s.facts.contexts.contains(node.t)) {
                    audit.skip(.drop_with);
                    return out;
                }
            }
            try audit.run(s, &out, s.b.locals.len);
            return out;
        }

        // The nodes.

        fn collect(s: *S) !void {
            s.roots = try s.a.alloc(u32, s.b.locals.len);
            @memset(s.roots, none);
            for (s.b.blocks) |block| {
                if (block.terminator == .drop) {
                    const l = block.terminator.drop.place.local;
                    if (s.roots[@backingInt(l)] != none) continue;
                    s.roots[@backingInt(l)] = @intCast(s.nodes.items.len);
                    try s.nodes.append(s.a, .{ .place = .of(l), .t = s.b.locals[@backingInt(l)].ty, .parent = none });
                }
            }
            // A contextual drop comes first, because no part below it is a node.
            for ([_]bool{ true, false }) |contextual| {
                for (s.b.blocks) |block| {
                    if (block.terminator != .drop or (block.terminator.drop.with != null) != contextual) continue;
                    const found = try s.findValue(block.terminator.drop.place, true);
                    if (contextual and found.node != none) s.nodes.items[found.node].whole = true;
                }
            }
            for (s.b.statements, s.b.statement_origins) |stmt, o| try s.uses(stmt, o);
            for (s.b.blocks) |block| try s.used(block.terminator, block.origin);

            const n = s.nodes.items.len;
            s.order = try s.a.alloc(u32, n);
            s.width = math.divCeil(usize, n, 64) catch unreachable;
            var bit: u32 = 0;
            for (s.roots) |root| {
                var id = root;
                while (id != none) {
                    const node = &s.nodes.items[id];
                    node.bit = bit;
                    s.order[bit] = id;
                    bit += 1;
                    if (node.first != none) {
                        id = node.first;
                        continue;
                    }
                    while (true) {
                        const done = &s.nodes.items[id];
                        done.end = bit;
                        id = if (id == root) none else if (done.next != none) done.next else {
                            id = done.parent;
                            continue;
                        };
                        break;
                    }
                }
            }
        }

        fn find(s: *S, p: g.Place, create: bool) !Found {
            var id = s.roots[@backingInt(p.local)];
            if (id == none) return .{};
            for (s.b.projection(p), 1..) |step, len| {
                const node = s.nodes.items[id];
                if (node.whole) return .{ .node = id, .below = true };
                if (Run.of(s.ts, node.t, step)) |reach| {
                    if (create) {
                        for (reach.from..reach.to) |i| {
                            const key = Run.key(id, i);
                            if (!s.ids.contains(key)) _ = try s.add(key, p, s.ts.get(node.t).array.elem);
                        }
                    }
                    return .{ .node = id, .run = reach };
                }
                const key = Key.of(s.ts, node.t, id, step) orelse return .{};
                const part: g.Place = .{ .local = p.local, .path = .{ .start = p.path.start, .len = @intCast(len) } };
                id = s.ids.get(key) orelse
                    if (create) try s.add(key, part, try g.stepType(s.ts, node.t, step)) else return .{};
            }
            return .{ .node = id };
        }

        /// `find`, for what ends or is written as one value. No run does: the graph validator refuses it.
        fn findValue(s: *S, p: g.Place, create: bool) !Found {
            const found = try s.find(p, create);
            assert(found.run == null);
            return found;
        }

        fn add(s: *S, key: Key, place: g.Place, t: ty.Ty) !u32 {
            const up = &s.nodes.items[key.parent];
            if (up.division) |kind| if (kind != key.kind) return error.MixedDropParts;
            const new = math.cast(u32, s.nodes.items.len) orelse return error.TooManyDropPaths;
            const node: Node = .{
                .place = place,
                .t = t,
                .parent = key.parent,
                .index = key.index,
                .next = up.first,
            };
            up.first = new;
            up.division = key.kind;
            try s.ids.put(s.a, key, new);
            try s.nodes.append(s.a, node);
            return new;
        }

        /// Few elements of a run need a place of their own, so each gets it when it is first asked for.
        fn placeOf(s: *S, id: u32) !g.Place {
            const node = &s.nodes.items[id];
            var base = node.place;
            if (base.path.len == 0) return base;
            base.path.len -= 1;
            if (s.projections.items[base.path.start + base.path.len] == .subslice) {
                const array = s.nodes.items[node.parent].t;
                node.place = try s.project(base, paths.element(s.ts, array, node.index));
            }
            return node.place;
        }

        pub fn droppable(s: *const S, t: ty.Ty) bool {
            if (s.facts.behavior.get(t)) |mode| return mode == .drop;
            return switch (s.ts.get(t)) {
                .prim, .arbitrary_int, .ref, .ptr, .fn_ptr, .fn_def => false,
                .tuple => |tuple| for (s.ts.items(tuple.elems)) |elem| {
                    if (s.droppable(elem.term())) break true;
                } else false,
                .array => |array| s.droppable(array.elem),
                // The glue of the whole type decides, and it names what it cannot.
                else => true,
            };
        }

        // The state.

        fn bitOf(s: *const S, comptime row: []const u8, bit: u32) bool {
            return @field(s.states.get(bit / 64), row) >> @intCast(bit % 64) & 1 != 0;
        }

        fn dynamic(s: *const S, id: u32) bool {
            const bit = s.nodes.items[id].bit;
            return s.bitOf(live_state, bit) and s.bitOf("gone", bit);
        }

        /// Something below was taken on its own.
        fn divided(s: *const S, id: u32) bool {
            const node = s.nodes.items[id];
            var it: Masks = .{ .at = node.bit + 1, .end = node.end };
            while (it.next()) |m| if (s.states.get(m.word).split & m.bits != 0) return true;
            return false;
        }

        /// Whether a drop of a part that may be live has something to end.
        fn owes(s: *S, id: u32) anyerror!bool {
            const node = s.nodes.items[id];
            if (!s.bitOf(live_state, node.bit)) return false;
            var it: Masks = .{ .at = node.bit, .end = node.end };
            while (it.next()) |m| {
                if (~s.states.get(m.word).live & m.bits != 0) break;
            } else return true;
            return switch (node.division.?) {
                .box, .element => true,
                .field => s.owesField(id, id, 0),
                .variant => blk: {
                    if (try s.unnamed(id)) break :blk true;
                    var child = node.first;
                    while (child != none) : (child = s.nodes.items[child].next) {
                        if (s.bitOf(live_state, s.nodes.items[child].bit) and
                            try s.owesField(child, id, s.nodes.items[child].index))
                        {
                            break :blk true;
                        }
                    }
                    break :blk false;
                },
            };
        }

        fn owesField(s: *S, id: u32, owner: u32, variant: u32) !bool {
            for (try s.fields(s.nodes.items[owner].t, variant), 0..) |f, i| {
                if (!s.droppable(f.term())) continue;
                if (try s.owes(s.ids.get(.{ .parent = id, .index = @intCast(i), .kind = .field }) orelse return true)) {
                    return true;
                }
            }
            return false;
        }

        /// Whether a variant that no path takes apart owes a drop.
        fn unnamed(s: *S, id: u32) !bool {
            if (comptime Q == @TypeOf(null)) return true;
            const t = s.nodes.items[id].t;
            if (s.ts.tag(t) != .adt) return true;
            for (0..(try s.solver.q.adt(s.ts.get(t).adt.def)).variants.len) |i| {
                if (s.ids.contains(.{ .parent = id, .index = @intCast(i), .kind = .variant })) continue;
                for (try s.fields(t, @intCast(i))) |f| if (s.droppable(f.term())) return true;
            }
            return false;
        }

        /// The enum whose variant the switch at the end of a block tests, when some path takes one apart.
        fn tested(s: *S, block_info: g.BlockInfo) !?u32 {
            const x = block_info.terminator.switch_int;
            const r = block_info.statements;
            if (x.names != .variants or r.len == 0 or s.roots.len == 0) return null;
            const last = s.b.statements[r.start + r.len - 1];
            const tag = switch (x.value) {
                inline .copy, .move => |p| p,
                .constant => return null,
            };
            if (last != .assign or
                last.assign.value != .discriminant or
                tag.path.len != 0 or
                last.assign.place.path.len != 0 or
                last.assign.place.local != tag.local)
            {
                return null;
            }
            const found = try s.find(last.assign.value.discriminant, false);
            return if (found.node == none or found.below or s.nodes.items[found.node].division != .variant)
                null
            else
                found.node;
        }

        /// Rules out the variants that the enum is not in on one edge of a switch, and says what their parts were.
        /// Null: the edge that no target names.
        fn rule(s: *S, id: u32, targets: []const g.Target, value: ?u128, was: *ArrayList(Was)) !void {
            was.clearRetainingCapacity();
            var child = s.nodes.items[id].first;
            while (child != none) : (child = s.nodes.items[child].next) {
                const variant = s.nodes.items[child].index;
                const here = if (value) |v| v == variant else for (targets) |x| {
                    if (x.value == variant) break false;
                } else true;
                if (here) continue;
                var it: Masks = .{ .at = s.nodes.items[child].bit, .end = s.nodes.items[child].end };
                while (it.next()) |m| {
                    const w = s.states.at(m.word);
                    try was.append(s.a, .{ .word = m.word, .state = w.* });
                    w.live &= ~m.bits;
                    w.gone |= m.bits;
                }
            }
        }

        /// The state of a part and of everything below it, and the flags that follow it.
        fn turn(s: *S, id: u32, live: bool, o: Origin) !void {
            const node = s.nodes.items[id];
            if (s.phase == .emit and s.flags != 0) {
                for (s.order[node.bit..node.end]) |i| {
                    const n = s.nodes.items[i];
                    const known = if (live) !s.bitOf("gone", n.bit) else !s.bitOf(live_state, n.bit);
                    if (n.flag) |f| if (!known) try s.writeFlag(f, live, o);
                }
            }
            var it: Masks = .{ .at = node.bit, .end = node.end };
            while (it.next()) |m| {
                if (s.phase == .solve) {
                    const e = try s.touch(m.word);
                    e.touched |= m.bits;
                    e.split &= ~m.bits;
                    if (live) e.live |= m.bits else e.live &= ~m.bits;
                } else {
                    const w = s.states.at(m.word);
                    w.split &= ~m.bits;
                    if (live) {
                        w.live |= m.bits;
                        w.gone &= ~m.bits;
                    } else {
                        w.live &= ~m.bits;
                        w.gone |= m.bits;
                    }
                }
            }
            if (live or node.parent == none) return;
            const bit = @as(u64, 1) << @intCast(node.bit % 64);
            if (s.phase == .solve) {
                (try s.touch(node.bit / 64)).split |= bit;
            } else {
                s.states.at(node.bit / 64).split |= bit;
            }
        }

        /// `turn`, for each part that a place stands for.
        fn turnFound(s: *S, found: Found, live: bool, o: Origin) !void {
            const reach = found.run orelse return s.turn(found.node, live, o);
            var child = s.nodes.items[found.node].first;
            while (child != none) : (child = s.nodes.items[child].next) {
                if (reach.has(s.nodes.items[child].index)) try s.turn(child, live, o);
            }
        }

        fn touch(s: *S, word: usize) !*Effect {
            const e = &s.effect[word];
            if (e.touched | e.split == 0) try s.touched.append(s.a, @intCast(word));
            return e;
        }

        /// What borrows a place to change it can put it in any variant.
        fn lend(s: *S, p: g.Place) !void {
            if (s.phase == .collect or s.roots.len == 0) return;
            const found = try s.find(p, false);
            if (found.node == none) return;
            const flags = s.flags;
            defer s.flags = flags;
            // A flag below is set already.
            s.flags = 0;
            try s.turnFound(found, true, undefined);
        }

        fn event(s: *S, kind: Kind, p: g.Place, o: Origin) !void {
            if (s.roots.len == 0) return;
            if (s.phase == .collect) {
                if (kind == .move and s.droppable(try g.placeType(s.ts, s.b.locals, s.b.projections, p))) {
                    _ = try s.find(p, true);
                }
                return;
            }
            const path = s.b.projection(p);
            // An empty run takes nothing, also out of a value that ends as a whole.
            if (path.len != 0 and path[path.len - 1] == .subslice and
                paths.count(s.ts, try g.placeType(s.ts, s.b.locals, s.b.projections, p)) == 0) return;
            const found = try s.find(p, false);
            if (found.node == none) return;
            if (found.below) {
                // Initialization proved that a contextual value moved in part is owed nowhere.
                const last = path[path.len - 1];
                const held = last != .field or s.facts.linear.holds(last.field.ty);
                if ((kind == .write) == held) return error.GapTeardownPart;
                if (kind == .move and s.droppable(s.nodes.items[found.node].t)) return error.GapTeardownPart;
                if (kind == .write) return;
            }
            try s.turnFound(found, kind == .write, o);
        }

        fn run(s: *S, block_index: usize) !void {
            const block_info = s.b.blocks[block_index];
            const r = block_info.statements;
            for (s.b.statements[r.start..][0..r.len], s.b.statement_origins[r.start..][0..r.len]) |stmt, o| {
                try s.uses(stmt, o);
                try s.defines(stmt, o);
            }
            try s.used(block_info.terminator, block_info.origin);
        }

        fn solve(s: *S) !void {
            const n = s.b.blocks.len;
            const w = s.width;
            s.phase = .solve;
            s.effect = try s.a.alloc(Effect, w);
            @memset(s.effect, .{});
            s.ends = try s.a.alloc(usize, n);
            for (s.ends, 0..) |*end_, i| {
                try s.run(i);
                for (s.touched.items) |word| {
                    try s.edits.append(s.a, .{ .word = word, .effect = s.effect[word] });
                    s.effect[word] = .{};
                }
                s.touched.clearRetainingCapacity();
                end_.* = s.edits.items.len;
            }
            s.phase = .emit;
            s.states = try .init(s.a, n, w);
            for (s.roots, 0..) |root, l| {
                if (root != none) {
                    try s.turn(root, l > 0 and l <= s.b.args, undefined);
                }
            }

            const order: Order = try .init(s.a, s.b);
            const Queue = struct {
                order: Order,
                work: Work,
                /// By position.
                seen: []bool,

                fn flow(q: *@This(), p: *S, to: g.Block) !void {
                    const at = q.order.at[@backingInt(to)];
                    if (!try p.states.join(@backingInt(to)) and q.seen[at]) return;
                    q.seen[at] = true;
                    q.work.put(at);
                }

                fn unwind(q: *@This(), p: *S, to: g.Unwind) !void {
                    switch (to) {
                        .cleanup => |x| try q.flow(p, x),
                        .resume_, .terminate, .unreachable_ => {},
                    }
                }
            };
            const seen = try s.a.alloc(bool, order.blocks.len);
            @memset(seen, false);
            var was: ArrayList(Was) = .empty;
            var queue: Queue = .{ .order = order, .work = try .init(s.a, order.blocks.len, .forward), .seen = seen };
            try queue.flow(s, .entry);
            while (queue.work.pop()) |at| {
                const i = @backingInt(order.blocks[at]);
                s.before(i);
                switch (s.b.blocks[i].terminator) {
                    .goto => |to| try queue.flow(s, to),
                    .false_edge => |x| try queue.flow(s, x.real),
                    .false_unwind => |x| try queue.flow(s, x.real),
                    .switch_int => |x| {
                        const targets = s.b.targets[x.targets.start..][0..x.targets.len];
                        const id = try s.tested(s.b.blocks[i]);
                        for (0..targets.len + 1) |k| {
                            const to = if (k < targets.len) targets[k].block else x.otherwise orelse break;
                            if (id) |e| try s.rule(e, targets, if (k < targets.len) targets[k].value else null, &was);
                            try queue.flow(s, to);
                            // Two variants can share a word.
                            while (id != null) {
                                s.states.at((was.getLastOrNull() orelse break).word).* = was.pop().?.state;
                            }
                        }
                    },
                    .assert => |x| {
                        try queue.flow(s, x.target);
                        try queue.unwind(s, x.unwind);
                    },
                    .drop => |x| {
                        const found = try s.findValue(x.place, false);
                        // `end` leaves nothing that could unwind of a value that is gone on every path.
                        const runs = found.node == none or try s.owes(found.node);
                        if (found.node != none) try s.turn(found.node, false, undefined);
                        try queue.flow(s, x.target);
                        if (runs) try queue.unwind(s, x.unwind);
                    },
                    .call => |x| {
                        try queue.unwind(s, x.unwind);
                        const to = x.target orelse continue;
                        try s.event(.write, x.dest, undefined);
                        try queue.flow(s, to);
                    },
                    .yield => |x| {
                        if (x.on_drop) |to| try queue.flow(s, to);
                        try s.event(.write, x.resume_arg, undefined);
                        try queue.flow(s, x.resume_at);
                    },
                    .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled, .tail_call => {},
                }
            }
        }

        /// The state where the block's terminator starts to act.
        fn before(s: *S, i: usize) void {
            s.states.load(i);
            for (s.edits.items[if (i == 0) 0 else s.ends[i - 1]..s.ends[i]]) |edit| {
                const w = s.states.at(edit.word);
                const e = edit.effect;
                w.* = .{
                    .live = w.live & ~e.touched | e.live,
                    .gone = w.gone & ~e.touched | e.touched & ~e.live,
                    .split = w.split & ~e.touched | e.split,
                };
            }
        }

        /// Later statements can turn a known state into a conditional drop. Remember
        /// each path from the first cell that distinguishes it, parent before child.
        fn sessionFlags(s: *S) ![]const g.SessionLocal {
            var result: ArrayList(g.SessionLocal) = .empty;
            try result.appendSlice(s.a, s.b.session);
            for (s.b.session) |slot| {
                const id = s.roots[@backingInt(slot.local)];
                if (id == none) continue;
                const root = s.nodes.items[id];
                for (s.order[root.bit..root.end]) |part| {
                    try result.append(s.a, .{ .local = try s.flag(part), .flag_of = try s.placeOf(part) });
                }
            }
            return result.items;
        }

        fn assignFlags(s: *S) !void {
            for (s.b.blocks, 0..) |block_info, i| {
                if (block_info.terminator != .drop) continue;
                const found = try s.findValue(block_info.terminator.drop.place, false);
                if (found.node == none) continue;
                s.before(i);
                try s.ask(found.node);
            }
            for (&s.values, 0..) |*op, i| {
                const v = try s.ts.make(.{ .ct_int = .{ .ty = .bool, .w0 = @intCast(i), .w1 = 0, .w2 = 0, .w3 = 0 } });
                op.* = .{ .constant = .{ .ty = .bool, .value = .{ .term = v } } };
            }
        }

        fn flag(s: *S, id: u32) !g.Local {
            const node = &s.nodes.items[id];
            if (node.flag) |f| return f;
            const l = math.cast(u32, s.locals.items.len) orelse return error.TooManyDropFlags;
            try s.locals.append(s.a, .{
                .ty = .bool,
                .mutable = true,
                .origin = s.b.locals[@backingInt(node.place.local)].origin,
            });
            node.flag = @fromBackingInt(l);
            s.flags += 1;
            return node.flag.?;
        }

        fn ask(s: *S, id: u32) !void {
            if (!try s.owes(id)) return;
            if (s.dynamic(id)) _ = try s.flag(id);
            if (s.divided(id)) try s.askParts(id);
        }

        fn askParts(s: *S, id: u32) anyerror!void {
            const node = s.nodes.items[id];
            var child = node.first;
            while (child != none) : (child = s.nodes.items[child].next) {
                // The enum's flag speaks for a variant: only fields are taken.
                if (node.division != .variant) {
                    try s.ask(child);
                } else if (s.bitOf(live_state, s.nodes.items[child].bit) and s.divided(child)) {
                    try s.askParts(child);
                }
            }
        }

        // The events of the built body.

        fn consume(s: *S, op: g.Operand, o: Origin) !void {
            if (op == .move) try s.event(.move, op.move, o);
        }

        fn consumeList(s: *S, r: g.Range, o: Origin) !void {
            for (s.b.operands[r.start..][0..r.len]) |v| try s.consume(v, o);
        }

        fn uses(s: *S, stmt: g.Statement, o: Origin) !void {
            switch (stmt) {
                .assign => |x| switch (x.value) {
                    .use => |op| try s.consume(op, o),
                    inline .repeat, .cast, .unary => |v| try s.consume(v.value, o),
                    inline .checked, .unchecked, .binary => |v| {
                        try s.consume(v.lhs, o);
                        try s.consume(v.rhs, o);
                    },
                    .aggregate => |v| try s.consumeList(v.fields, o),
                    .ref => |v| if (v.kind != .shared and v.kind != .fake) try s.lend(v.place),
                    .raw_ref => |v| try s.lend(v.place),
                    .thread_local, .discriminant, .size_of, .align_of, .runtime_check => {},
                },
                .assume => |op| try s.consume(op, o),
                .copy_nonoverlapping => |x| {
                    try s.consume(x.from, o);
                    try s.consume(x.to, o);
                    try s.consume(x.count, o);
                },
                // The parts of a contextual value are owed on their own from here.
                .fake_read => |x| if (x.cause == .destructure and s.phase != .collect and s.roots.len != 0) {
                    const found = try s.find(x.place, false);
                    if (found.node != none and !found.below and s.nodes.items[found.node].whole) {
                        // Clearing the whole flag would lose any ordinary fields left behind.
                        if (s.droppable(s.nodes.items[found.node].t)) return error.GapTeardownPart;
                        try s.turn(found.node, false, o);
                    }
                },
                .storage_live, .storage_dead, .set_discriminant, .ascribe, .mention => {},
            }
        }

        fn defines(s: *S, stmt: g.Statement, o: Origin) !void {
            switch (stmt) {
                .assign => |x| try s.event(.write, x.place, o),
                .storage_live, .storage_dead => |l| if (s.roots.len != 0 and s.roots[@backingInt(l)] != none)
                    try s.turn(s.roots[@backingInt(l)], false, o),
                .set_discriminant => |x| if (s.roots.len != 0 and (try s.find(x.place, false)).node != none)
                    return error.GapVariantDropFlag,
                .assume, .copy_nonoverlapping, .ascribe, .mention, .fake_read => {},
            }
        }

        fn used(s: *S, t: g.Terminator, o: Origin) !void {
            switch (t) {
                .switch_int => |x| try s.consume(x.value, o),
                .call => |x| {
                    try s.consume(x.callee, o);
                    try s.consumeList(x.args, o);
                },
                .assert => |x| try s.consume(x.cond, o),
                .yield => |y| try s.consume(y.value, o),
                .goto,
                .drop,
                .tail_call,
                .return_,
                .unreachable_,
                .canceled,
                .unwind_resume,
                .unwind_terminate,
                .false_edge,
                .false_unwind,
                => {},
            }
        }

        // The new body.

        pub fn cursor(s: *const S) u32 {
            return @intCast(s.stmts.items.len);
        }

        pub fn since(s: *const S, start: u32) g.Range {
            return .{ .start = start, .len = s.cursor() - start };
        }

        fn emit(s: *S, stmt: g.Statement, o: Origin) !void {
            try s.stmts.append(s.a, stmt);
            try s.origins.append(s.a, o);
        }

        fn writeFlag(s: *S, f: g.Local, live: bool, o: Origin) !void {
            try s.emit(.{ .assign = .{ .place = .of(f), .value = .{ .use = s.values[@intFromBool(live)] } } }, o);
        }

        pub fn append(s: *S, t: g.Terminator, r: g.Range, cleanup: bool) !g.Block {
            const id = math.cast(u32, s.blocks.items.len) orelse return error.TooManyDropBlocks;
            try s.blocks.append(s.a, .{ .terminator = t, .statements = r, .origin = s.origin, .cleanup = cleanup });
            return @fromBackingInt(id);
        }

        pub fn fresh(s: *S, t: ty.Ty) !g.Place {
            try s.locals.append(s.a, .{ .ty = t, .mutable = true, .origin = s.origin });
            return .of(@fromBackingInt(@as(u32, @intCast(s.locals.items.len - 1))));
        }

        fn lowerBlock(s: *S, source: g.BlockInfo, i: usize) !void {
            const start = s.cursor();
            s.origin = source.origin;
            s.cleanup = source.cleanup;
            if (s.width != 0) s.states.load(i);
            // The builder emits a distinct loop header, never a backedge to entry.
            if (i == 0 and s.flags != 0) {
                for (s.nodes.items) |node| {
                    if (node.flag) |f| {
                        const l = @backingInt(node.place.local);
                        try s.writeFlag(f, l > 0 and l <= s.b.args, s.b.locals[l].origin);
                    }
                }
            }
            const r = source.statements;
            for (s.b.statements[r.start..][0..r.len], s.b.statement_origins[r.start..][0..r.len]) |stmt, o| {
                var lowered = stmt;
                switch (lowered) {
                    .assign => |*x| if (x.value == .ref) {
                        x.value.ref.region = .erased;
                        if (x.value.ref.kind == .two_phase) x.value.ref.kind = .mutable;
                    },
                    .ascribe,
                    .mention,
                    .fake_read,
                    .set_discriminant,
                    .storage_live,
                    .storage_dead,
                    .assume,
                    .copy_nonoverlapping,
                    => {},
                }
                switch (stmt) {
                    .ascribe, .mention, .fake_read => {},
                    .assign => |x| if (x.value != .ref or x.value.ref.kind != .fake) try s.emit(lowered, o),
                    .set_discriminant, .storage_live, .storage_dead, .assume, .copy_nonoverlapping => try s.emit(
                        lowered,
                        o,
                    ),
                }
                if (s.width == 0) continue;
                try s.uses(stmt, o);
                try s.defines(stmt, o);
            }
            var term = source.terminator;
            if (s.width != 0) try s.used(term, source.origin);
            const span = s.since(start);
            switch (term) {
                inline .false_edge, .false_unwind => |x| term = .{ .goto = x.real },
                .drop => |x| term = try s.drop(x),
                .call => |*x| if (x.target) |to| {
                    x.target = try s.arrive(x.dest, to);
                },
                .yield => |*x| x.resume_at = try s.arrive(x.resume_arg, x.resume_at),
                .tail_call,
                .switch_int,
                .assert,
                .return_,
                .unreachable_,
                .canceled,
                .unwind_resume,
                .unwind_terminate,
                .goto,
                => {},
            }
            s.blocks.items[i] = .{
                .statements = span,
                .terminator = term,
                .origin = source.origin,
                .cleanup = source.cleanup,
            };
        }

        /// The edge on which `dest` gets its value.
        fn arrive(s: *S, dest: g.Place, to: g.Block) !g.Block {
            if (s.width == 0) return to;
            const start = s.cursor();
            try s.event(.write, dest, s.origin);
            const span = s.since(start);
            return if (span.len == 0) to else s.append(.{ .goto = to }, span, s.cleanup);
        }

        fn drop(s: *S, d: @FieldType(g.Terminator, "drop")) !g.Terminator {
            const found = try s.findValue(d.place, false);
            // Behind a reference, a pointer or a computed index the value is always whole.
            if (found.node == none) return .{ .drop = .{ .place = d.place, .target = d.target, .unwind = d.unwind } };
            if (found.below) return error.GapTeardownPart;
            const id = found.node;
            var exit: Exit = .{ .target = d.target, .unwind = d.unwind };
            const start = s.cursor();
            for (s.order[s.nodes.items[id].bit..s.nodes.items[id].end]) |i| {
                const n = s.nodes.items[i];
                if (n.flag) |f| if (s.bitOf(live_state, n.bit)) try s.writeFlag(f, false, s.origin);
            }
            const span = s.since(start);
            if (span.len != 0) {
                exit.target = try s.append(.{ .goto = d.target }, span, s.cleanup);
                if (d.unwind == .cleanup) {
                    exit.unwind = .{ .cleanup = try s.append(.{ .goto = d.unwind.cleanup }, span, true) };
                }
            }
            const entry = (try s.end(id, d.with, exit, false)).target;
            const last = s.blocks.items.len - 1;
            if (@backingInt(entry) == last and last >= s.b.blocks.len and s.blocks.items[last].statements.len == 0) {
                return s.blocks.pop().?.terminator;
            }
            return .{ .goto = entry };
        }

        /// Ends one part. Both continuations are built together: `earlier` says
        /// that something before it can unwind, and then needs an entry here.
        fn end(s: *S, id: u32, with: ?g.Teardown, exit: Exit, earlier: bool) anyerror!Exit {
            if (!try s.owes(id)) return exit;
            const n = s.nodes.items[id];
            const inside = if (s.divided(id))
                try s.parts(id, exit, earlier)
            else
                try s.leaf(try s.placeOf(id), with, false, exit, earlier);
            const f = if (s.dynamic(id)) n.flag.? else return inside;
            var out = inside;
            out.target = try s.guard(f, inside.target, exit.target, s.cleanup);
            if (earlier and inside.unwind == .cleanup) {
                out.unwind = .{ .cleanup = try s.guard(f, inside.unwind.cleanup, (try s.tail(exit.unwind)).?, true) };
            }
            return out;
        }

        fn guard(s: *S, f: g.Local, yes: g.Block, no: g.Block, cleanup: bool) !g.Block {
            if (yes == no) return no;
            const i: u32 = @intCast(s.targets.items.len);
            try s.targets.append(s.a, .{ .value = 1, .block = yes });
            return s.append(
                .{ .switch_int = .{
                    .value = .{ .copy = .of(f) },
                    .ty = .bool,
                    .targets = .{ .start = i, .len = 1 },
                    .otherwise = no,
                } },
                .{},
                cleanup,
            );
        }

        /// The block where a panic in the part before continues, or null where it cannot.
        pub fn tail(s: *S, u: g.Unwind) !?g.Block {
            return switch (u) {
                .cleanup => |to| to,
                .resume_ => s.resume_block orelse {
                    s.resume_block = try s.append(.unwind_resume, .{}, true);
                    return s.resume_block;
                },
                .terminate, .unreachable_ => null,
            };
        }

        fn leaf(s: *S, place: g.Place, with: ?g.Teardown, shell: bool, exit: Exit, earlier: bool) !Exit {
            var out = exit;
            if (earlier and !s.cleanup) {
                if (try s.tail(exit.unwind)) |to| {
                    out.unwind = .{ .cleanup = try s.once(place, with, shell, to, .terminate, true) };
                }
            }
            out.target = try s.once(place, with, shell, exit.target, exit.unwind, s.cleanup);
            return out;
        }

        pub fn contextOperand(s: *S, c: @FieldType(g.Teardown, "call")) !g.Operand {
            var context: g.Operand = .{ .copy = c.context };
            if (c.by) |kind| {
                const r = try s.fresh(c.ty);
                try s.emit(
                    .{ .assign = .{
                        .place = r,
                        .value = .{ .ref = .{ .kind = kind, .region = .erased, .place = c.context } },
                    } },
                    s.origin,
                );
                context = .{ .move = r };
            }
            return context;
        }

        fn once(
            s: *S,
            place: g.Place,
            with: ?g.Teardown,
            shell: bool,
            target: g.Block,
            unwind: g.Unwind,
            cleanup: bool,
        ) !g.Block {
            // Keep the selected provider until the exit decides between end and abandon.
            if (with) |w| {
                const t = try g.placeType(s.ts, s.locals.items, s.projections.items, place);
                if (!s.facts.contexts.contains(t)) return s.contextCall(place, t, w.call, target, unwind, cleanup);
            }
            return s.append(
                .{ .drop = .{ .place = place, .target = target, .unwind = unwind, .shell = shell, .with = with } },
                .{},
                cleanup,
            );
        }

        fn contextCall(
            s: *S,
            place: g.Place,
            t: ty.Ty,
            c: @FieldType(g.Teardown, "call"),
            target: g.Block,
            unwind: g.Unwind,
            cleanup: bool,
        ) !g.Block {
            const start = s.cursor();
            const item = s.facts.endings.get(t);
            const abandoning = cleanup or s.facts.end_mode == .abandon;
            const callee = if (item != null and abandoning) item.?.abandon else c.callee;
            const result = if (item != null and !abandoning) item.?.result else ty.Ty.unit;
            const context = try s.contextOperand(c);
            const at: u32 = @intCast(s.operands.items.len);
            try s.operands.appendSlice(s.a, &.{ .{ .move = place }, context });
            return s.append(
                .{ .call = .{
                    .callee = .{ .constant = .{ .ty = callee, .value = .zero_sized } },
                    .args = .{ .start = at, .len = 2 },
                    .dest = try s.fresh(result),
                    .target = target,
                    .unwind = unwind,
                } },
                s.since(start),
                cleanup,
            );
        }

        fn parts(s: *S, id: u32, exit: Exit, earlier: bool) anyerror!Exit {
            const place = try s.placeOf(id);
            const n = s.nodes.items[id];
            switch (n.division.?) {
                .variant => {},
                .field => return s.ladder(id, id, 0, exit, earlier),
                .box => {
                    // The contents end first. The allocation goes even without them.
                    const held = s.bitOf(live_state, s.nodes.items[n.first].bit);
                    return s.end(n.first, null, try s.leaf(place, null, true, exit, earlier or held), earlier);
                },
                .element => {
                    return s.elements(id, place, n.t, exit, earlier);
                },
            }

            // A variant that no path took apart is whole wherever the enum is, so it ends with the rest.
            const start: u32 = @intCast(s.targets.items.len);
            var count: u32 = 0;
            var child = n.first;
            while (child != none) : (child = s.nodes.items[child].next) {
                count += @intFromBool(s.bitOf(live_state, s.nodes.items[child].bit) and s.divided(child));
            }
            if (count == 0) return s.leaf(place, null, false, exit, earlier);
            const both = earlier and !s.cleanup;
            const panic = if (both) try s.tail(exit.unwind) else null;
            const copies: u32 = if (panic != null) 2 else 1;
            try s.targets.appendNTimes(s.a, undefined, count * copies);
            child = n.first;
            var i: u32 = 0;
            while (child != none) : (child = s.nodes.items[child].next) {
                if (!s.bitOf(live_state, s.nodes.items[child].bit) or !s.divided(child)) continue;
                const variant = s.nodes.items[child].index;
                const entry = try s.ladder(child, id, variant, exit, earlier);
                s.targets.items[start + i] = .{ .value = variant, .block = entry.target };
                if (panic) |to| {
                    s.targets.items[start + count + i] = .{
                        .value = variant,
                        .block = if (entry.unwind == .cleanup) entry.unwind.cleanup else to,
                    };
                }
                i += 1;
            }
            const rest = try s.leaf(place, null, false, exit, earlier);
            const tag = s.facts.tags.get(n.t) orelse return error.GapVariantDropFields;
            var out: Exit = .{
                .target = try s.dispatch(place, tag, .{ .start = start, .len = count }, rest.target, s.cleanup),
                .unwind = rest.unwind,
            };
            if (panic != null) {
                out.unwind = .{ .cleanup = try s.dispatch(
                    place,
                    tag,
                    .{ .start = start + count, .len = count },
                    rest.unwind.cleanup,
                    true,
                ) };
            }
            return out;
        }

        pub fn dispatch(s: *S, p: g.Place, t: ty.Ty, targets: g.Range, otherwise: g.Block, cleanup: bool) !g.Block {
            const start = s.cursor();
            const tag = try s.fresh(t);
            try s.emit(.{ .assign = .{ .place = tag, .value = .{ .discriminant = p } } }, s.origin);
            return s.append(
                .{ .switch_int = .{
                    .value = .{ .copy = tag },
                    .ty = t,
                    .targets = targets,
                    .otherwise = otherwise,
                    .names = .variants,
                } },
                s.since(start),
                cleanup,
            );
        }

        /// The fields below `id`, which is `owner` or one of its variants.
        fn ladder(s: *S, id: u32, owner: u32, variant: u32, exit: Exit, earlier: bool) anyerror!Exit {
            const list = try s.fields(s.nodes.items[owner].t, variant);
            return s.sequence(id, try s.placeOf(id), list, exit, earlier);
        }

        fn elements(s: *S, id: u32, base: g.Place, t: ty.Ty, exit: Exit, earlier: bool) anyerror!Exit {
            const len = paths.count(s.ts, t) orelse return error.GapSymbolicArrayPart;
            if (len > 4096) return error.GapArrayDropLadder;
            var out = exit;
            var i = len;
            while (i > 0) {
                i -= 1;
                out = try s.field(
                    base,
                    paths.element(s.ts, t, i),
                    s.ts.get(t).array.elem,
                    Run.key(id, i),
                    out,
                    earlier or i != 0,
                );
            }
            return out;
        }

        fn sequence(s: *S, id: u32, base: g.Place, list: []const ty.Arg, exit: Exit, earlier: bool) anyerror!Exit {
            var low: usize = 0;
            while (low < list.len and !s.droppable(list[low].term())) low += 1;
            var out = exit;
            var i = list.len;
            while (i > low) {
                i -= 1;
                const t = list[i].term();
                const index: u32 = @intCast(i);
                out = try s.field(
                    base,
                    .{ .field = .{ .index = index, .ty = t } },
                    t,
                    .{ .parent = id, .index = index, .kind = .field },
                    out,
                    earlier or i != low,
                );
            }
            return out;
        }

        fn field(s: *S, base: g.Place, step: g.Projection, t: ty.Ty, key: Key, exit: Exit, earlier: bool) !Exit {
            if (key.parent != none) if (s.ids.get(key)) |child| return s.end(child, null, exit, earlier);
            if (!s.droppable(t)) return exit;
            return s.leaf(try s.project(base, step), null, false, exit, earlier);
        }

        /// Move analysis already guarded these whole drops. Expand only those
        /// whose ordinary glue would skip an End. Appended drops are the queue.
        pub fn expand(s: *S, start: usize) !void {
            var i = start;
            while (i < s.blocks.items.len) : (i += 1) {
                const block = s.blocks.items[i];
                if (block.terminator != .drop or block.terminator.drop.shell) continue;
                const d = block.terminator.drop;
                const t = try g.placeType(s.ts, s.locals.items, s.projections.items, d.place);
                if (!s.facts.end_parts.derived(t)) continue;
                // Nested arrays can have a small type and an enormous product.
                const size = paths.count(s.ts, t) orelse 1;
                if (size > 4096 - s.expanded) return error.GapArrayDropLadder;
                s.expanded += size;
                s.origin = block.origin;
                s.cleanup = block.cleanup;
                const exit: Exit = .{ .target = d.target, .unwind = d.unwind };
                const jump: g.Terminator = .{ .goto = try s.aggregate(d.place, t, exit) };
                s.blocks.items[i].terminator = jump;
            }
        }

        fn aggregate(s: *S, base: g.Place, t: ty.Ty, exit: Exit) !g.Block {
            if (s.ts.tag(t) == .array) return (try s.elements(none, base, t, exit, false)).target;
            if (s.facts.parts(s.ts, t)) |list| {
                return (try s.sequence(none, base, s.ts.items(list), exit, false)).target;
            }
            const info = try s.solver.q.adt(s.ts.get(t).adt.def);
            const start: u32 = @intCast(s.targets.items.len);
            try s.targets.appendNTimes(s.a, undefined, info.variants.len);
            for (0..info.variants.len) |i| {
                const variant: u32 = @intCast(i);
                const place = try s.project(base, .{ .downcast = variant });
                const entry = try s.sequence(none, place, try s.fields(t, variant), exit, false);
                s.targets.items[start + i] = .{ .value = variant, .block = entry.target };
            }
            return s.dispatch(
                base,
                .prim(info.repr.int orelse .isize),
                .{ .start = start, .len = @intCast(info.variants.len) },
                exit.target,
                s.cleanup,
            );
        }

        fn project(s: *S, base: g.Place, step: g.Projection) !g.Place {
            const start = s.projections.items.len;
            try s.projections.ensureUnusedCapacity(s.a, base.path.len + 1);
            s.projections.appendSliceAssumeCapacity(s.projections.items[base.path.start..][0..base.path.len]);
            s.projections.appendAssumeCapacity(step);
            const at = math.cast(u32, start) orelse return error.TooManyDropProjections;
            return .{ .local = base.local, .path = .{ .start = at, .len = base.path.len + 1 } };
        }

        pub fn fields(s: *S, t: ty.Ty, variant: u32) anyerror![]const ty.Arg {
            if (s.facts.variants.get(.{ .t = t, .index = variant })) |v| return s.ts.items(v.elems);
            if (s.facts.parts(s.ts, t)) |list| return s.ts.items(list);
            const slot = try s.fields_of.getOrPut(s.a, .{ .t = t, .variant = variant });
            if (slot.found_existing) return slot.value_ptr.*;
            errdefer _ = s.fields_of.remove(.{ .t = t, .variant = variant });
            const out: []const ty.Arg = switch (s.ts.get(t)) {
                .pattern => |v| try s.fields(v.ty, variant),
                .adt => |adt| blk: {
                    if (comptime Q == @TypeOf(null)) return error.GapDropFields;
                    const variants = (try s.solver.q.adt(adt.def)).variants;
                    if (variant >= variants.len) return error.InvalidVariant;
                    const row = try s.a.alloc(ty.Arg, variants[variant].fields.len);
                    for (variants[variant].fields, row) |f, *elem| {
                        var ft = try types.fold.erase(
                            s.ts,
                            try types.fold.subst(s.ts, try s.solver.q.typeOf(f), adt.args),
                        );
                        _ = try (try s.solving()).normalize(&ft);
                        elem.* = .of(.ty, ft);
                    }
                    break :blk row;
                },
                inline .closure, .coroutine_closure => |c| blk: {
                    if (comptime Q == @TypeOf(null)) return error.GapDropFields;
                    break :blk s.ts.items(try types.fold.erase(
                        s.ts,
                        try types.fold.subst(s.ts, (try (try s.solving()).closure(c.def)).captures, c.args),
                    ));
                },
                else => return error.GapDropFields,
            };
            try s.fields_of.put(s.a, .{ .t = t, .variant = variant }, out);
            return out;
        }

        pub fn solving(s: *S) !*Solver {
            if (s.solver.made) |x| return x;
            const table = try s.a.create(types.infer.Table);
            table.* = .init(s.a, s.ts, s.b.owner.owner());
            table.erased = true;
            const x = try s.a.create(Solver);
            x.* = .init(s.solver.q, table, s.facts.cache orelse return error.MissingSolverCache, .no_args);
            s.solver.made = x;
            return x;
        }
    };
}
