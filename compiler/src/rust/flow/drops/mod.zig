//! Decides what each scheduled drop of a built body ends. One rule covers whole
//! values, fields, elements, enum payloads and the contents of a box: every part
//! that some move takes is a node, and the analysis knows at each point whether
//! the node may be live and whether it may be gone. A drop of a node that is
//! always live runs, one that is never live disappears, and only a node that
//! can be either has a flag. A destructor consumes its value even when it
//! unwinds, and a call initializes its destination only on the normal edge.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const types = @import("../../types/mod.zig");
const paths = @import("../paths.zig");
const Origin = @import("../../body/hir.zig").Origin;
const Facts = @import("../build/facts.zig").Facts;
const A = std.mem.Allocator;
const Key = paths.Key;
const none = std.math.maxInt(u32);

/// `q` is null for a body without items.
pub fn elaborate(a: A, ts: ty.Types, q: anytype, b: *const g.Body, facts: Facts) !g.Body {
    if (b.phase != .built) return error.ExpectedBuiltBody;
    var rewrite = false;
    var drops = false;
    var suspended = facts.context != null or facts.generator;
    for (b.blocks) |block| switch (block.terminator) {
        .false_edge, .false_unwind => rewrite = true,
        .drop => drops = true,
        .yield => suspended = true,
        .assert, .goto, .switch_int, .return_, .unwind_resume, .unwind_terminate, .unreachable_, .call, .tail_call, .asm_ => {},
    };
    for (b.statements) |stmt| switch (stmt) {
        .ascribe, .mention, .fake_read => rewrite = true,
        .assign => |x| if (x.value == .ref) {
            if (x.value.ref.kind == .fake) return error.GapFakeBorrow;
            rewrite = true;
        },
        .set_discriminant, .storage_dead, .storage_live, .assume, .copy_nonoverlapping => {},
    };
    var out = b.*;
    out.phase = if (suspended) .checked else .lowered;
    out.annotations = &.{};
    out.written = &.{};
    if (!drops and !rewrite) return out;

    var s = Pass(@TypeOf(q)){ .a = a, .ts = ts, .solver = if (@TypeOf(q) == @TypeOf(null)) {} else .{ .q = q }, .b = b, .facts = facts };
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
        try s.assignFlags();
    }
    for (b.blocks, 0..) |block, i| try s.lowerBlock(block, i);
    if (drops) {
        out.projections = s.projections.items;
        out.targets = s.targets.items;
        out.operands = s.operands.items;
        out.locals = s.locals.items;
    }
    out.statements = s.stmts.items;
    out.statement_origins = s.origins.items;
    out.blocks = s.blocks.items;
    const contextual = for (s.nodes.items) |node| {
        if (node.whole) break true;
    } else false;
    if (@import("builtin").is_test and drops and !contextual) try @import("audit.zig").run(&s, &out, b.locals.len);
    return out;
}

const Node = struct {
    place: g.Place,
    t: ty.Ty,
    parent: u32,
    first: u32 = none,
    next: u32 = none,
    /// Its bit, then the end of the bits below it: parts are numbered in preorder.
    bit: u32 = 0,
    end: u32 = 0,
    flag: ?g.Local = null,
    /// A binding in scope ends this value as a whole, so nothing below it has a node.
    whole: bool = false,
};

/// May be live, may be gone, and may have been taken without what is around it.
const Word = struct {
    live: u64 = 0,
    gone: u64 = 0,
    split: u64 = 0,

    fn join(self: *Word, src: Word) bool {
        const old = self.*;
        self.live |= src.live;
        self.gone |= src.gone;
        self.split |= src.split;
        return old.live != self.live or old.gone != self.gone or old.split != self.split;
    }
};
/// What a run of events does to the words it touches.
const Effect = struct { touched: u64 = 0, live: u64 = 0, split: u64 = 0 };

const Kind = enum { move, write };
const Found = struct { node: u32 = none, below: bool = false };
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
        nodes: std.ArrayList(Node) = .empty,
        /// The node of each bit.
        order: []u32 = &.{},
        width: usize = 0,
        /// The state at the start of each block, block by block.
        inputs: []Word = &.{},
        state: []Word = &.{},
        effect: []Effect = &.{},
        flags: usize = 0,
        fields_of: IdMap(struct { t: ty.Ty, variant: u32 }, []const ty.Arg) = .empty,
        solver: if (Q == @TypeOf(null)) void else struct { q: Q, made: ?*Solver = null },

        values: [2]g.Operand = undefined,
        origin: Origin = undefined,
        cleanup: bool = false,
        resume_block: ?g.Block = null,

        operands: std.ArrayList(g.Operand) = .empty,
        projections: std.ArrayList(g.Projection) = .empty,
        locals: std.ArrayList(g.LocalInfo) = .empty,
        blocks: std.ArrayList(g.BlockInfo) = .empty,
        stmts: std.ArrayList(g.Statement) = .empty,
        origins: std.ArrayList(Origin) = .empty,
        targets: std.ArrayList(g.Target) = .empty,

        const S = @This();
        const Solver = types.solve.Solver(Q);

        // The nodes.

        fn collect(s: *S) !void {
            s.roots = try s.a.alloc(u32, s.b.locals.len);
            @memset(s.roots, none);
            for (s.b.blocks) |block| if (block.terminator == .drop) {
                const l = block.terminator.drop.place.local;
                if (s.roots[@backingInt(l)] != none) continue;
                s.roots[@backingInt(l)] = @intCast(s.nodes.items.len);
                try s.nodes.append(s.a, .{ .place = .of(l), .t = s.b.locals[@backingInt(l)].ty, .parent = none });
            };
            // A contextual drop comes first, because no part below it is a node.
            for ([_]bool{ true, false }) |contextual| for (s.b.blocks) |block| {
                if (block.terminator != .drop or (block.terminator.drop.with != null) != contextual) continue;
                const found = try s.find(block.terminator.drop.place, true);
                if (contextual and found.node != none) s.nodes.items[found.node].whole = true;
            };
            for (s.b.statements, s.b.statement_origins) |stmt, o| try s.uses(stmt, o);
            for (s.b.blocks) |block| try s.used(block.terminator, block.origin);

            const n = s.nodes.items.len;
            s.order = try s.a.alloc(u32, n);
            s.width = std.math.divCeil(usize, n, 64) catch unreachable;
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
                const key = Key.of(s.ts, node.t, id, step) orelse return if (step == .subslice) error.GapSubsliceMove else .{};
                if (s.ids.get(key)) |known| {
                    id = known;
                    continue;
                }
                if (!create) return .{};
                const new = std.math.cast(u32, s.nodes.items.len) orelse return error.TooManyDropPaths;
                try s.ids.put(s.a, key, new);
                try s.nodes.append(s.a, .{
                    .place = .{ .local = p.local, .path = .{ .start = p.path.start, .len = @intCast(len) } },
                    .t = try g.stepType(s.ts, node.t, step),
                    .parent = id,
                    .next = node.first,
                });
                s.nodes.items[id].first = new;
                id = new;
            }
            return .{ .node = id };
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
            return @field(s.state[bit / 64], row) >> @intCast(bit % 64) & 1 != 0;
        }
        fn dynamic(s: *const S, id: u32) bool {
            const bit = s.nodes.items[id].bit;
            return s.bitOf("live", bit) and s.bitOf("gone", bit);
        }
        /// Something below was taken on its own.
        fn divided(s: *const S, id: u32) bool {
            const node = s.nodes.items[id];
            var it: Masks = .{ .at = node.bit + 1, .end = node.end };
            while (it.next()) |m| if (s.state[m.word].split & m.bits != 0) return true;
            return false;
        }

        /// The state of a part and of everything below it, and the flags that follow it.
        fn turn(s: *S, id: u32, live: bool, o: Origin) !void {
            const node = s.nodes.items[id];
            if (s.phase == .emit and s.flags != 0) for (s.order[node.bit..node.end]) |i| {
                const n = s.nodes.items[i];
                const known = if (live) !s.bitOf("gone", n.bit) else !s.bitOf("live", n.bit);
                if (n.flag) |f| if (!known) try s.writeFlag(f, live, o);
            };
            var it: Masks = .{ .at = node.bit, .end = node.end };
            while (it.next()) |m| if (s.phase == .solve) {
                const e = &s.effect[m.word];
                e.touched |= m.bits;
                e.split &= ~m.bits;
                if (live) e.live |= m.bits else e.live &= ~m.bits;
            } else {
                const w = &s.state[m.word];
                w.split &= ~m.bits;
                if (live) {
                    w.live |= m.bits;
                    w.gone &= ~m.bits;
                } else {
                    w.live &= ~m.bits;
                    w.gone |= m.bits;
                }
            };
            if (live or node.parent == none) return;
            const bit = @as(u64, 1) << @intCast(node.bit % 64);
            if (s.phase == .solve) s.effect[node.bit / 64].split |= bit else s.state[node.bit / 64].split |= bit;
        }

        fn event(s: *S, kind: Kind, p: g.Place, o: Origin) !void {
            if (s.roots.len == 0) return;
            if (s.phase == .collect) {
                if (kind == .move and s.droppable(try g.placeType(s.ts, s.b.locals, s.b.projections, p))) _ = try s.find(p, true);
                return;
            }
            const found = try s.find(p, false);
            if (found.node == none) return;
            if (found.below) {
                // Initialization proved that a contextual value moved in part is owed nowhere.
                const last = s.b.projection(p)[p.path.len - 1];
                const held = last != .field or s.facts.linear.holds(last.field.ty);
                if ((kind == .write) == held) return error.GapTeardownPart;
                if (kind == .write) return;
            }
            try s.turn(found.node, kind == .write, o);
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
            const effects = try s.a.alloc(Effect, try std.math.mul(usize, n, w));
            @memset(effects, .{});
            for (0..n) |i| {
                s.effect = effects[i * w ..][0..w];
                try s.run(i);
            }
            s.phase = .emit;
            s.inputs = try s.a.alloc(Word, effects.len);
            @memset(s.inputs, .{});
            s.state = try s.a.alloc(Word, w);
            @memset(s.state, .{});
            for (s.roots, 0..) |root, l| if (root != none) {
                try s.turn(root, l > 0 and l <= s.b.args, undefined);
            };
            @memcpy(s.inputs[0..w], s.state);

            const Queue = struct {
                items: []u32,
                state: []enum { unseen, queued, done },
                head: usize = 0,
                len: usize = 0,

                fn flow(q: *@This(), p: *S, to: g.Block) void {
                    const i = @backingInt(to);
                    var changed = q.state[i] == .unseen;
                    for (p.inputs[i * p.width ..][0..p.width], p.state) |*dest, src| {
                        if (dest.join(src)) changed = true;
                    }
                    if (!changed or q.state[i] == .queued) return;
                    q.state[i] = .queued;
                    q.items[(q.head + q.len) % q.items.len] = i;
                    q.len += 1;
                }
                fn unwind(q: *@This(), p: *S, to: g.Unwind) void {
                    switch (to) {
                        .cleanup => |x| q.flow(p, x),
                        .resume_, .terminate, .unreachable_ => {},
                    }
                }
            };
            var queue: Queue = .{ .items = try s.a.alloc(u32, n), .state = try s.a.alloc(@typeInfo(@FieldType(Queue, "state")).pointer.child, n) };
            @memset(queue.state, .unseen);
            queue.flow(s, .entry);
            while (queue.len != 0) {
                const i = queue.items[queue.head];
                queue.head = (queue.head + 1) % n;
                queue.len -= 1;
                queue.state[i] = .done;
                for (s.state, s.inputs[i * w ..][0..w], effects[i * w ..][0..w]) |*dest, in, e| dest.* = .{
                    .live = in.live & ~e.touched | e.live,
                    .gone = in.gone & ~e.touched | e.touched & ~e.live,
                    .split = in.split & ~e.touched | e.split,
                };
                switch (s.b.blocks[i].terminator) {
                    .goto => |to| queue.flow(s, to),
                    .false_edge => |x| queue.flow(s, x.real),
                    .false_unwind => |x| queue.flow(s, x.real),
                    .switch_int => |x| {
                        for (s.b.targets[x.targets.start..][0..x.targets.len]) |to| queue.flow(s, to.block);
                        if (x.otherwise) |to| queue.flow(s, to);
                    },
                    .assert => |x| {
                        queue.flow(s, x.target);
                        queue.unwind(s, x.unwind);
                    },
                    .drop => |x| {
                        const found = try s.find(x.place, false);
                        if (found.node != none) try s.turn(found.node, false, undefined);
                        queue.flow(s, x.target);
                        queue.unwind(s, x.unwind);
                    },
                    .call => |x| {
                        queue.unwind(s, x.unwind);
                        const to = x.target orelse continue;
                        try s.event(.write, x.dest, undefined);
                        queue.flow(s, to);
                    },
                    .yield => |x| {
                        if (x.on_drop) |to| queue.flow(s, to);
                        try s.event(.write, x.resume_arg, undefined);
                        queue.flow(s, x.resume_at);
                    },
                    .asm_ => return error.GapAsmDropFlag,
                    .return_, .unwind_resume, .unwind_terminate, .unreachable_, .tail_call => {},
                }
            }
            s.effect = effects;
        }

        /// The state where the block's terminator starts to act.
        fn before(s: *S, i: usize) void {
            const w = s.width;
            for (s.state, s.inputs[i * w ..][0..w], s.effect[i * w ..][0..w]) |*dest, in, e| dest.* = .{
                .live = in.live & ~e.touched | e.live,
                .gone = in.gone & ~e.touched | e.touched & ~e.live,
                .split = in.split & ~e.touched | e.split,
            };
        }

        fn assignFlags(s: *S) !void {
            for (s.b.blocks, 0..) |block_info, i| {
                if (block_info.terminator != .drop) continue;
                const found = try s.find(block_info.terminator.drop.place, false);
                if (found.node == none) continue;
                s.before(i);
                try s.ask(found.node);
            }
            for (&s.values, 0..) |*op, i| {
                const v = try s.ts.make(.{ .ct_int = .{ .ty = .bool, .w0 = @intCast(i), .w1 = 0, .w2 = 0, .w3 = 0 } });
                op.* = .{ .constant = .{ .ty = .bool, .value = .{ .term = v } } };
            }
        }
        fn ask(s: *S, id: u32) !void {
            const node = &s.nodes.items[id];
            if (!s.bitOf("live", node.bit)) return;
            if (node.flag == null and s.dynamic(id)) {
                const l = std.math.cast(u32, s.locals.items.len) orelse return error.TooManyDropFlags;
                try s.locals.append(s.a, .{ .ty = .bool, .mutable = true, .origin = s.b.locals[@backingInt(node.place.local)].origin });
                node.flag = @fromBackingInt(l);
                s.flags += 1;
            }
            if (!s.divided(id)) return;
            var child = node.first;
            while (child != none) : (child = s.nodes.items[child].next) try s.ask(child);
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
                    .ref, .raw_ref, .thread_local, .discriminant, .size_of, .align_of, .runtime_check => {},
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
                    if (found.node != none and !found.below and s.nodes.items[found.node].whole) try s.turn(found.node, false, o);
                },
                .storage_live, .storage_dead, .set_discriminant, .ascribe, .mention => {},
            }
        }
        fn defines(s: *S, stmt: g.Statement, o: Origin) !void {
            switch (stmt) {
                .assign => |x| try s.event(.write, x.place, o),
                .storage_live, .storage_dead => |l| if (s.roots.len != 0 and s.roots[@backingInt(l)] != none) try s.turn(s.roots[@backingInt(l)], false, o),
                .set_discriminant => |x| if (s.roots.len != 0 and (try s.find(x.place, false)).node != none) return error.GapVariantDropFlag,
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
                .asm_, .goto, .drop, .tail_call, .return_, .unreachable_, .unwind_resume, .unwind_terminate, .false_edge, .false_unwind => {},
            }
        }

        // The new body.

        fn cursor(s: *const S) u32 {
            return @intCast(s.stmts.items.len);
        }
        fn since(s: *const S, start: u32) g.Range {
            return .{ .start = start, .len = s.cursor() - start };
        }
        fn emit(s: *S, stmt: g.Statement, o: Origin) !void {
            try s.stmts.append(s.a, stmt);
            try s.origins.append(s.a, o);
        }
        fn writeFlag(s: *S, f: g.Local, live: bool, o: Origin) !void {
            try s.emit(.{ .assign = .{ .place = .of(f), .value = .{ .use = s.values[@intFromBool(live)] } } }, o);
        }
        fn append(s: *S, t: g.Terminator, r: g.Range, cleanup: bool) !g.Block {
            const id = std.math.cast(u32, s.blocks.items.len) orelse return error.TooManyDropBlocks;
            try s.blocks.append(s.a, .{ .terminator = t, .statements = r, .origin = s.origin, .cleanup = cleanup });
            return @fromBackingInt(id);
        }
        fn fresh(s: *S, t: ty.Ty) !g.Place {
            try s.locals.append(s.a, .{ .ty = t, .mutable = true, .origin = s.origin });
            return .of(@fromBackingInt(@as(u32, @intCast(s.locals.items.len - 1))));
        }

        fn lowerBlock(s: *S, source: g.BlockInfo, i: usize) !void {
            const start = s.cursor();
            s.origin = source.origin;
            s.cleanup = source.cleanup;
            if (s.width != 0) @memcpy(s.state, s.inputs[i * s.width ..][0..s.width]);
            // The builder emits a distinct loop header, never a backedge to entry.
            if (i == 0 and s.flags != 0) for (s.nodes.items) |node| if (node.flag) |f| {
                const l = @backingInt(node.place.local);
                try s.writeFlag(f, l > 0 and l <= s.b.args, s.b.locals[l].origin);
            };
            const r = source.statements;
            for (s.b.statements[r.start..][0..r.len], s.b.statement_origins[r.start..][0..r.len]) |stmt, o| {
                var lowered = stmt;
                switch (lowered) {
                    .assign => |*x| if (x.value == .ref) {
                        x.value.ref.region = .erased;
                        if (x.value.ref.kind == .two_phase) x.value.ref.kind = .mutable;
                    },
                    .ascribe, .mention, .fake_read, .set_discriminant, .storage_live, .storage_dead, .assume, .copy_nonoverlapping => {},
                }
                switch (stmt) {
                    .ascribe, .mention, .fake_read => {},
                    .assign, .set_discriminant, .storage_live, .storage_dead, .assume, .copy_nonoverlapping => try s.emit(lowered, o),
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
                .tail_call, .switch_int, .assert, .asm_, .return_, .unreachable_, .unwind_resume, .unwind_terminate, .goto => {},
            }
            s.blocks.items[i] = .{ .statements = span, .terminator = term, .origin = source.origin, .cleanup = source.cleanup };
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
            const found = try s.find(d.place, false);
            // Behind a reference, a pointer or a computed index the value is always whole.
            if (found.node == none) return .{ .drop = .{ .place = d.place, .target = d.target, .unwind = d.unwind } };
            if (found.below) return error.GapTeardownPart;
            const id = found.node;
            var exit: Exit = .{ .target = d.target, .unwind = d.unwind };
            const start = s.cursor();
            for (s.order[s.nodes.items[id].bit..s.nodes.items[id].end]) |i| {
                const n = s.nodes.items[i];
                if (n.flag) |f| if (s.bitOf("live", n.bit)) try s.writeFlag(f, false, s.origin);
            }
            const span = s.since(start);
            if (span.len != 0) {
                exit.target = try s.append(.{ .goto = d.target }, span, s.cleanup);
                if (d.unwind == .cleanup) exit.unwind = .{ .cleanup = try s.append(.{ .goto = d.unwind.cleanup }, span, true) };
            }
            const entry = (try s.end(id, d.with, exit, false)).target;
            const last = s.blocks.items.len - 1;
            if (@backingInt(entry) == last and last >= s.b.blocks.len and s.blocks.items[last].statements.len == 0) return s.blocks.pop().?.terminator;
            return .{ .goto = entry };
        }

        /// Ends one part. Both continuations are built together: `earlier` says
        /// that something before it can unwind, and then needs an entry here.
        fn end(s: *S, id: u32, with: ?g.Teardown, exit: Exit, earlier: bool) anyerror!Exit {
            const n = s.nodes.items[id];
            if (!s.bitOf("live", n.bit)) return exit;
            const inside = if (s.divided(id)) try s.parts(id, exit, earlier) else try s.leaf(n.place, with, false, exit, earlier);
            const f = if (s.dynamic(id)) n.flag.? else return inside;
            var out = inside;
            out.target = try s.guard(f, inside.target, exit.target, s.cleanup);
            if (earlier and inside.unwind == .cleanup) out.unwind = .{ .cleanup = try s.guard(f, inside.unwind.cleanup, (try s.tail(exit.unwind)).?, true) };
            return out;
        }

        fn guard(s: *S, f: g.Local, yes: g.Block, no: g.Block, cleanup: bool) !g.Block {
            if (yes == no) return no;
            const i: u32 = @intCast(s.targets.items.len);
            try s.targets.append(s.a, .{ .value = 1, .block = yes });
            return s.append(.{ .switch_int = .{ .value = .{ .copy = .of(f) }, .ty = .bool, .targets = .{ .start = i, .len = 1 }, .otherwise = no } }, .{}, cleanup);
        }

        /// The block where a panic in the part before continues, or null where it cannot.
        fn tail(s: *S, u: g.Unwind) !?g.Block {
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
            if (earlier and !s.cleanup) if (try s.tail(exit.unwind)) |to| {
                out.unwind = .{ .cleanup = try s.once(place, with, shell, to, .terminate, true) };
            };
            out.target = try s.once(place, with, shell, exit.target, exit.unwind, s.cleanup);
            return out;
        }

        fn once(s: *S, place: g.Place, with: ?g.Teardown, shell: bool, target: g.Block, unwind: g.Unwind, cleanup: bool) !g.Block {
            const start = s.cursor();
            const c = (with orelse return s.append(.{ .drop = .{ .place = place, .target = target, .unwind = unwind, .shell = shell } }, .{}, cleanup)).call;
            var context: g.Operand = .{ .copy = c.context };
            if (c.by) |kind| {
                const r = try s.fresh(c.ty);
                try s.emit(.{ .assign = .{ .place = r, .value = .{ .ref = .{ .kind = kind, .region = .erased, .place = c.context } } } }, s.origin);
                context = .{ .move = r };
            }
            const at: u32 = @intCast(s.operands.items.len);
            try s.operands.appendSlice(s.a, &.{ .{ .move = place }, context });
            return s.append(.{ .call = .{ .callee = .{ .constant = .{ .ty = c.callee, .value = .zero_sized } }, .args = .{ .start = at, .len = 2 }, .dest = try s.fresh(.unit), .target = target, .unwind = unwind } }, s.since(start), cleanup);
        }

        fn parts(s: *S, id: u32, exit: Exit, earlier: bool) anyerror!Exit {
            const n = s.nodes.items[id];
            const first = s.nodes.items[n.first];
            if (s.ids.get(.{ .parent = id, .index = 0, .kind = .box })) |content| {
                // The contents end first. The allocation goes even without them.
                const held = s.bitOf("live", s.nodes.items[content].bit);
                return s.end(content, null, try s.leaf(n.place, null, true, exit, earlier or held), earlier);
            }
            if (paths.count(s.ts, n.t)) |len| {
                if (len > 4096) return error.GapArrayDropLadder;
                var out = exit;
                var i = len;
                while (i > 0) {
                    i -= 1;
                    const step: g.Projection = .{ .constant_index = .{ .offset = i, .min_len = len, .from_end = false } };
                    out = try s.field(id, step, s.ts.get(n.t).array.elem, .{ .parent = id, .index = i, .kind = .element }, out, earlier or i != 0);
                }
                return out;
            }
            if (s.b.projection(first.place)[first.place.path.len - 1] != .downcast) return s.ladder(id, id, 0, exit, earlier);

            const start: u32 = @intCast(s.targets.items.len);
            var count: u32 = 0;
            var child = n.first;
            while (child != none) : (child = s.nodes.items[child].next) count += 1;
            const both = earlier and !s.cleanup;
            const panic = if (both) try s.tail(exit.unwind) else null;
            const copies: u32 = if (panic != null) 2 else 1;
            try s.targets.appendNTimes(s.a, undefined, count * copies);
            child = n.first;
            var i: u32 = 0;
            while (child != none) : (child = s.nodes.items[child].next) {
                const variant = s.variantOf(child);
                const entry = try s.ladder(child, id, variant, exit, earlier);
                s.targets.items[start + i] = .{ .value = variant, .block = entry.target };
                if (panic) |to| s.targets.items[start + count + i] = .{ .value = variant, .block = if (entry.unwind == .cleanup) entry.unwind.cleanup else to };
                i += 1;
            }
            const rest = try s.leaf(n.place, null, false, exit, earlier);
            const tag = s.facts.tags.get(n.t) orelse return error.GapVariantDropFields;
            var out: Exit = .{ .target = try s.dispatch(n.place, tag, .{ .start = start, .len = count }, rest.target, s.cleanup), .unwind = rest.unwind };
            if (panic != null) out.unwind = .{ .cleanup = try s.dispatch(n.place, tag, .{ .start = start + count, .len = count }, rest.unwind.cleanup, true) };
            return out;
        }

        fn variantOf(s: *const S, id: u32) u32 {
            const p = s.nodes.items[id].place;
            return s.b.projection(p)[p.path.len - 1].downcast;
        }

        fn dispatch(s: *S, p: g.Place, t: ty.Ty, targets: g.Range, otherwise: g.Block, cleanup: bool) !g.Block {
            const start = s.cursor();
            const tag = try s.fresh(t);
            try s.emit(.{ .assign = .{ .place = tag, .value = .{ .discriminant = p } } }, s.origin);
            return s.append(.{ .switch_int = .{ .value = .{ .copy = tag }, .ty = t, .targets = targets, .otherwise = otherwise, .names = .variants } }, s.since(start), cleanup);
        }

        /// The fields below `id`, which is `owner` or one of its variants.
        fn ladder(s: *S, id: u32, owner: u32, variant: u32, exit: Exit, earlier: bool) anyerror!Exit {
            const list = try s.fields(s.nodes.items[owner].t, variant);
            var low: usize = 0;
            while (low < list.len and !s.droppable(list[low].term())) low += 1;
            var out = exit;
            var i = list.len;
            while (i > low) {
                i -= 1;
                const t = list[i].term();
                const index: u32 = @intCast(i);
                out = try s.field(id, .{ .field = .{ .index = index, .ty = t } }, t, .{ .parent = id, .index = index, .kind = .field }, out, earlier or i != low);
            }
            return out;
        }

        fn field(s: *S, id: u32, step: g.Projection, t: ty.Ty, key: Key, exit: Exit, earlier: bool) !Exit {
            if (s.ids.get(key)) |child| return s.end(child, null, exit, earlier);
            if (!s.droppable(t)) return exit;
            const base = s.nodes.items[id].place;
            const start = s.projections.items.len;
            try s.projections.ensureUnusedCapacity(s.a, base.path.len + 1);
            s.projections.appendSliceAssumeCapacity(s.projections.items[base.path.start..][0..base.path.len]);
            s.projections.appendAssumeCapacity(step);
            const at = std.math.cast(u32, start) orelse return error.TooManyDropProjections;
            return s.leaf(.{ .local = base.local, .path = .{ .start = at, .len = base.path.len + 1 } }, null, false, exit, earlier);
        }

        pub fn fields(s: *S, t: ty.Ty, variant: u32) anyerror![]const ty.Arg {
            if (s.facts.variants.get(.{ .t = t, .index = variant })) |v| return s.ts.items(v.elems);
            if (s.facts.parts(s.ts, t)) |list| return s.ts.items(list);
            const slot = try s.fields_of.getOrPut(s.a, .{ .t = t, .variant = variant });
            if (slot.found_existing) return slot.value_ptr.*;
            errdefer _ = s.fields_of.remove(.{ .t = t, .variant = variant });
            const out: []const ty.Arg = switch (s.ts.get(t)) {
                inline .pattern, .via => |v| try s.fields(v.ty, variant),
                .adt => |adt| blk: {
                    if (comptime Q == @TypeOf(null)) return error.GapDropFields;
                    const variants = (try s.solver.q.adt(adt.def)).variants;
                    if (variant >= variants.len) return error.InvalidVariant;
                    const row = try s.a.alloc(ty.Arg, variants[variant].fields.len);
                    for (variants[variant].fields, row) |f, *elem| {
                        var ft = try types.fold.erase(s.ts, try types.fold.subst(s.ts, try s.solver.q.typeOf(f), adt.args));
                        _ = try (try s.solving()).normalize(&ft);
                        elem.* = .of(.ty, ft);
                    }
                    break :blk row;
                },
                .closure => |c| blk: {
                    if (comptime Q == @TypeOf(null)) return error.GapDropFields;
                    break :blk s.ts.items(try types.fold.erase(s.ts, try types.fold.subst(s.ts, (try (try s.solving()).closure(c.def)).captures, c.args)));
                },
                else => return error.GapDropFields,
            };
            try s.fields_of.put(s.a, .{ .t = t, .variant = variant }, out);
            return out;
        }

        fn solving(s: *S) !*Solver {
            if (s.solver.made) |x| return x;
            const table = try s.a.create(types.infer.Table);
            table.* = .init(s.a, s.ts);
            table.erased = true;
            const x = try s.a.create(Solver);
            x.* = .init(s.solver.q, table, s.facts.cache orelse return error.MissingSolverCache, .no_args);
            s.solver.made = x;
            return x;
        }
    };
}

/// The words that hold the bits `at..end`.
const Masks = struct {
    at: u32,
    end: u32,

    fn next(it: *Masks) ?struct { word: usize, bits: u64 } {
        if (it.at >= it.end) return null;
        const low = it.at % 64;
        const n = @min(64 - low, it.end - it.at);
        const bits = (if (n == 64) ~@as(u64, 0) else (@as(u64, 1) << @intCast(n)) - 1) << @intCast(low);
        defer it.at += n;
        return .{ .word = it.at / 64, .bits = bits };
    }
};

test "rust.flow consuming capture and partial struct move use field drop flags" {
    const rust = @import("../../mod.zig");
    const Input = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\fn f(x:Pair)->R {let take=move || x; let y=take(); y.0}
            \\fn invalid(x:Locked)->R {x.0}
            \\struct Locked(R);
            \\impl D for Locked {fn release(&mut self){}}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {fn release(&mut self);}
            \\struct R(i32);
            \\struct Pair(R,R);
            \\impl D for R {fn release(&mut self){}}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Input.read, .edition = .rust2024 });
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1);
    var q = db.worker(a, 0);
    try q.buildIndex();
    const h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const t = try rust.body.check(a, ts, &q, &h, .rust2024);
    var children: std.ArrayList(g.Body) = .empty;
    var cache: rust.flow.Cache = .{};
    const result = try rust.flow.family(a, ts, &q, &cache, &h, &t, t.expr_ty[@backingInt(h.value)], .rust2024, true, &children);
    try std.testing.expect(result == .body);
    try std.testing.expectEqual(1, children.items.len);
    // The closure hands its capture on. The caller ends the field nobody took, and the result where that panics.
    for ([_]g.Body{ result.body, children.items[0] }, [_][2]usize{ .{ 2, 1 }, .{ 0, 0 } }) |body, expected| {
        var calls: [2]usize = @splat(0);
        for (body.blocks) |bb| {
            try std.testing.expect(bb.terminator != .drop);
            if (bb.terminator == .call) calls[@intFromBool(bb.cleanup)] += 1;
        }
        try std.testing.expectEqual(expected, calls);
    }
    const bad = try rust.body.lower(a, &names, names.children(names.table.root)[1], symbols);
    const typed = try rust.body.check(a, ts, &q, &bad, .rust2024);
    const rejected = try rust.flow.runWithItems(a, ts, &q, &cache, &bad, &typed, typed.expr_ty[@backingInt(bad.value)], .rust2024, true);
    try std.testing.expect(rejected == .fault);
    try std.testing.expectEqual(509, @backingInt(rejected.fault.code));
}

// Each number is the order of the drops as rustc runs them, one digit each.
test "rust.flow a value moved or replaced in part drops the rest once" {
    const traits = "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} fn drop<T>(_:T){} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} enum E{Two(D,D),One(D),No} enum W{In(E,D),Out} ";
    const run = " fn f()->i32{let mut n=0; go(&mut n,true); n}";
    const skip = " fn f()->i32{let mut n=0; go(&mut n,false); n}";
    inline for (.{
        .{ "fn go(l:*mut i32,c:bool){let o=E::Two(D(l,1),D(l,2)); if let E::Two(a,_)=o {if c {drop(a);} unsafe{*l=*l*10+5;}} unsafe{*l=*l*10+6;}}", 5162, 1562 },
        .{ "fn go(l:*mut i32,c:bool){let o=if c {E::Two(D(l,1),D(l,2))} else {E::One(D(l,3))}; match o {E::Two(_,b)=>drop(b), E::One(_)=>{}, E::No=>{}} unsafe{*l=*l*10+6;}}", 63, 261 },
        .{ "fn go(l:*mut i32,c:bool){let mut o=E::Two(D(l,1),D(l,2)); if c {if let E::Two(a,_)=o {drop(a);} o=E::One(D(l,3));} unsafe{*l=*l*10+6;} o=E::One(D(l,4)); unsafe{*l=*l*10+7;}}", 61274, 126374 },
        .{ "fn go(l:*mut i32,c:bool){let t=(D(l,4),W::In(E::Two(D(l,1),D(l,2)),D(l,3))); if c {if let W::In(E::Two(_,b),_)=t.1 {drop(b);}} unsafe{*l=*l*10+6;}}", 64123, 26413 },
        .{ "fn go(l:*mut i32,c:bool){let mut i=0; while i<2 {let o=E::Two(D(l,1),D(l,2)); if c==(i==0) {if let E::Two(_,b)=o {drop(b);}} i=i+1; unsafe{*l=*l*10+6;}}}", 612261, 261612 },
        .{ "struct P{a:D,b:D} fn go(l:*mut i32,c:bool){let mut p=P{a:D(l,1),b:D(l,2)}; if c {drop(p.a);} p.a=D(l,3); unsafe{*l=*l*10+6;}}", 1632, 1632 },
        .{ "struct P{a:D,b:D} fn go(l:*mut i32,c:bool){let mut p=P{a:D(l,1),b:D(l,2)}; let r=&mut p; if c {r.b=D(l,3);} unsafe{*l=*l*10+6;}}", 612, 2613 },
        .{ "fn go(l:*mut i32,c:bool){let mut p=D(l,1); if c {set(&mut p,D(l,2));} unsafe{*l=*l*10+6;}} fn set<T>(p:&mut T,v:T){*p=v;}", 61, 162 },
        .{ "struct P{a:D,b:D} fn go(l:*mut i32,c:bool){let p=(P{a:D(l,1),b:D(l,2)},D(l,3)); if c {drop(p.0.b);} else {drop(p.1);} unsafe{*l=*l*10+6;}}", 3612, 2613 },
        .{ "fn go(l:*mut i32,c:bool){let p=[D(l,1),D(l,2),D(l,3)]; if c {let [_,b,_]=p; unsafe{*l=*l*10+5;}} unsafe{*l=*l*10+6;}}", 6123, 52613 },
        .{ "fn look(d:&D,c:bool)->bool{unsafe{*d.0=*d.0*10+8;} c} fn go(l:*mut i32,c:bool){let o=E::Two(D(l,1),D(l,2)); match o {E::Two(a,_) if look(&a,c)=>{unsafe{*l=*l*10+5;}}, E::Two(_,b)=>drop(b), _=>{}} unsafe{*l=*l*10+6;}}", 8261, 85162 },
        .{ "union U{a:u32,b:u8} fn go(l:*mut i32,c:bool){let u=if c {U{b:3}} else {U{a:259}}; unsafe{*l=*l*10+u.b as i32;}}", 3, 3 },
    }) |row| {
        inline for (.{ skip, run }, .{ row[1], row[2] }) |end, expected| try @import("../../code/dispatch.zig").expectSourceIn(.rust2024, traits ++ row[0] ++ end, expected);
    }
}

// The digit 9 is the box's own destructor: it follows what the box still owns.
test "rust.flow a box ends what it still owns and then itself" {
    const traits = "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} fn drop<T>(_:T){} #[lang=\"drop_glue\"] unsafe fn glue<T:PointeeSized>(_:&mut T){} #[lang=\"manually_drop\"] struct M<T>(T); #[lang=\"owned_box\"] struct Box<T:PointeeSized>(*mut T,*mut i32); impl<T:PointeeSized> Drop for Box<T>{fn drop(&mut self){unsafe{*self.1=*self.1*10+9;}}} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} struct P{a:D,b:D} enum O{Some(Box<L>),None} struct L(D,O); ";
    const run = " fn f()->i32{let mut n=0; go(&mut n,true); n}";
    const skip = " fn f()->i32{let mut n=0; go(&mut n,false); n}";
    inline for (.{
        .{ "fn go(l:*mut i32,c:bool){let mut m=M(D(l,1)); let b=Box(&mut m.0 as *mut D,l); if c {drop(*b);} unsafe{*l=*l*10+6;}}", 619, 169 },
        .{ "fn go(l:*mut i32,c:bool){let mut m=M(D(l,1)); let mut b=Box(&mut m.0 as *mut D,l); if c {drop(*b); *b=D(l,3);} unsafe{*l=*l*10+6;}}", 619, 1639 },
        .{ "fn go(l:*mut i32,c:bool){let mut m=M(D(l,1)); let mut b=Box(&mut m.0 as *mut D,l); if c {*b=D(l,3);} unsafe{*l=*l*10+6;}}", 619, 1639 },
        .{ "fn go(l:*mut i32,c:bool){let mut m=M(P{a:D(l,1),b:D(l,2)}); let b=Box(&mut m.0 as *mut P,l); if c {drop(b.a);} else {drop((*b).b);} unsafe{*l=*l*10+6;}}", 2619, 1629 },
        .{ "fn go(l:*mut i32,c:bool){let mut m=M(L(D(l,1),O::None)); let mut n=M(L(D(l,2),O::Some(Box(&mut m.0 as *mut L,l)))); let b=Box(&mut n.0 as *mut L,l); if c {let L(_,o)=*b; unsafe{*l=*l*10+5;}} unsafe{*l=*l*10+6;}}", 62199, 519629 },
        .{ "fn go(l:*mut i32,c:bool){let mut m=M(7); let b=Box(&mut m.0 as *mut i32,l); unsafe{if c {*l=*b;}} unsafe{*l=*l*10+6;}}", 69, 769 },
    }) |row| {
        inline for (.{ skip, run }, .{ row[1], row[2] }) |end, expected| try @import("../../code/dispatch.zig").expectSource(traits ++ row[0] ++ end, expected);
    }
}

// The drops of rustc in the 2021 edition, then in the 2024 edition.
test "rust.flow temporaries of a block tail end where the edition says" {
    const traits = "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} fn drop<T>(_:T){} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} enum E{Two(D,D),One(D),No} fn peek(_:&D)->i32{8} ";
    const skip = " fn f()->i32{let mut n=0; go(&mut n,false); n}";
    const run = " fn f()->i32{let mut n=0; go(&mut n,true); n}";
    inline for (.{
        .{ "fn go(l:*mut i32,_:bool){let x={let a=D(l,1); peek(&D(l,2))}; unsafe{*l=*l*10+x;}}", .{ 128, 128, 218, 218 } },
        .{ "fn go(l:*mut i32,_:bool){let x={let a=D(l,1); peek(&D(l,2))+{let b=D(l,3); peek(&D(l,4))}}; unsafe{*l=*l*10+x;}}", .{ 31436, 31436, 43226, 43226 } },
        .{ "fn go(l:*mut i32,c:bool){let _a=D(l,1); if c {let b=D(l,2); peek(&D(l,3)); peek(&D(l,4)); } else {let b=D(l,5); peek(&D(l,6));}}", .{ 651, 3421, 651, 3421 } },
        .{ "fn go(l:*mut i32,c:bool){let a=D(l,1); match if c {E::One(D(l,2))} else {E::No} {E::One(d)=>{peek(&D(l,3)); drop(d)}, E::Two(..)=>{}, E::No=>{}}}", .{ 1, 321, 1, 321 } },
        .{ "fn go(l:*mut i32,c:bool){inner(l,c); unsafe{*l=*l*10+7;}} fn inner(l:*mut i32,c:bool)->i32{let a=D(l,1); peek(&D(l,2))}", .{ 127, 127, 217, 217 } },
        .{ "fn go(l:*mut i32,c:bool){let _a=D(l,1); if let E::Two(..)=(if c {E::Two(D(l,2),D(l,3))} else {E::One(D(l,4))}) {peek(&D(l,5));} else {peek(&D(l,6));} peek(&D(l,7));}", .{ 6471, 52371, 4671, 52371 } },
        .{ "fn go(l:*mut i32,c:bool){let _a=D(l,1); let x=if let 8=peek(&D(l,2)) {if c {peek(&D(l,3))} else {4}} else {5}; peek(&D(l,6));}", .{ 261, 3261, 261, 3261 } },
        .{ "fn go(l:*mut i32,c:bool){let _a=D(l,1); if let 9=peek(&D(l,2)) {} else if let 8=peek(&D(l,3)) {if c {return;} peek(&D(l,4));}}", .{ 4312, 312, 2431, 231 } },
    }) |row| {
        inline for (.{ skip, run, skip, run }, [_]@import("../../ids.zig").Edition{ .rust2021, .rust2021, .rust2024, .rust2024 }, row[1]) |end, edition, expected| try @import("../../code/dispatch.zig").expectSourceIn(edition, traits ++ row[0] ++ end, expected);
    }
}
