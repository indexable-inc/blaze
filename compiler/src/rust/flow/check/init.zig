//! Forward may-analysis. Gone and assigned-since-storage-live are independent: a moved immutable binding still cannot
//! be assigned twice.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const Key = @import("../paths.zig").Key;
const Run = @import("../paths.zig").Run;
const Origin = @import("../../body/hir.zig").Origin;
const Fault = @import("../fault.zig").Fault;
const Order = @import("../order.zig").Order;
const Work = @import("../order.zig").Work;
const States = @import("../states.zig").States;
const Masks = @import("../states.zig").Masks;
const Allocator = std.mem.Allocator;
const assert = std.debug.assert;

const Word = struct {
    /// The paths that were never set, or moved, each with all that is below it. Which of the two is asked only about
    /// the path of a fault: see `cause`.
    gone: u64 = 0,
    /// Of those, the ones that went on their own, not with what is around them. After a join only this tells that some
    /// way left a value in part: see `divided`.
    apart: u64 = 0,
    assigned: u64 = 0,

    pub fn join(self: *Word, src: Word) bool {
        const old = self.*;
        self.gone |= src.gone;
        self.apart |= src.apart;
        self.assigned |= src.assigned;
        return !std.meta.eql(old, self.*);
    }
};

/// Where a path's bit is and where those of the paths below it are. A local has the bit of its number. What is below a
/// path is a range in the order in which rustc looks for the move to name: its parts, the latest first, then what is
/// below each part, the earliest first. Only paths that move or are written have a bit.
const Path = struct { bit: u32, first: u32, end: u32 };
const Paths = struct {
    ids: IdMap(Key, g.Local) = .empty,
    /// Locals, then the paths of `ids`. None when there are only locals.
    nodes: []Path = &.{},
    /// Nonlocal paths in bit order.
    order: []const Child = &.{},

    const Child = struct { id: g.Local, up: g.Local, index: u32 };

    fn intern(self: *Paths, a: Allocator, ts: ty.Types, b: *const g.Body, p: g.Place) !void {
        var id = p.local;
        var t = b.locals[@backingInt(id)].ty;
        for (b.projection(p)) |step| {
            if (Run.of(ts, t, step)) |run| {
                if (run.to - run.from > Run.max) return error.GapArrayDropLadder;
                for (run.from..run.to) |i| _ = try self.child(a, b, Run.key(@backingInt(id), i));
                return;
            }
            // The move itself is refused where it is read.
            const key = Key.of(ts, t, @backingInt(id), step) orelse {
                if (step == .constant_index or step == .subslice) return error.PartialMove;
                return;
            };
            t = try g.stepType(ts, t, step);
            id = try self.child(a, b, key);
        }
    }

    fn child(self: *Paths, a: Allocator, b: *const g.Body, key: Key) !g.Local {
        const slot = try self.ids.getOrPut(a, key);
        if (!slot.found_existing) {
            const index = std.math.cast(u32, b.locals.len + self.ids.count() - 1) orelse return error.OutOfMemory;
            slot.value_ptr.* = @fromBackingInt(index);
        }
        return slot.value_ptr.*;
    }

    fn collect(self: *Paths, a: Allocator, ts: ty.Types, b: *const g.Body, value: anytype) anyerror!void {
        const T = @TypeOf(value);
        // It reads nothing, so its place would only change the order.
        if (T == g.Statement and value == .ascribe) return;
        if (T == g.Operand) {
            if (value == .move) try self.intern(a, ts, b, value.move);
            return;
        }
        // Only the order needs it: rustc gives a place its path where it is first assigned or moved. Two things are not
        // followed here, so another move can be named: it does so for a place that an index expression or a closure
        // reads too, and it goes to the later arms of a match first.
        if (T == g.Statement and value == .assign) try self.intern(a, ts, b, value.assign.place);
        if (T == g.Terminator and value == .drop) try self.intern(a, ts, b, value.drop.place);
        switch (@typeInfo(T)) {
            .@"union" => switch (value) {
                inline else => |payload| try self.collect(a, ts, b, payload),
            },
            .@"struct" => inline for (comptime std.meta.fieldNames(T)) |name| {
                try self.collect(a, ts, b, @field(value, name));
            },
            else => {},
        }
    }

    fn number(self: *Paths, a: Allocator, locals: usize) !void {
        const n = locals + self.ids.count();
        self.nodes = try a.alloc(Path, n);
        // A path has a higher id than the one around it.
        const around = try a.alloc(u32, n);
        defer a.free(around);
        const size = try a.alloc(u32, n);
        defer a.free(size);
        @memset(size, 0);
        const parts = try a.alloc(u32, n);
        defer a.free(parts);
        @memset(parts, 0);
        var it = self.ids.iterator();
        while (it.next()) |entry| around[@backingInt(entry.value_ptr.*)] = entry.key_ptr.parent;
        var id = n;
        while (id > locals) {
            id -= 1;
            size[around[id]] += size[id] + 1;
            parts[around[id]] += 1;
        }
        // From here on `end` is where the range of the next part starts, until the last part sets it right.
        var next: u32 = @intCast(locals);
        for (self.nodes[0..locals], size[0..locals], parts[0..locals], 0..) |*node, below, own, l| {
            node.* = .{ .bit = @intCast(l), .first = next, .end = next + own };
            next += below;
        }
        for (self.nodes[locals..], around[locals..], size[locals..], parts[locals..]) |*node, up, below, own| {
            parts[up] -= 1;
            const first = self.nodes[up].end;
            self.nodes[up].end += below;
            node.* = .{ .bit = self.nodes[up].first + parts[up], .first = first, .end = first + own };
        }
        const order = try a.alloc(Child, self.ids.count());
        it = self.ids.iterator();
        while (it.next()) |entry| {
            const path = entry.value_ptr.*;
            order[self.nodes[@backingInt(path)].bit - locals] = .{
                .id = path,
                .up = @fromBackingInt(entry.key_ptr.parent),
                .index = entry.key_ptr.index,
            };
        }
        self.order = order;
    }
};

const Plan = @import("../linear.zig").Plan;
const teardown = @import("../teardown.zig");
const Analysis = struct {
    const Taken = struct { origin: Origin, ty: ty.Ty };
    const Trace = struct {
        path: g.Local,
        predecessor: bool = false,
        last: ?Cause = null,
    };
    /// Ended: a drop took the path, and what follows on this way does not set it again.
    const Cause = union(enum) { unset, ended, moved: Taken };
    plan: Plan,
    ts: ty.Types,
    body: *const g.Body,
    paths: Paths,
    /// By block.
    states: *States(Word),
    /// The obligation words before a switch narrows them for one edge.
    saved: []Word,
    order: Order,
    /// By position.
    seen: []bool,
    work: Work,
    origin: Origin,
    fault: ?Fault = null,
    /// The path that an access found gone.
    failed: ?g.Local = null,
    trace: ?*Trace = null,
    reporting: bool = false,
    unwinding: bool = false,
    ends: ?*teardown.Ends = null,
    /// Whether cleanup blocks are looked at. They end values, which needs none of them, and an assignment whose drop
    /// can panic stands on both paths with one state, so only an end with a context can fail in one of them.
    cleanup: bool,
    /// Whether every block gets its row. Without that the only block after another is run on with the state at hand.
    rows: bool,
    /// The position to run on with.
    next: ?u32 = null,

    /// Nothing after it in `transfer` changes the state or leads elsewhere.
    fn follow(self: *Analysis, target: g.Block) !void {
        const at = self.order.at[@backingInt(target)];
        if (self.rows or self.order.before(at).len != 1) return self.edge(target);
        self.next = at;
    }

    fn edge(self: *Analysis, target: g.Block) !void {
        if (self.reporting) return;
        const at = self.order.at[@backingInt(target)];
        if (!try self.states.join(@backingInt(target)) and self.seen[at]) return;
        self.seen[at] = true;
        self.work.put(at);
    }

    /// A canceled path ends no obligation, so it carries none.
    fn abandon(self: *Analysis, target: g.Block) !void {
        self.save();
        for (0..self.saved.len) |i| self.states.at(self.states.width - self.saved.len + i).* = .{};
        try self.edge(target);
        self.restore();
    }

    fn save(self: *Analysis) void {
        for (self.saved, self.states.width - self.saved.len..) |*w, i| w.* = self.states.get(i);
    }

    fn restore(self: *Analysis) void {
        for (self.saved, self.states.width - self.saved.len..) |w, i| self.states.at(i).* = w;
    }

    fn unwind(self: *Analysis, action: g.Unwind) !void {
        switch (action) {
            .cleanup => |target| {
                if (self.cleanup) try self.edge(target);
                if (self.ends) |ends| self.judge(ends);
            },
            .resume_, .unreachable_, .terminate => {},
        }
    }

    /// What each contextual end would meet if the unwind started here.
    fn judge(self: *Analysis, ends: *teardown.Ends) void {
        const fault = self.fault;
        defer self.fault = fault;
        for (ends.drops, ends.key) |d, *state| {
            const drop = self.body.blocks[@backingInt(d)].terminator.drop;
            state.* = .free;
            if (!self.plan.owed(self.states, .{ .move = drop.place })) continue;
            self.fault = null;
            if (drop.with.? == .call) self.read(drop.with.?.call.context);
            state.* = if (self.fault == null and !self.divided(drop.place)) .owed else .lost;
        }
    }

    fn word(self: *Analysis, local: g.Local) *Word {
        return self.states.at(@backingInt(local) >> 6);
    }

    fn bit(local: g.Local) u64 {
        return @as(u64, 1) << @truncate(@backingInt(local));
    }

    fn bitOf(self: *Analysis, id: g.Local) u32 {
        const i = @backingInt(id);
        return if (i < self.body.locals.len) i else self.paths.nodes[i].bit;
    }

    /// The moved path below it that rustc names.
    fn partial(self: *Analysis, id: g.Local) ?g.Local {
        if (self.paths.nodes.len == 0) return null;
        const node = self.paths.nodes[@backingInt(id)];
        var it: Masks = .{ .at = node.first, .end = node.end };
        while (it.next()) |m| {
            const bits = self.states.get(m.word).gone & m.bits;
            if (bits != 0) return self.paths.order[m.word * 64 + @ctz(bits) - self.body.locals.len].id;
        }
        return null;
    }

    fn away(self: *Analysis, id: g.Local) bool {
        const at = self.bitOf(id);
        return self.states.get(at / 64).gone >> @truncate(at) & 1 != 0;
    }

    /// Whether a move of `id` takes `path`.
    fn covers(self: *Analysis, id: g.Local, path: g.Local) bool {
        if (id == path or self.paths.nodes.len == 0) return id == path;
        const node = self.paths.nodes[@backingInt(id)];
        const at = self.bitOf(path);
        return at >= node.first and at < node.end;
    }

    /// The path that rustc names where `id` is not whole: itself, or a part of it that is gone.
    fn lost(self: *Analysis, id: g.Local) ?g.Local {
        return if (self.away(id)) id else self.partial(id);
    }

    /// The moved path that rustc names for a run: in the latest element of it that is not whole.
    fn missing(self: *Analysis, id: g.Local, reach: Run) ?g.Local {
        if (self.paths.nodes.len == 0) return null;
        const node = self.paths.nodes[@backingInt(id)];
        for (self.paths.order[node.first - self.body.locals.len .. node.end - self.body.locals.len]) |child| {
            if (child.up != id) break;
            if (reach.has(child.index)) if (self.lost(child.id)) |path| return path;
        }
        return null;
    }

    /// Whether some way here took a part out of a value that it left.
    fn divided(self: *Analysis, place: g.Place) bool {
        const found = self.part(place) orelse return false;
        // Only a value that ends as a whole is asked about, and no run does.
        assert(found.run == null);
        if (self.paths.nodes.len == 0) return false;
        const node = self.paths.nodes[@backingInt(found.id)];
        var it: Masks = .{ .at = node.first, .end = node.end };
        while (it.next()) |m| if (self.states.get(m.word).apart & m.bits != 0) return true;
        return false;
    }

    /// The path of a place that a move or a drop can take, or the elements of it that the place is a run of.
    fn part(self: *Analysis, place: g.Place) ?struct { id: g.Local, run: ?Run = null } {
        var id = place.local;
        var t = self.body.locals[@backingInt(id)].ty;
        for (self.body.projection(place)) |step| {
            if (Run.of(self.ts, t, step)) |reach| return .{ .id = id, .run = reach };
            const key = Key.of(self.ts, t, @backingInt(id), step) orelse return null;
            id = self.paths.ids.get(key) orelse return null;
            t = g.stepType(self.ts, t, step) catch return null;
        }
        return .{ .id = id };
    }

    /// Marks `id` and all that is below it.
    fn mark(self: *Analysis, id: g.Local, gone: bool) void {
        const at = self.bitOf(id);
        self.markRange(.{ .at = at, .end = at + 1 }, gone);
        if (self.paths.nodes.len == 0) return;
        const node = self.paths.nodes[@backingInt(id)];
        self.markRange(.{ .at = node.first, .end = node.end }, gone);
    }

    fn markRange(self: *Analysis, range: Masks, gone: bool) void {
        var it = range;
        while (it.next()) |m| {
            const old = self.states.get(m.word);
            var new = old;
            new.gone = if (gone) old.gone | m.bits else old.gone & ~m.bits;
            new.apart &= ~m.bits;
            if (!std.meta.eql(new, old)) self.states.at(m.word).* = new;
        }
    }

    fn readLocal(self: *Analysis, local: g.Local) void {
        _ = self.access(.of(local), false);
    }

    fn moveFault(self: *Analysis, place: g.Place, code: @FieldType(Fault, "code"), t: ?ty.Ty) void {
        if (self.fault != null) return;
        const local = self.body.locals[@backingInt(place.local)];
        self.fault = .{
            .origin = self.origin,
            .code = code,
            .of = t,
            .moved_name = local.name,
            .binding = if (local.name != .empty and (code == .moved or code == .borrowed_content))
                local.origin
            else
                null,
        };
    }

    fn movedFrom(self: *Analysis, place: g.Place, t: ty.Ty, id: g.Local) void {
        if (self.fault != null) return;
        self.failed = id;
        self.moveFault(place, .moved, t);
    }

    fn access(self: *Analysis, place: g.Place, writing: bool) ?g.Local {
        var t = self.body.locals[@backingInt(place.local)].ty;
        var path: ?g.Local = place.local;
        for (self.body.projection(place)) |step| {
            if (step == .index) self.readLocal(step.index);
            const id = path orelse continue;
            const key = Key.of(self.ts, t, @backingInt(id), step);
            path = if (key) |k| self.paths.ids.get(k) else null;
            // A read asks about the deepest path to the place, a write about the outermost one that is gone.
            if (writing or path == null) {
                const named = if (self.away(id))
                    id
                else if (Run.of(self.ts, t, step)) |reach|
                    self.missing(id, reach)
                else if (key == null)
                    // A computed index can reach any element.
                    self.partial(id)
                else
                    null;
                if (named) |x| self.movedFrom(place, t, x);
            }
            t = g.stepType(self.ts, t, step) catch return null;
        }
        if (!writing) if (path) |id| if (self.lost(id)) |x| self.movedFrom(place, t, x);
        return path;
    }

    fn read(self: *Analysis, place: g.Place) void {
        _ = self.access(place, false);
    }

    fn kill(self: *Analysis, local: g.Local) void {
        self.mark(local, true);
        self.word(local).assigned &= ~bit(local);
        self.note(local, .unset);
    }

    /// `t` is the type that a move takes. A drop has none.
    fn consume(self: *Analysis, place: g.Place, t: ?ty.Ty) !void {
        const found = self.part(place) orelse return error.PartialMove;
        self.plan.move(self.states, place);
        const reach = found.run orelse return self.take(found.id, t);
        for (reach.from..reach.to) |i| self.take(self.paths.ids.get(Run.key(@backingInt(found.id), i)).?, t);
    }

    fn take(self: *Analysis, id: g.Local, t: ?ty.Ty) void {
        self.note(id, if (t) |moving| .{ .moved = .{ .origin = self.origin, .ty = moving } } else .ended);
        self.mark(id, true);
        const at = self.bitOf(id);
        self.states.at(at / 64).apart |= @as(u64, 1) << @truncate(at);
    }

    /// Records why `id` goes away here, if that takes the traced path and comes before the rejected access.
    fn note(self: *Analysis, id: g.Local, why: Cause) void {
        const trace = self.trace orelse return;
        if (!self.covers(id, trace.path) or !trace.predecessor and self.fault != null) return;
        // A drop leaves out what is gone already.
        if (why == .ended and self.away(trace.path)) return;
        trace.last = why;
    }

    /// Why the rejected path is gone, by the rule of rustc. Going back without a backedge, the first move that it meets
    /// is the cause. If it meets none and some way back never sets the local, the local is unset, whatever an earlier
    /// iteration of a loop moved. Otherwise the cause is such an earlier move.
    /// It runs the settled rows again, because a source location per bit in the dataflow state would charge every
    /// successful body.
    fn cause(self: *Analysis, a: Allocator, from: u32, path: g.Local) !Cause {
        var work: Work = try .init(a, self.order.blocks.len, .backward);
        defer work.deinit(a);
        for ([_]bool{ false, true }) |backedges| {
            var trace: Trace = .{ .path = path };
            self.trace = &trace;
            defer self.trace = null;
            var unset = false;
            work.put(from);
            while (work.pop()) |at| {
                if (!self.seen[at]) continue;
                // A backedge can reach the first block again, this time including the moves after the rejected access.
                if (backedges and trace.predecessor) self.seen[at] = false;
                const block = self.order.blocks[at];
                self.states.load(@backingInt(block));
                const before = self.away(path);
                self.fault = null;
                trace.last = null;
                try self.transfer(block);
                if (trace.predecessor and !self.away(path)) continue;
                trace.predecessor = true;
                if (trace.last) |last| switch (last) {
                    .moved, .ended => return last,
                    .unset => unset = true,
                } else if (before) {
                    if (at == 0) unset = true;
                    for (self.order.before(at)) |prev| if (backedges or prev < at) work.put(prev);
                }
            }
            if (unset) return .unset;
        }
        // The path is gone at `from`, and the second walk goes back over every way there.
        unreachable;
    }

    fn owe(self: *Analysis, code: ?@FieldType(Fault, "code")) void {
        if (self.fault == null and !self.unwinding) {
            if (code) |c| {
                self.fault = .{ .origin = self.origin, .code = c };
            }
        }
    }

    fn write(self: *Analysis, place: g.Place) void {
        const local = place.local;
        if (place.path.len != 0) {
            const id = self.access(place, true);
            var t = self.body.locals[@backingInt(local)].ty;
            for (self.body.projection(place)) |step| {
                if (step == .deref and self.ts.tag(t) != .adt) return;
                t = g.stepType(self.ts, t, step) catch return;
            }
            if (id) |field| self.mark(field, false);
            return;
        }
        const w = self.word(local);
        const mask = bit(local);
        if (w.assigned & mask != 0 and !self.body.locals[@backingInt(local)].mutable and self.fault == null) {
            self.fault = .{ .origin = self.origin, .code = .immutable };
        }
        self.mark(local, false);
        w.assigned |= mask;
    }

    fn operand(self: *Analysis, op: g.Operand) !void {
        switch (op) {
            .constant => {},
            .copy => |p| self.read(p),
            .move => |p| {
                self.read(p);
                const path = self.body.projection(p);
                var parent = self.body.locals[@backingInt(p.local)].ty;
                var refused: ?@FieldType(Fault, "code") = null;
                for (path) |step| {
                    switch (step) {
                        .index => refused = .indexed_move,
                        .deref => if (self.ts.tag(parent) != .adt) {
                            refused = .borrowed_content;
                        },
                        .constant_index, .subslice => if (self.ts.tag(parent) == .slice) {
                            refused = .indexed_move;
                        },
                        .field => if (refused == null and self.plan.destructors.contains(parent)) {
                            refused = .destructor_move;
                        },
                        .downcast => {},
                    }
                    parent = try g.stepType(self.ts, parent, step);
                }
                if (refused == .borrowed_content and self.ts.tag(parent) == .slice) refused = .indexed_move;
                if (refused) |code| {
                    const local = self.body.locals[@backingInt(p.local)];
                    if (local.head == .ends and self.fault == null) {
                        self.fault = .{ .code = .head_temporary, .origin = local.origin };
                        return;
                    }
                    self.moveFault(p, code, parent);
                    return;
                }
                try self.consume(p, parent);
            },
        }
    }

    fn operands(self: *Analysis, range: g.Range) !void {
        for (self.body.operands[range.start..][0..range.len]) |op| try self.operand(op);
    }

    fn rvalue(self: *Analysis, value: g.Rvalue) !void {
        switch (value) {
            .use => |op| try self.operand(op),
            inline .unary, .cast, .repeat => |v| try self.operand(v.value),
            inline .binary, .checked, .unchecked => |v| {
                try self.operand(v.lhs);
                try self.operand(v.rhs);
            },
            inline .ref, .raw_ref => |v| self.read(v.place),
            .discriminant => |p| self.read(p),
            .aggregate => |v| try self.operands(v.fields),
            .thread_local, .size_of, .align_of, .runtime_check => {},
        }
    }

    fn statement(self: *Analysis, stmt: g.Statement) !void {
        switch (stmt) {
            .storage_live, .storage_dead => |local| {
                self.owe(self.plan.discard(self.states, .of(local)));
                self.kill(local);
            },
            .assign => |v| {
                const owed = self.plan.assign(self.states, v.place, v.value);
                try self.rvalue(v.value);
                self.write(v.place);
                self.owe(owed);
            },
            .set_discriminant => return error.VariantInitialization,
            .fake_read => |v| if (v.cause == .destructure)
                self.plan.destructure(self.states, v.place)
            else
                self.read(v.place),
            .assume => |op| try self.operand(op),
            .copy_nonoverlapping => |v| {
                try self.operand(v.from);
                try self.operand(v.to);
                try self.operand(v.count);
            },
            // Type ascriptions and place mentions don't load the place.
            .ascribe, .mention => {},
        }
    }

    fn run(self: *Analysis) !void {
        while (self.work.pop()) |first| {
            var at = first;
            self.states.load(@backingInt(self.order.blocks[at]));
            while (true) {
                try self.transfer(self.order.blocks[at]);
                at = self.next orelse break;
                self.next = null;
            }
        }
    }

    /// From the state at the start of the block.
    fn transfer(self: *Analysis, id: g.Block) !void {
        const block = &self.body.blocks[@backingInt(id)];
        // A panic may leave obligations open; only a teardown looks at them there.
        self.unwinding = block.cleanup;
        const r = block.statements;
        for (self.body.statements[r.start..][0..r.len], self.body.statement_origins[r.start..][0..r.len]) |stmt, origin| {
            self.origin = origin;
            try self.statement(stmt);
        }
        self.origin = block.origin;
        switch (block.terminator) {
            .goto => |target| try self.follow(target),
            .return_ => {
                self.readLocal(.ret);
                self.owe(self.plan.exit(self.states));
            },
            .unwind_resume, .unwind_terminate, .unreachable_, .canceled => {},
            .switch_int => |v| {
                try self.operand(v.value);
                const targets = self.body.targets[v.targets.start..][0..v.targets.len];
                const subject = self.plan.subject(block) orelse {
                    for (targets) |t| try self.edge(t.block);
                    if (v.otherwise) |target| try self.edge(target);
                    return;
                };
                self.save();
                for (targets) |t| {
                    self.plan.is(self.states, subject, t.value);
                    try self.edge(t.block);
                    self.restore();
                }
                if (v.otherwise) |target| {
                    for (targets) |t| self.plan.not(self.states, subject, t.value);
                    try self.edge(target);
                }
            },
            .call => |v| {
                self.owe(self.plan.give(self.states, v.callee, v.args, v.dest));
                try self.operand(v.callee);
                try self.operands(v.args);
                try self.unwind(v.unwind);
                if (v.target) |target| {
                    self.write(v.dest);
                    self.owe(self.plan.returned(self.states, v.callee, v.dest));
                    try self.follow(target);
                }
            },
            .tail_call => |v| {
                try self.operand(v.callee);
                self.owe(self.plan.give(self.states, v.callee, v.args, null));
                try self.operands(v.args);
                self.owe(self.plan.exit(self.states));
            },
            .drop => |v| {
                // Before elaboration a drop of an uninitialized place is conditional.
                const owed = self.plan.discard(self.states, v.place);
                if (v.with) |with| if (owed != null) switch (with) {
                    // Also where it unwinds: with no context chosen, the value would silently leak there.
                    .rejected => |f| if (self.fault == null) {
                        self.fault = self.body.end_faults[f];
                    },
                    .ambiguous, .choices => if (self.fault == null) {
                        self.fault = .{ .origin = self.origin, .code = .linear_context };
                    },
                    .call => |c| {
                        self.plan.reached[@backingInt(id)] = true;
                        if (self.divided(v.place)) self.moveFault(v.place, .linear_divided, null);
                        self.read(c.context);
                    },
                } else {} else self.owe(owed);
                // What a place behind a reference or an index loses, the assignment after it puts back.
                if (self.part(v.place) != null) try self.consume(v.place, null);
                // Ordinary glue can unwind even where no contextual call runs.
                if (v.with == null or owed != null or self.plan.glue[@backingInt(id)]) try self.unwind(v.unwind);
                try self.follow(v.target);
            },
            .assert => |v| {
                try self.operand(v.cond);
                switch (v.message) {
                    .bounds => |m| {
                        try self.operand(m.len);
                        try self.operand(m.index);
                    },
                    .misaligned => |m| {
                        try self.operand(m.required);
                        try self.operand(m.found);
                    },
                    .invalid_enum => |op| try self.operand(op),
                    .overflow, .overflow_neg, .div_by_zero, .rem_by_zero, .null_pointer, .resumed => {},
                }
                try self.unwind(v.unwind);
                try self.follow(v.target);
            },
            .false_edge => |v| {
                try self.edge(v.real);
                try self.edge(v.imaginary);
            },
            .false_unwind => |v| {
                try self.edge(v.real);
                try self.unwind(v.unwind);
            },
            .yield => |v| {
                try self.operand(v.value);
                self.owe(self.plan.suspended(self.states));
                if (v.on_drop) |target| try self.abandon(target);
                self.write(v.resume_arg);
                try self.edge(v.resume_at);
            },
        }
    }
};

pub fn check(a: Allocator, ts: ty.Types, b: *const g.Body, plan: Plan) !?Fault {
    return examine(a, ts, b, plan, null);
}

/// With `ends`, the body gets a cleanup path for each state that its contextual ends can meet.
pub fn examine(a: Allocator, ts: ty.Types, b: *const g.Body, plan: Plan, ends: ?*teardown.Ends) !?Fault {
    var paths: Paths = .{};
    defer paths.ids.deinit(a);
    defer a.free(paths.nodes);
    defer a.free(paths.order);
    if (b.projections.len != 0) {
        for (b.statements) |stmt| try paths.collect(a, ts, b, stmt);
        for (b.blocks) |*block| try paths.collect(a, ts, b, block.terminator);
        for (b.operands) |op| try paths.collect(a, ts, b, op);
        if (paths.ids.count() != 0) try paths.number(a, b.locals.len);
    }
    const width = (std.math.divCeil(usize, b.locals.len + paths.ids.count(), 64) catch
        return error.OutOfMemory) + plan.width();
    const order: Order = try .init(a, b);
    defer order.deinit(a);
    const contextual = for (b.blocks) |*block| {
        if (block.cleanup and block.terminator == .drop and block.terminator.drop.with != null) break true;
    } else false;
    const all = ends != null;
    const first = try pass(a, ts, b, plan, ends, paths, width, order, all or contextual, all);
    // Which fault comes first is read from the rows.
    if (first == null or all) return null;
    return pass(a, ts, b, plan, null, paths, width, order, contextual, true);
}

fn pass(
    a: Allocator,
    ts: ty.Types,
    b: *const g.Body,
    plan: Plan,
    ends: ?*teardown.Ends,
    paths: Paths,
    width: usize,
    order: Order,
    cleanup: bool,
    rows: bool,
) !?Fault {
    var states: States(Word) = try .init(a, b.blocks.len, width);
    defer states.deinit();
    const seen = try a.alloc(bool, order.blocks.len);
    defer a.free(seen);
    @memset(seen, false);
    const work: Work = try .init(a, order.blocks.len, .forward);
    defer work.deinit(a);
    const saved = try a.alloc(Word, plan.width());
    defer a.free(saved);
    var unset: Masks = .{ .at = 0, .end = @intCast(b.locals.len + paths.ids.count()) };
    while (unset.next()) |m| states.at(m.word).gone = m.bits;
    var analysis: Analysis = .{
        .plan = plan,
        .ts = ts,
        .body = b,
        .paths = paths,
        .states = &states,
        .saved = saved,
        .order = order,
        .seen = seen,
        .work = work,
        .origin = b.blocks[0].origin,
        .cleanup = cleanup,
        .rows = rows,
    };

    for (0..b.args) |i| {
        const l: g.Local = @fromBackingInt(@intCast(i + 1));
        analysis.write(.of(l));
        if (!plan.consumes or plan.receiver == l) plan.arrive(&states, l);
    }
    try analysis.edge(.entry);
    try analysis.run();
    if (ends) |all| {
        analysis.reporting = true;
        analysis.ends = all;
        for (order.at, 0..) |at, i| {
            const id: g.Block = @fromBackingInt(@as(u32, @intCast(i)));
            const block = &b.blocks[i];
            if (at == @import("../order.zig").none or !seen[at] or block.cleanup) continue;
            const head = teardown.unwindOf(block.terminator) orelse continue;
            @memset(all.key, .free);
            states.load(i);
            try analysis.transfer(id);
            try all.enter(id, head);
        }
        return null;
    }
    // Which fault came first depends on the order of the work. So a rejected body is looked at again after all loops
    // converge, in stable block order.
    if (analysis.fault == null or !rows) return analysis.fault;
    analysis.reporting = true;
    analysis.fault = null;
    for (order.at, 0..) |at, i| {
        if (at == @import("../order.zig").none or !seen[at]) continue;
        states.load(i);
        try analysis.transfer(@fromBackingInt(@as(u32, @intCast(i))));
        if (analysis.fault) |fault| {
            var out = fault;
            if (fault.code == .moved) {
                switch (try analysis.cause(a, at, analysis.failed.?)) {
                    .unset => {
                        out.code = .uninitialized;
                        out.binding = null;
                    },
                    // No move is there to name.
                    .ended => {},
                    .moved => |taken| {
                        out.related = taken.origin;
                        out.moved_type = taken.ty;
                    },
                }
            }
            return out;
        }
    }
    return null;
}

test "rust.flow initialization at joins and loop backedges across bitset words" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const ts: ty.Types = .{ .global = try arena.allocator().create(ty.Global) };
    try ts.global.init(arena.allocator());
    const origin: Origin = .{
        .place = .{ .buffer = @fromBackingInt(0), .node = @fromBackingInt(0) },
        .token = @fromBackingInt(0),
    };
    const arg: g.Place = .of(@fromBackingInt(1));
    const x: g.Place = .of(@fromBackingInt(65));
    const init: g.Block = @fromBackingInt(1);
    const exit: g.Block = @fromBackingInt(2);
    const locals: [66]g.LocalInfo = @splat(.{ .ty = .bool, .mutable = false, .origin = origin });
    var blocks = [_]g.BlockInfo{
        .{ .origin = origin, .statements = .{}, .terminator = .{ .switch_int = .{
            .value = .{ .copy = arg },
            .ty = .bool,
            .targets = .{ .len = 1 },
            .otherwise = exit,
        } } },
        .{ .origin = origin, .statements = .{ .len = 1 }, .terminator = .{ .goto = exit } },
        .{ .origin = origin, .statements = .{ .start = 1, .len = 1 }, .terminator = .return_ },
    };
    const body: g.Body = .{
        .phase = .built,
        .owner = .none,
        .args = 1,
        .locals = &locals,
        .blocks = &blocks,
        .statements = &.{
            .{ .assign = .{ .place = x, .value = .{ .use = .{ .copy = arg } } } },
            .{ .assign = .{ .place = .of(.ret), .value = .{ .use = .{ .copy = x } } } },
        },
        .statement_origins = &.{ origin, origin },
        .targets = &.{.{ .value = 1, .block = init }},
        .operands = &.{},
        .projections = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    try t.expect((try check(t.allocator, ts, &body, .{})).?.code == .uninitialized);
    blocks[0].terminator = .{ .goto = init };
    try t.expect(try check(t.allocator, ts, &body, .{}) == null);
    blocks[1].terminator = .{ .goto = init };
    try t.expect((try check(t.allocator, ts, &body, .{})).?.code == .immutable);
}

test "rust.flow nested field moves keep siblings available and reinitialize across edges" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const ts: ty.Types = .{ .global = try arena.allocator().create(ty.Global) };
    try ts.global.init(arena.allocator());
    const origin: Origin = .{ .place = .{ .buffer = @fromBackingInt(0), .node = .none }, .token = @fromBackingInt(0) };
    const arg: g.Local = @fromBackingInt(1);
    const tmp: g.Place = .of(@fromBackingInt(2));
    const field: g.Place = .{ .local = arg, .path = .{ .len = 2 } };
    const sibling: g.Place = .{ .local = arg, .path = .{ .start = 2, .len = 2 } };
    const parent: g.Place = .{ .local = arg, .path = .{ .len = 1 } };
    const locals: [3]g.LocalInfo = @splat(.{ .ty = .bool, .mutable = true, .origin = origin });
    var stmts = [_]g.Statement{
        .{ .assign = .{ .place = tmp, .value = .{ .use = .{ .move = field } } } },
        .{ .fake_read = .{ .cause = .let, .place = sibling } },
        .{ .assign = .{ .place = field, .value = .{ .use = .{ .move = tmp } } } },
        .{ .assign = .{ .place = .of(.ret), .value = .{ .use = .{ .move = .of(arg) } } } },
    };
    const first: g.Projection = .{ .field = .{ .index = 0, .ty = .bool } };
    const body: g.Body = .{
        .phase = .built,
        .owner = .none,
        .args = 1,
        .locals = &locals,
        .blocks = &.{
            .{ .origin = origin, .statements = .{ .len = 1 }, .terminator = .{ .goto = @fromBackingInt(1) } },
            .{ .origin = origin, .statements = .{ .start = 1, .len = 3 }, .terminator = .return_ },
        },
        .statements = &stmts,
        .statement_origins = &.{ .{ .place = origin.place, .token = @fromBackingInt(7) }, origin, origin, origin },
        .targets = &.{},
        .operands = &.{},
        .projections = &.{ first, first, first, .{ .field = .{ .index = 1, .ty = .bool } } },
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    try t.expect(try check(t.allocator, ts, &body, .{}) == null);
    for ([_]g.Place{ field, parent, .of(arg) }) |partial| {
        stmts[1].fake_read.place = partial;
        const failure = (try check(t.allocator, ts, &body, .{})).?;
        try t.expect(failure.code == .moved);
        try t.expectEqual(7, @backingInt(failure.related.?.token));
    }
    stmts[1].fake_read.place = sibling;
    stmts[2].assign.place = sibling;
    try t.expect((try check(t.allocator, ts, &body, .{})).?.code == .moved);
    stmts[2].assign.place = parent;
    try t.expect(try check(t.allocator, ts, &body, .{}) == null);
}
