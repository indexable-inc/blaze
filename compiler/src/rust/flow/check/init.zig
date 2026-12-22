//! Forward may-analysis. Unavailable, moved and assigned-since-storage-live
//! are independent: a moved immutable binding still cannot be assigned twice.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const Origin = @import("../../body/hir.zig").Origin;
const Fault = @import("../fault.zig").Fault;

const Word = struct {
    unavailable: u64 = 0,
    moved: u64 = 0,
    assigned: u64 = 0,

    fn join(self: *Word, src: Word) bool {
        const old = self.*;
        self.unavailable |= src.unavailable;
        self.moved |= src.moved;
        self.assigned |= src.assigned;
        return old.unavailable != self.unavailable or old.moved != self.moved or old.assigned != self.assigned;
    }
};

const Status = enum { unseen, queued, visited };

// Field ids follow local ids. Only paths that can move need a bit.
// The active sibling lists are scratch for one transfer, so restoring a
// subtree visits moved descendants, never every sibling of every assignment.
const Path = struct {
    parent: g.Local = .ret,
    first: g.Local = .ret,
    next: g.Local = .ret,
    prev: g.Local = .ret,
};
const Key = struct {
    parent: g.Local,
    index: u32,
    variant: bool,

    fn of(parent: g.Local, step: g.Projection) ?Key {
        return switch (step) {
            .field => |f| .{ .parent = parent, .index = f.index, .variant = false },
            .downcast => |v| .{ .parent = parent, .index = v, .variant = true },
            .index, .constant_index, .deref, .subslice => null,
        };
    }
};
const Paths = struct {
    ids: IdMap(Key, g.Local) = .empty,
    nodes: []Path = &.{},

    fn intern(self: *Paths, a: std.mem.Allocator, b: *const g.Body, p: g.Place) !void {
        var id = p.local;
        for (b.projection(p)) |step| {
            if (step == .index or step == .deref) return;
            const slot = try self.ids.getOrPut(a, Key.of(id, step) orelse return error.PartialMove);
            if (!slot.found_existing) {
                const index = std.math.cast(u32, b.locals.len + self.ids.count() - 1) orelse return error.OutOfMemory;
                slot.value_ptr.* = @fromBackingInt(index);
            }
            id = slot.value_ptr.*;
        }
    }

    fn collect(self: *Paths, a: std.mem.Allocator, b: *const g.Body, value: anytype) error{ OutOfMemory, PartialMove }!void {
        const T = @TypeOf(value);
        if (T == g.Operand) {
            if (value == .move) try self.intern(a, b, value.move);
            return;
        }
        if (T == g.Terminator and value == .drop) try self.intern(a, b, value.drop.place);
        switch (@typeInfo(T)) {
            .@"union" => switch (value) {
                inline else => |payload| try self.collect(a, b, payload),
            },
            .@"struct" => inline for (comptime std.meta.fieldNames(T)) |name| {
                try self.collect(a, b, @field(value, name));
            },
            else => {},
        }
    }

    fn activate(self: Paths, start: g.Local, root_count: usize) void {
        var id = start;
        while (@backingInt(id) >= root_count) {
            const node = &self.nodes[@backingInt(id)];
            const parent = &self.nodes[@backingInt(node.parent)];
            if (parent.first == id or node.prev != .ret) break;
            node.next = parent.first;
            if (parent.first != .ret) self.nodes[@backingInt(parent.first)].prev = id;
            parent.first = id;
            id = node.parent;
        }
    }
};

const Plan = @import("../../ext/effects/linear.zig").Plan;
const Analysis = struct {
    plan: Plan,
    body: *const g.Body,
    paths: Paths,
    inputs: []Word,
    state: []Word,
    /// The obligation words before a switch narrows them for one edge.
    saved: []Word,
    status: []Status,
    queue: []g.Block,
    head: usize = 0,
    tail: usize = 0,
    count: usize = 0,
    origin: Origin,
    fault: ?Fault = null,
    reporting: bool = false,
    unwinding: bool = false,

    fn input(self: *Analysis, block: g.Block) []Word {
        const n = self.state.len;
        return self.inputs[@as(usize, @backingInt(block)) * n ..][0..n];
    }

    fn edge(self: *Analysis, target: g.Block) void {
        self.flow(target, self.state.len);
    }
    /// A canceled path ends no obligation, so it carries none.
    fn abandon(self: *Analysis, target: g.Block) void {
        self.flow(target, self.state.len - self.plan.width());
    }
    fn flow(self: *Analysis, target: g.Block, len: usize) void {
        if (self.reporting) return;
        const status = &self.status[@backingInt(target)];
        var changed = status.* == .unseen;
        for (self.input(target)[0..len], self.state[0..len]) |*dest, src| {
            if (dest.join(src)) changed = true;
        }
        if (!changed or status.* == .queued) return;
        status.* = .queued;
        self.queue[self.tail] = target;
        self.tail += 1;
        if (self.tail == self.queue.len) self.tail = 0;
        self.count += 1;
    }

    fn unwind(self: *Analysis, action: g.Unwind) void {
        switch (action) {
            .cleanup => |target| self.edge(target),
            .resume_, .unreachable_, .terminate => {},
        }
    }

    fn word(self: *Analysis, local: g.Local) *Word {
        return &self.state[@backingInt(local) >> 6];
    }

    fn bit(local: g.Local) u64 {
        return @as(u64, 1) << @truncate(@backingInt(local));
    }

    fn moved(self: *Analysis, id: g.Local) bool {
        return self.word(id).moved & bit(id) != 0;
    }

    fn partial(self: *Analysis, id: g.Local) bool {
        return self.paths.nodes.len != 0 and self.paths.nodes[@backingInt(id)].first != .ret;
    }

    fn divided(self: *Analysis, place: g.Place) bool {
        var id = place.local;
        for (self.body.projection(place)) |step| id = self.paths.ids.get(Key.of(id, step) orelse return false) orelse return false;
        return self.partial(id);
    }

    fn unlink(self: *Analysis, id: g.Local) g.Local {
        const node = &self.paths.nodes[@backingInt(id)];
        if (node.prev != .ret) self.paths.nodes[@backingInt(node.prev)].next = node.next else self.paths.nodes[@backingInt(node.parent)].first = node.next;
        if (node.next != .ret) self.paths.nodes[@backingInt(node.next)].prev = node.prev;
        node.prev = .ret;
        node.next = .ret;
        return node.parent;
    }

    fn clear(self: *Analysis, start: g.Local) void {
        if (self.paths.nodes.len == 0) return;
        var id = start;
        while (true) {
            const node = &self.paths.nodes[@backingInt(id)];
            if (node.first != .ret) {
                id = node.first;
                continue;
            }
            self.word(id).moved &= ~bit(id);
            if (id == start) break;
            id = self.unlink(id);
        }
        while (@backingInt(id) >= self.body.locals.len and !self.partial(id) and !self.moved(id)) id = self.unlink(id);
    }

    fn readLocal(self: *Analysis, local: g.Local) void {
        _ = self.access(.of(local), false);
    }

    fn access(self: *Analysis, place: g.Place, writing: bool) ?g.Local {
        const w = self.word(place.local);
        if (w.unavailable & bit(place.local) != 0 and self.fault == null) self.fault = .{ .origin = self.origin, .code = if (self.moved(place.local)) .moved else .uninitialized };
        var path: ?g.Local = place.local;
        for (self.body.projection(place)) |step| {
            if (step == .index) self.readLocal(step.index);
            if (path) |id| {
                if (self.moved(id) and self.fault == null) self.fault = .{ .origin = self.origin, .code = .moved };
                path = if (Key.of(id, step)) |key| self.paths.ids.get(key) else null;
            }
        }
        if (path) |id| {
            if (!writing and (self.moved(id) or self.partial(id)) and self.fault == null) self.fault = .{ .origin = self.origin, .code = .moved };
        }
        return path;
    }

    fn read(self: *Analysis, place: g.Place) void {
        _ = self.access(place, false);
    }

    fn kill(self: *Analysis, local: g.Local) void {
        self.clear(local);
        const w = self.word(local);
        const mask = bit(local);
        w.unavailable |= mask;
        w.assigned &= ~mask;
        w.moved &= ~mask;
    }

    fn consume(self: *Analysis, place: g.Place) !void {
        var id = place.local;
        for (self.body.projection(place)) |step| {
            id = self.paths.ids.get(Key.of(id, step) orelse return error.PartialMove) orelse return error.PartialMove;
        }
        if (place.path.len == 0) self.word(id).unavailable |= bit(id);
        self.plan.move(self.state, place);
        self.word(id).moved |= bit(id);
        self.paths.activate(id, self.body.locals.len);
    }

    fn owe(self: *Analysis, code: ?@FieldType(Fault, "code")) void {
        if (self.fault == null and !self.unwinding) if (code) |c| {
            self.fault = .{ .origin = self.origin, .code = c };
        };
    }

    fn write(self: *Analysis, place: g.Place) void {
        const local = place.local;
        const w = self.word(local);
        const mask = bit(local);
        if (place.path.len != 0) {
            const id = self.access(place, true);
            for (self.body.projection(place)) |step| {
                if (step == .deref) return;
            }
            if (!self.body.locals[@backingInt(local)].mutable and self.fault == null) self.fault = .{ .origin = self.origin, .code = .readonly };
            if (id) |field| if (self.moved(field) or self.partial(field)) self.clear(field);
            return;
        }
        if (w.assigned & mask != 0 and !self.body.locals[@backingInt(local)].mutable and self.fault == null) {
            self.fault = .{ .origin = self.origin, .code = .immutable };
        }
        self.clear(local);
        w.unavailable &= ~mask;
        w.moved &= ~mask;
        w.assigned |= mask;
    }

    fn operand(self: *Analysis, op: g.Operand) !void {
        switch (op) {
            .constant => {},
            .copy => |p| self.read(p),
            .move => |p| {
                self.read(p);
                const path = self.body.projection(p);
                var end = path.len;
                while (end != 0) {
                    end -= 1;
                    const step = path[end];
                    if (step == .index or step == .deref) {
                        if (self.fault == null) self.fault = .{
                            .origin = self.origin,
                            .code = if (step == .index) .indexed_move else .borrowed_content,
                        };
                        return;
                    }
                }
                if (self.plan.destructors.count() != 0) {
                    var parent = self.body.locals[@backingInt(p.local)].ty;
                    for (path) |step| {
                        if (step == .downcast) continue;
                        if (step != .field) break;
                        if (self.plan.destructors.contains(parent)) {
                            if (self.fault == null) self.fault = .{ .origin = self.origin, .code = .destructor_move };
                            return;
                        }
                        parent = step.field.ty;
                    }
                }
                try self.consume(p);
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
            .discriminant => |p| {
                // Reading the tag does not read any partially moved payload.
                if (self.access(p, true)) |id| {
                    if (self.moved(id) and self.fault == null) self.fault = .{ .origin = self.origin, .code = .moved };
                }
            },
            .aggregate => |v| try self.operands(v.fields),
            .thread_local, .size_of, .align_of, .runtime_check => {},
        }
    }

    fn statement(self: *Analysis, stmt: g.Statement) !void {
        switch (stmt) {
            .storage_live, .storage_dead => |local| {
                self.owe(self.plan.discard(self.state, .of(local)));
                self.kill(local);
            },
            .assign => |v| {
                const owed = self.plan.assign(self.state, v.place, v.value);
                try self.rvalue(v.value);
                self.write(v.place);
                self.owe(owed);
            },
            .set_discriminant => return error.VariantInitialization,
            .fake_read => |v| if (v.cause == .destructure) self.plan.destructure(self.state, v.place) else self.read(v.place),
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

    fn transfer(self: *Analysis, id: g.Block) !void {
        @memcpy(self.state, self.input(id));
        if (self.paths.nodes.len != 0) {
            for (self.paths.nodes) |*node| node.* = .{ .parent = node.parent };
            for (self.body.locals.len..self.paths.nodes.len) |i| {
                const path: g.Local = @fromBackingInt(@as(u32, @intCast(i)));
                if (self.moved(path)) self.paths.activate(path, self.body.locals.len);
            }
        }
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
            .goto => |target| self.edge(target),
            .return_ => {
                self.readLocal(.ret);
                self.owe(self.plan.exit(self.state));
            },
            .unwind_resume, .unwind_terminate, .unreachable_ => {},
            .switch_int => |v| {
                try self.operand(v.value);
                const targets = self.body.targets[v.targets.start..][0..v.targets.len];
                const subject = self.plan.subject(block) orelse {
                    for (targets) |t| self.edge(t.block);
                    if (v.otherwise) |target| self.edge(target);
                    return;
                };
                const words = self.state[self.state.len - self.saved.len ..];
                @memcpy(self.saved, words);
                for (targets) |t| {
                    self.plan.is(self.state, subject, t.value);
                    self.edge(t.block);
                    @memcpy(words, self.saved);
                }
                if (v.otherwise) |target| {
                    for (targets) |t| self.plan.not(self.state, subject, t.value);
                    self.edge(target);
                }
            },
            .call => |v| {
                self.owe(self.plan.give(self.state, v.callee, v.args));
                try self.operand(v.callee);
                try self.operands(v.args);
                self.unwind(v.unwind);
                if (v.target) |target| {
                    self.write(v.dest);
                    self.owe(self.plan.returned(self.state, v.callee, v.dest));
                    self.edge(target);
                }
            },
            .tail_call => |v| {
                try self.operand(v.callee);
                self.owe(self.plan.give(self.state, v.callee, v.args));
                try self.operands(v.args);
                self.owe(self.plan.exit(self.state));
            },
            .drop => |v| {
                // Before elaboration a drop of an uninitialized place is conditional.
                const owed = self.plan.discard(self.state, v.place);
                if (v.with) |with| if (owed != null) switch (with) {
                    .ambiguous => self.owe(.linear_context),
                    .call => |c| {
                        self.plan.reached[@backingInt(id)] = true;
                        if (self.divided(v.place) and self.fault == null) self.fault = .{ .origin = self.origin, .code = .moved };
                        self.read(c.context);
                    },
                } else {} else self.owe(owed);
                try self.consume(v.place);
                self.unwind(v.unwind);
                self.edge(v.target);
            },
            .assert => |v| {
                try self.operand(v.cond);
                self.edge(v.target);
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
                    .overflow, .overflow_neg, .div_by_zero, .rem_by_zero, .null_pointer, .resumed_after_return, .resumed_after_panic, .resumed_after_drop => {},
                }
                self.unwind(v.unwind);
            },
            .false_edge => |v| {
                self.edge(v.real);
                self.edge(v.imaginary);
            },
            .false_unwind => |v| {
                self.edge(v.real);
                self.unwind(v.unwind);
            },
            .yield => |v| {
                try self.operand(v.value);
                self.owe(self.plan.suspended(self.state));
                if (v.on_drop) |target| self.abandon(target);
                self.write(v.resume_arg);
                self.edge(v.resume_at);
            },
            .asm_ => return error.AsmInitialization,
        }
    }
};

pub fn check(a: std.mem.Allocator, b: *const g.Body, plan: Plan) !?Fault {
    const n = b.blocks.len;
    var paths: Paths = .{};
    defer paths.ids.deinit(a);
    defer a.free(paths.nodes);
    if (b.projections.len != 0) {
        for (b.statements) |stmt| try paths.collect(a, b, stmt);
        for (b.blocks) |*block| try paths.collect(a, b, block.terminator);
        for (b.operands) |op| try paths.collect(a, b, op);
        if (paths.ids.count() != 0) {
            paths.nodes = try a.alloc(Path, b.locals.len + paths.ids.count());
            @memset(paths.nodes, .{});
            var it = paths.ids.iterator();
            while (it.next()) |entry| paths.nodes[@backingInt(entry.value_ptr.*)].parent = entry.key_ptr.parent;
        }
    }
    const width = (std.math.divCeil(usize, b.locals.len + paths.ids.count(), 64) catch return error.OutOfMemory) + plan.width();
    const inputs = try a.alloc(Word, std.math.mul(usize, n, width) catch return error.OutOfMemory);
    defer a.free(inputs);
    @memset(inputs, .{});
    const status = try a.alloc(Status, n);
    defer a.free(status);
    @memset(status, .unseen);
    const state = try a.alloc(Word, width);
    defer a.free(state);
    const saved = try a.alloc(Word, plan.width());
    defer a.free(saved);
    @memset(state, .{ .unavailable = ~@as(u64, 0) });
    const queue = try a.alloc(g.Block, n);
    defer a.free(queue);
    var analysis: Analysis = .{
        .plan = plan,
        .body = b,
        .paths = paths,
        .inputs = inputs,
        .state = state,
        .saved = saved,
        .queue = queue,
        .status = status,
        .origin = b.blocks[0].origin,
    };

    for (0..b.args) |i| {
        const l: g.Local = @fromBackingInt(@intCast(i + 1));
        analysis.write(.of(l));
        if (!plan.consumes) plan.arrive(state, l);
    }
    analysis.edge(.entry);
    while (analysis.count != 0) {
        const id = queue[analysis.head];
        analysis.head += 1;
        if (analysis.head == n) analysis.head = 0;
        analysis.count -= 1;
        status[@backingInt(id)] = .visited;
        try analysis.transfer(id);
    }
    // An additional predecessor can change E0381 to E0382. Only revisit
    // rejected bodies, in stable block order, after all loops converge.
    if (analysis.fault == null) return null;
    analysis.reporting = true;
    analysis.fault = null;
    for (status, 0..) |s, i| {
        if (s == .unseen) continue;
        try analysis.transfer(@fromBackingInt(@as(u32, @intCast(i))));
        if (analysis.fault) |fault| return fault;
    }
    return null;
}

test "rust.flow initialization at joins and loop backedges across bitset words" {
    const t = std.testing;
    const origin: Origin = .{ .place = .{ .buffer = @fromBackingInt(0), .node = @fromBackingInt(0) }, .token = @fromBackingInt(0) };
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
    try t.expect((try check(t.allocator, &body, .{})).?.code == .uninitialized);
    blocks[0].terminator = .{ .goto = init };
    try t.expect(try check(t.allocator, &body, .{}) == null);
    blocks[1].terminator = .{ .goto = init };
    try t.expect((try check(t.allocator, &body, .{})).?.code == .immutable);
}

test "rust.flow nested field moves keep siblings available and reinitialize across edges" {
    const t = std.testing;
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
        .statement_origins = &.{ origin, origin, origin, origin },
        .targets = &.{},
        .operands = &.{},
        .projections = &.{ first, first, first, .{ .field = .{ .index = 1, .ty = .bool } } },
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    try t.expect(try check(t.allocator, &body, .{}) == null);
    for ([_]g.Place{ field, parent, .of(arg) }) |partial| {
        stmts[1].fake_read.place = partial;
        try t.expect((try check(t.allocator, &body, .{})).?.code == .moved);
    }
    stmts[1].fake_read.place = sibling;
    stmts[2].assign.place = sibling;
    try t.expect((try check(t.allocator, &body, .{})).?.code == .moved);
    stmts[2].assign.place = parent;
    try t.expect(try check(t.allocator, &body, .{}) == null);
}
