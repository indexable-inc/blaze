//! Forward may-analysis. Unavailable, moved and assigned-since-storage-live
//! are independent: a moved immutable binding still cannot be assigned twice.
const std = @import("std");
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

const Analysis = struct {
    body: *const g.Body,
    inputs: []Word,
    state: []Word,
    status: []Status,
    queue: []g.Block,
    head: usize = 0,
    tail: usize = 0,
    count: usize = 0,
    origin: Origin,
    fault: ?Fault = null,
    reporting: bool = false,

    fn input(self: *Analysis, block: g.Block) []Word {
        const n = self.state.len;
        return self.inputs[@as(usize, @backingInt(block)) * n ..][0..n];
    }

    fn edge(self: *Analysis, target: g.Block) void {
        if (self.reporting) return;
        const status = &self.status[@backingInt(target)];
        var changed = status.* == .unseen;
        for (self.input(target), self.state) |*dest, src| {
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

    fn readLocal(self: *Analysis, local: g.Local) void {
        const w = self.word(local);
        const mask = bit(local);
        if (w.unavailable & mask == 0 or self.fault != null) return;
        self.fault = .{
            .origin = self.origin,
            .code = if (w.moved & mask != 0) .moved else .uninitialized,
        };
    }

    fn read(self: *Analysis, place: g.Place) void {
        self.readLocal(place.local);
        for (self.body.projection(place)) |step| {
            if (step == .index) self.readLocal(step.index);
        }
    }

    fn kill(self: *Analysis, local: g.Local) void {
        const w = self.word(local);
        const mask = bit(local);
        w.unavailable |= mask;
        w.assigned &= ~mask;
        w.moved &= ~mask;
    }

    fn consume(self: *Analysis, place: g.Place) !void {
        if (place.path.len != 0) return error.PartialMove;
        const w = self.word(place.local);
        const mask = bit(place.local);
        w.unavailable |= mask;
        w.moved |= mask;
    }

    fn write(self: *Analysis, place: g.Place) void {
        const local = place.local;
        const w = self.word(local);
        const mask = bit(local);
        if (place.path.len != 0) {
            self.read(place);
            // Mutability behind a dereference belongs to the reference.
            for (self.body.projection(place)) |step| {
                if (step == .deref) return;
            }
        }
        if (w.assigned & mask != 0 and !self.body.locals[@backingInt(local)].mutable and self.fault == null) {
            self.fault = .{ .origin = self.origin, .code = .immutable };
        }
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
            .discriminant => |p| self.read(p),
            .aggregate => |v| try self.operands(v.fields),
            .thread_local, .size_of, .align_of, .runtime_check => {},
        }
    }

    fn statement(self: *Analysis, stmt: g.Statement) !void {
        switch (stmt) {
            .storage_live, .storage_dead => |local| self.kill(local),
            .assign => |v| {
                try self.rvalue(v.value);
                self.write(v.place);
            },
            .set_discriminant => return error.VariantInitialization,
            .fake_read => |v| self.read(v.place),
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
        const block = &self.body.blocks[@backingInt(id)];
        const r = block.statements;
        for (self.body.statements[r.start..][0..r.len], self.body.statement_origins[r.start..][0..r.len]) |stmt, origin| {
            self.origin = origin;
            try self.statement(stmt);
        }
        self.origin = block.origin;
        switch (block.terminator) {
            .goto => |target| self.edge(target),
            .return_ => self.readLocal(.ret),
            .unwind_resume, .unwind_terminate, .unreachable_ => {},
            .switch_int => |v| {
                try self.operand(v.value);
                for (self.body.targets[v.targets.start..][0..v.targets.len]) |t| self.edge(t.block);
                if (v.otherwise) |target| self.edge(target);
            },
            .call => |v| {
                try self.operand(v.callee);
                try self.operands(v.args);
                self.unwind(v.unwind);
                if (v.target) |target| {
                    self.write(v.dest);
                    self.edge(target);
                }
            },
            .tail_call => |v| {
                try self.operand(v.callee);
                try self.operands(v.args);
            },
            .drop => |v| {
                // Before elaboration a drop of an uninitialized place is conditional.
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
                if (v.on_drop) |target| self.edge(target);
                self.write(v.resume_arg);
                self.edge(v.resume_at);
            },
            .asm_ => return error.AsmInitialization,
        }
    }
};

pub fn check(a: std.mem.Allocator, b: *const g.Body) !?Fault {
    const n = b.blocks.len;
    const width = std.math.divCeil(usize, b.locals.len, 64) catch return error.OutOfMemory;
    const inputs = try a.alloc(Word, std.math.mul(usize, n, width) catch return error.OutOfMemory);
    defer a.free(inputs);
    @memset(inputs, .{});
    const status = try a.alloc(Status, n);
    defer a.free(status);
    @memset(status, .unseen);
    const state = try a.alloc(Word, width);
    defer a.free(state);
    @memset(state, .{ .unavailable = ~@as(u64, 0) });
    const queue = try a.alloc(g.Block, n);
    defer a.free(queue);
    var analysis: Analysis = .{
        .body = b,
        .inputs = inputs,
        .state = state,
        .queue = queue,
        .status = status,
        .origin = b.blocks[0].origin,
    };

    for (0..b.args) |i| analysis.write(.of(@fromBackingInt(@as(u32, @intCast(i + 1)))));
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
    try t.expect((try check(t.allocator, &body)).?.code == .uninitialized);
    blocks[0].terminator = .{ .goto = init };
    try t.expect(try check(t.allocator, &body) == null);
    blocks[1].terminator = .{ .goto = init };
    try t.expect((try check(t.allocator, &body)).?.code == .immutable);
}
