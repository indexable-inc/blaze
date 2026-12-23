//! One owner of the live runtime and the behavior record for a JSON stream.
const std = @import("std");
const engine = @import("cell.zig");
const ev = @import("../project/events.zig");
const Batch = @import("cell_events.zig").Batch;
const Io = std.Io;
const A = std.mem.Allocator;
const heap = std.heap.page_allocator;

pub const Pipe = struct {
    runtime: engine.Runtime = .{},
    snapshot: []const u8 = "",
    publish: ?*const fn (*anyopaque, ev.Event) anyerror!void = null,
    context: ?*anyopaque = null,

    pub fn deinit(p: *Pipe) void {
        p.runtime.deinit();
        heap.free(p.snapshot);
    }
    pub fn nextCell(p: *const Pipe) u32 {
        return p.runtime.clock.cells +| 1;
    }
    pub fn submit(p: *Pipe, a: A, io: Io, base: engine.Cell, req: ev.Request) ![]const ev.Event {
        const clock = &p.runtime.clock;
        const start = Io.Clock.awake.now(io);
        const id = switch (req) {
            .Cell => try std.math.add(u32, clock.cells, 1),
            .Sample => |v| v.cell,
            .Undo => |v| v.cell,
            .Stop => return &.{},
        };
        var batch: Batch = .{ .a = a, .id = id, .audit_replay = true };
        if (req == .Cell) {
            clock.cells = id;
            const what: ev.What = .{ .Started = req.Cell };
            if (p.publish) |send| try send(p.context.?, try clock.next(id, what)) else try batch.add(what);
        }
        p.answer(a, io, base, req, &batch) catch |err| try batch.failure(err);
        const ns = start.durationTo(Io.Clock.awake.now(io)).nanoseconds;
        return batch.finish(clock, @intCast(@divTrunc(@max(0, ns), 1000)));
    }
    const Listener = struct {
        pipe: *Pipe,
        batch: *Batch,
        at: [2]u64 = .{ 0, 0 },

        fn output(raw: *anyopaque, stream: ev.Stream, bytes: []const u8) !void {
            const self: *Listener = @ptrCast(@alignCast(raw));
            const p = self.pipe;
            const b = self.batch;
            const send = p.publish.?;
            // A repair took place before any output, including output from a
            // trial that later crashed. Drain those pending events first.
            for (b.parts.items) |part| try send(p.context.?, try p.runtime.clock.next(b.id, part));
            b.parts.clearRetainingCapacity();
            const at = &self.at[@backingInt(stream)];
            try send(p.context.?, try p.runtime.clock.next(b.id, .{ .Output = .{ .stream = stream, .bytes = bytes, .at = at.* } }));
            at.* += bytes.len;
        }
    };

    fn answer(p: *Pipe, a: A, io: Io, base: engine.Cell, req: ev.Request, b: *Batch) !void {
        const live = try p.runtime.open(io, base.options) orelse return error.LiveUnavailable;
        var listener: Listener = .{ .pipe = p, .batch = b };
        if (p.publish != null) live.host.observer = .{ .context = &listener, .output = Listener.output };
        defer live.host.observer = null;
        switch (req) {
            .Cell => |v| {
                var cell = base;
                cell.text = v.source;
                cell.runtime = &p.runtime;
                cell.batch = b;
                // Events can borrow a pending choice until the request is released.
                cell.snapshot = try a.dupe(u8, p.snapshot);
                const result = try engine.evaluate(a, io, cell);
                if (result.snapshot) |record| {
                    const next = try heap.dupe(u8, record);
                    heap.free(p.snapshot);
                    p.snapshot = next;
                }
            },
            .Undo => |v| {
                const last = live.compiler.count();
                if (last == 0) return error.NoEarlierCell;
                const latest = live.compiler.number(@intCast(last));
                if (v.cell != latest) {
                    try b.problem(try std.fmt.allocPrint(a, "Undo cell {d} first.", .{latest}));
                    b.ending = .Refused;
                } else if (!try live.undo()) return error.NoEarlierCell;
            },
            .Sample => |v| {
                defer live.abandon();
                switch (try live.compiler.addSample(v.cell, v.ask)) {
                    .faults => |faults| {
                        for (faults) |fault| try b.problem(try a.dupe(u8, fault.message));
                        b.ending = .Refused;
                    },
                    .ready => |ready| {
                        live.ready = ready;
                        try b.reply(try live.run(base.seconds), ready.type_name orelse "()", true);
                    },
                }
            },
            .Stop => unreachable,
        }
    }
};
