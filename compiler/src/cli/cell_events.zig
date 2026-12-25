//! A request arena owns the events until all readers have consumed them.
const std = @import("std");
const e = @import("../project/events.zig");
const live = @import("../project/live_session.zig");
const check = @import("../rust/check.zig");
const behavior = @import("behavior.zig");
const assert = std.debug.assert;
const A = std.mem.Allocator;
const S = []const u8;

pub const Clock = struct {
    cells: u32 = 0,
    seq: u64 = 0,

    pub fn next(self: *Clock, cell: u32, what: e.What) !e.Event {
        self.seq = try std.math.add(u64, self.seq, 1);
        return .{ .cell = cell, .seq = self.seq, .what = what };
    }
};

/// Takes each event of a cell that still runs.
pub const Publisher = struct {
    context: *anyopaque,
    send: *const fn (*anyopaque, *const Batch, e.Event) anyerror!void,
};

/// Hands on what a cell prints when it is printed. Whoever stops the cell has it by then.
pub const Listener = struct {
    clock: *Clock,
    batch: *Batch,
    publisher: Publisher,
    at: [2]u64 = .{ 0, 0 },

    pub fn output(raw: *anyopaque, stream: e.Stream, bytes: S) !void {
        const l: *Listener = @ptrCast(@alignCast(raw));
        assert(bytes.len != 0);
        // A repair took place before any output, including output from a
        // trial that later crashed. Drain those pending events first.
        for (l.batch.parts.items) |part| try l.send(part);
        l.batch.parts.clearRetainingCapacity();
        const at = &l.at[@backingInt(stream)];
        try l.send(.{ .Output = .{ .stream = stream, .bytes = bytes, .at = at.* } });
        at.* += bytes.len;
    }

    fn send(l: *Listener, what: e.What) !void {
        try l.publisher.send(l.publisher.context, l.batch, try l.clock.next(l.batch.id, what));
    }
};

pub const Batch = struct {
    a: A,
    id: u32,
    /// The repairs of this cell, and whether an answer shows them.
    did: []const behavior.Did = &.{},
    say: bool = true,
    parts: std.ArrayList(e.What) = .empty,
    ending: e.Ending = .Done,
    audit_replay: bool = false,

    pub fn beforeRun(b: *Batch, ready: live.Ready) !void {
        const audit = ready.replay_audit orelse return;
        const message = try audit.warning(b.a) orelse return;
        try b.add(.{ .Problem = .{
            .level = .Warning,
            .code = "ReplayCoverage",
            .at = place(b.id, "", 0, 0),
            .message = message,
        } });
    }

    pub fn add(b: *Batch, what: e.What) !void {
        try b.parts.append(b.a, what);
    }

    pub fn finish(b: *Batch, clock: *Clock, micros: u64) ![]const e.Event {
        try b.add(.{ .Ended = .{ .how = b.ending, .micros = micros } });
        const events = try b.a.alloc(e.Event, b.parts.items.len);
        for (events, b.parts.items) |*dest, what| dest.* = try clock.next(b.id, what);
        return events;
    }

    pub fn problem(b: *Batch, message: S) !void {
        try b.add(.{ .Problem = .{ .at = place(b.id, "", 0, 0), .message = message } });
    }

    pub fn failure(b: *Batch, err: anyerror) !void {
        if (err == error.CellCancelled) {
            b.ending = .{ .Stopped = .{ .limit = .Asked } };
            return;
        }
        try b.problem(@errorName(err));
        b.ending = .Refused;
    }

    pub fn value(b: *Batch, ty: S, sample: e.Sample) !void {
        try b.add(.{ .Value = .{
            .name = try std.fmt.allocPrint(b.a, "r{d}", .{b.id}),
            .ty = try b.a.dupe(u8, ty),
            .sample = sample,
        } });
    }

    pub fn callValue(b: *Batch, report: S) !void {
        const end = std.mem.findScalar(u8, report, 0) orelse return error.InvalidSessionData;
        if (end == 0 or !std.unicode.utf8ValidateSlice(report[0..end])) return error.InvalidSessionData;
        try b.value(report[0..end], try e.sample(b.a, report[end + 1 ..]));
    }

    pub fn output(b: *Batch, stream: e.Stream, bytes: S) !void {
        var at: usize = 0;
        while (at < bytes.len) {
            const end = @min(at + 16384, bytes.len);
            try b.add(.{ .Output = .{ .stream = stream, .at = at, .bytes = try b.a.dupe(u8, bytes[at..end]) } });
            at = end;
        }
    }

    pub fn reply(b: *Batch, r: @import("../project/live_wire.zig").Reply, ty: S, probe: bool) !void {
        try b.output(.Out, r.output);
        try b.output(.Err, r.stderr);
        const payload = if (r.shown.len == 0)
            ""
        else
            try @import("effects.zig").decode(b.a, try b.a.dupe(u8, r.shown), &b.parts);
        if (r.exit_status) |status| {
            try b.add(.{ .Problem = .{
                .code = "ProcessExit",
                .message = try std.fmt.allocPrint(b.a, "exit status {d}", .{status}),
                .at = place(b.id, "", 0, 0),
            } });
        }
        b.ending = switch (r.status) {
            .ok => .Done,
            .panic_cell => if (probe and r.code == 3)
                .Done
            else if (r.code == 2)
                .{ .Failed = .{ .ty = "Error", .message = payload } }
            else
                .{ .Panicked = .{ .message = payload } },
            .cpu => .{ .Stopped = .{ .limit = .Time } },
            .memory => .{ .Stopped = .{ .limit = .Memory } },
            .cancelled => .{ .Stopped = .{ .limit = .Asked } },
            .output_limit => .{ .Stopped = .{ .limit = .Output } },
            .crash => .{ .Crashed = .{ .signal = r.signal } },
            .piece, .prepared, .empty, .module, .slots, .threads, .system, .broken_frame => .{ .Failed = .{
                .ty = "Host",
                .message = @tagName(r.status),
            } },
        };
        if (b.ending == .Done and payload.len != 0) {
            const sample = try e.sample(b.a, payload);
            const name = if (std.mem.find(u8, ty, "::") == null)
                ty
            else if (sample == .Record)
                sample.Record.name
            else
                @tagName(sample);
            try b.value(name, sample);
        }
    }

    pub fn edited(b: *Batch, did: []const behavior.Did) !void {
        b.did = did;
        for (did) |action| {
            for (action.changes) |change| {
                try b.add(.{ .Edited = .{
                    .behavior = action.name,
                    .edit = .{
                        .at = .{
                            .source = .{ .Cell = b.id },
                            .start = change.start,
                            .end = change.end,
                            .line = change.line,
                        },
                        .new = change.new,
                    },
                } });
            }
        }
    }

    fn fix(b: *Batch, f: check.Fix, edits: []const check.Edit) !e.Fix {
        const out = try b.a.alloc(e.Edit, edits.len);
        for (out, edits) |*dest, edit| {
            dest.* = .{ .at = place(b.id, edit.original, edit.start, edit.end), .new = edit.text };
        }
        return .{ .edits = out, .says = f.name, .adds = f.adds, .leaves = f.leaves };
    }

    pub fn diagnostics(b: *Batch, rows: []const @import("../project/rows.zig").Row) !void {
        b.ending = .Refused;
        for (rows) |row| {
            var fixes: std.ArrayList(e.Fix) = .empty;
            for (row.fixes) |f| {
                if (f.outcome != .checks and f.outcome != .then) continue;
                const edits = try b.a.alloc(e.Edit, f.edits.len);
                for (edits, f.edits) |*dest, edit| {
                    var at = place(b.id, edit.original, edit.start, edit.end);
                    at.source = .{ .File = edit.file };
                    dest.* = .{ .at = at, .new = edit.text };
                }
                try fixes.append(b.a, .{ .edits = edits, .says = f.name, .adds = f.adds, .leaves = f.leaves });
            }
            try b.add(.{ .Problem = .{
                .at = .{ .source = .{ .File = row.file }, .line = @intCast(row.line), .start = 0, .end = 0 },
                .message = row.message,
                .code = row.code,
                .fixes = fixes.items,
            } });
        }
    }

    pub fn refused(
        b: *Batch,
        compiler: *const live.Session,
        faults: []const live.Fault,
        plan: behavior.Plan,
        rows: []const @import("../project/rows.zig").Row,
    ) !void {
        b.ending = .Refused;
        try b.edited(plan.did.items);
        for (faults, 0..) |fault, i| {
            if (fault.generated) |at| {
                try b.add(.{ .Problem = .{
                    .message = try b.a.dupe(u8, fault.message),
                    .at = .{
                        .source = .{ .File = try b.a.dupe(u8, at.file) },
                        .line = @intCast(at.line),
                        .start = 0,
                        .end = 0,
                    },
                } });
                continue;
            }
            const start = fault.offset orelse 0;
            var p: e.Problem = .{
                .message = try b.a.dupe(u8, fault.message),
                .code = if (fault.code) |code| try b.a.dupe(u8, code) else null,
                .at = b.location(compiler, plan.body, fault.cell, start, fault.end orelse start),
            };
            if (fault.related) |other| {
                const offset = fault.related_offset orelse 0;
                const notes = try b.a.alloc(e.Note, if (fault.earlier != null) 2 else 1);
                notes[0] = .{ .at = b.location(compiler, plan.body, other, offset, offset), .text = "related" };
                if (fault.earlier) |prev| {
                    notes[1] = .{
                        .at = b.location(compiler, plan.body, prev.cell, prev.offset, prev.offset),
                        .text = "earlier site",
                    };
                }
                p.also = notes;
            }
            if (i < rows.len) {
                var fixes: std.ArrayList(e.Fix) = .empty;
                for (rows[i].fixes) |f| {
                    if (f.outcome != .checks and f.outcome != .then) continue;
                    const edits = try plan.local(f) orelse continue;
                    try fixes.append(b.a, try b.fix(f, edits));
                }
                p.fixes = fixes.items;
            }
            try b.add(.{ .Problem = p });
        }
        if (plan.offered.len != 0) {
            const options = try b.a.alloc(e.Fix, plan.offered.len);
            for (options, plan.offered) |*dest, f| dest.* = try b.fix(f, f.edits);
            try b.add(.{ .Choice = .{
                .behavior = if (options.len == 1) @tagName(plan.offered[0].producer) else "fix",
                .options = options,
            } });
        }
    }

    fn location(b: Batch, compiler: *const live.Session, body: S, index: u32, start: u32, end: u32) e.Place {
        if (index > compiler.count()) return place(b.id, body, start, end);
        return place(compiler.number(index), compiler.cellSource(index), start, end);
    }
};

fn place(id: u32, source: S, start: usize, end: usize) e.Place {
    const from = @min(start, source.len);
    return .{
        .source = .{ .Cell = id },
        .start = @intCast(from),
        .end = @intCast(@max(from, @min(source.len, end))),
        .line = @intCast(1 + std.mem.countScalar(u8, source[0..from], '\n')),
    };
}

test "a session warns about missing replay evidence before output" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var batch: Batch = .{ .a = arena.allocator(), .id = 1 };
    var ready: live.Ready = .{
        .layout = undefined,
        .path = "",
        .new_slots = &.{},
        .bindings = &.{},
        .shown = null,
        .type_name = null,
        .size = null,
    };
    try batch.beforeRun(ready);
    ready.replay_audit = .{};
    try batch.beforeRun(ready);
    try t.expectEqual(0, batch.parts.items.len);
    ready.replay_audit = .{ .unknown = true };
    try batch.beforeRun(ready);
    try batch.output(.Out, "ok");
    try t.expectEqual(e.Level.Warning, batch.parts.items[0].Problem.level);
    try t.expectEqualStrings("ReplayCoverage", batch.parts.items[0].Problem.code.?);
    try t.expectEqualStrings("ok", batch.parts.items[1].Output.bytes);
}

test "session crash preserves partial lines, raw bytes and independent offsets" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var b: Batch = .{ .a = arena.allocator(), .id = 4 };
    const raw = &(@as([16383]u8, @splat('x')) ++ "é".*);
    try b.reply(.{ .status = .crash, .signal = 9, .output = raw, .stderr = "did: PermissionDenied" }, "", false);
    var clock: Clock = .{};
    const events = try b.finish(&clock, 0);
    try t.expectEqual(4, events.len);
    try t.expectEqualStrings(raw[0..16384], events[0].what.Output.bytes);
    try t.expectEqual(16384, events[1].what.Output.at);
    try t.expectEqualStrings("\xa9", events[1].what.Output.bytes);
    try t.expectEqual(0, events[2].what.Output.at);
    try t.expectEqual(e.Stream.Err, events[2].what.Output.stream);
    try t.expectEqual(9, events[3].what.Ended.how.Crashed.signal.?);
}

test "call stdout cannot become a value" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var batch: Batch = .{ .a = arena.allocator(), .id = 7 };
    try batch.output(.Out, "u32\x00{\"Number\":\"0\"}\n");
    try batch.callValue("u32\x00{\"Number\":\"42\"}\n");
    try t.expect(batch.parts.items[0] == .Output);
    try t.expectEqualStrings("42", batch.parts.items[1].Value.sample.Number);
    try t.expectError(error.InvalidSessionData, batch.callValue("unframed"));
}
