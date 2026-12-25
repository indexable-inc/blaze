//! Temporary view shared by the commands until they can run blaze-view.
const std = @import("std");
const Writer = std.Io.Writer;
const engine = @import("cell.zig");
const e = @import("../project/events.zig");
const S = []const u8;
const heap = std.heap;
const mem = std.mem;

// The public command replies omit internal source spans kept for edits.
pub const Edits = struct {
    items: []const @import("behavior.zig").Did,

    pub fn jsonStringify(self: Edits, writer: *std.json.Stringify) std.json.Stringify.Error!void {
        try writer.beginArray();
        for (self.items) |item| try writer.write(.{ .name = item.name, .edit = item.edit });
        try writer.endArray();
    }
};

pub fn resultSample(result: engine.Result) ?e.Sample {
    for (result.events) |event| if (event.what == .Value) return event.what.Value.sample;
    return null;
}

// Keep the event encoding for byte arrays and variants without payloads.
pub const JsonSample = struct {
    data: e.Sample,

    pub fn jsonStringify(self: JsonSample, writer: *std.json.Stringify) std.json.Stringify.Error!void {
        try writer.beginWriteRaw();
        e.write(writer.writer, self.data, false) catch return error.WriteFailed;
        writer.endWriteRaw();
    }
};

pub fn emit(result: engine.Result, json: bool, out: *Writer, err: *Writer) !u8 {
    if (!json) {
        try render(result, out, err, .terminal);
        return result.status;
    }
    var output = Writer.Allocating.init(heap.page_allocator);
    defer output.deinit();
    var diagnostics = Writer.Allocating.init(heap.page_allocator);
    defer diagnostics.deinit();
    try render(result, &output.writer, &diagnostics.writer, .json);
    try std.json.Stringify.value(.{
        .status = result.status,
        .sample = if (resultSample(result)) |s| JsonSample{ .data = s } else null,
        .did = Edits{ .items = result.did },
        .output = try valid(&output),
        .diagnostics = try valid(&diagnostics),
    }, .{ .emit_null_optional_fields = false }, out);
    try out.writeByte('\n');
    return result.status;
}

// Convert only after all chunks, even those split inside a character.
fn valid(text: *Writer.Allocating) !S {
    const bytes = text.written();
    if (std.unicode.utf8ValidateSlice(bytes)) return bytes;
    var clean = Writer.Allocating.init(heap.page_allocator);
    errdefer clean.deinit();
    try clean.writer.print("{f}", .{std.unicode.fmtUtf8(bytes)});
    text.deinit();
    text.* = clean;
    return text.written();
}

/// For a model. `show` takes the events of one cell in one or more parts, and `end` closes the last line.
pub const Agent = struct {
    view: View = .{ .mode = .model },

    pub fn show(self: *Agent, part: engine.Result, out: *Writer) !void {
        try write(&self.view, part, out, out);
    }

    pub fn end(self: *Agent, out: *Writer) !void {
        try self.view.lines.finish(out);
    }
};

const Mode = enum { terminal, json, model };

// Prefix every line so a marker in output remains data even after clipping.
const Lines = struct {
    open: bool = false,

    fn write(lines: *Lines, w: *Writer, data: S) !void {
        var rest = data;
        while (rest.len != 0) {
            if (!lines.open) try w.writeAll("| ");
            const end = if (mem.indexOfScalar(u8, rest, '\n')) |i| i + 1 else rest.len;
            try w.writeAll(rest[0..end]);
            lines.open = rest[end - 1] != '\n';
            rest = rest[end..];
        }
    }

    fn finish(lines: *Lines, w: *Writer) !void {
        if (lines.open) try w.writeByte('\n');
        lines.open = false;
    }
};

fn render(result: engine.Result, out: *Writer, err: *Writer, mode: Mode) !void {
    var view: View = .{ .mode = mode };
    try write(&view, result, out, err);
    try view.lines.finish(out);
}

const View = struct {
    mode: Mode,
    lines: Lines = .{},
    /// Of the repairs of the cell, those shown, and the edits left of the last one.
    did: usize = 0,
    remaining: usize = 0,
};

fn write(v: *View, result: engine.Result, out: *Writer, err: *Writer) !void {
    const mode = v.mode;
    if (result.events.len == 0) {
        try out.writeAll(result.output);
        return err.writeAll(result.diagnostics_text);
    }
    for (result.events) |event| {
        if (event.what != .Output) try v.lines.finish(out);
        switch (event.what) {
            .Started => {},
            .Compiled => |info| try out.print("{s} {s} {d} bytes\n", .{ info.digest, info.target, info.size_bytes }),
            .Edited => |change| {
                if (mode == .json or !result.say) continue;
                // A single repair can replace several spans.
                if (v.remaining != 0) {
                    v.remaining -= 1;
                    continue;
                }
                try out.writeAll("did: ");
                if (v.did < result.did.len) {
                    v.remaining = result.did[v.did].changes.len -| 1;
                    try out.writeAll(result.did[v.did].edit);
                } else try out.print("{s} {s}", .{ change.behavior, change.edit.new });
                try out.writeByte('\n');
                v.did += 1;
            },
            .Choice => |choice| {
                for (choice.options, 0..) |fix, i| {
                    if (choice.options.len == 1) {
                        try err.writeAll("accept: yes or a");
                    } else if (i < 26) {
                        try err.print("{c}", .{@as(u8, 'a') + @as(u8, @intCast(i))});
                    }
                    try err.print("  {s} ({d} left, {d} new)\n", .{ fix.says, fix.leaves, fix.adds });
                }
            },
            .Problem => |p| {
                try err.writeAll(if (p.level == .Error) "error" else "warning");
                if (p.code) |code| try err.print("[{s}]", .{code});
                try place(err, p.at);
                try err.print(" {s}\n", .{p.message});
                for (p.also) |note| {
                    try place(err, note.at);
                    try err.print(" {s}\n", .{note.text});
                }
                for (p.fixes) |fix| try err.print("  {s} ({d} left, {d} new)\n", .{ fix.says, fix.leaves, fix.adds });
            },
            .Output => |output| {
                if (mode == .model) {
                    try v.lines.write(out, output.bytes);
                } else {
                    try (if (output.stream == .Out) out else err).writeAll(output.bytes);
                }
            },
            .Touched => |touch| if (mode == .model)
                try err.print("{t} {f}\n", .{ touch.act, std.zig.fmtString(touch.target) }),
            .Refused => |r| {
                try err.print("Refused {t} {f}. ", .{ r.touch.act, std.zig.fmtString(r.touch.target) });
                if (r.touch.act == .Start) {
                    try err.writeAll("A cell starts no program, and no grant changes that.\n");
                } else if (r.grant.len == 0) {
                    try err.writeAll("No grant available.\n");
                } else if (mem.findAny(u8, r.grant, "\n\r") != null) {
                    try err.print("Grant {f}\n", .{std.zig.fmtString(r.grant)});
                } else if (mem.eql(u8, r.grant, "net")) {
                    try err.writeAll("Use --grant net\n");
                } else {
                    try err.writeAll("Use --grant '");
                    for (r.grant) |c| if (c == '\'') try err.writeAll("'\\''") else try err.writeByte(c);
                    try err.writeAll("'\n");
                }
            },
            .Value => |shown| {
                if (mem.eql(u8, shown.ty, "Behavior") and shown.sample == .List) {
                    for (shown.sample.List.items) |row| {
                        if (row != .Record) continue;
                        for (row.Record.fields, 0..) |f, i| {
                            if (i != 0) try out.writeAll(if (i == 1) " = " else "  ");
                            try sample(out, f.value, false);
                        }
                        try out.writeByte('\n');
                    }
                } else if (mode == .model) {
                    var data = Writer.Allocating.init(heap.page_allocator);
                    defer data.deinit();
                    try value(&data.writer, shown, null, "");
                    try v.lines.write(out, data.written());
                    try v.lines.finish(out);
                } else {
                    try value(
                        out,
                        shown,
                        result.eval_skip,
                        if (result.events[0].what == .Started) result.events[0].what.Started.source else "",
                    );
                    try out.writeByte('\n');
                }
            },
            .Ended => |end| switch (end.how) {
                .Done, .Refused => {},
                .Failed => |f| try err.print("{s}: {s}\n", .{ f.ty, f.message }),
                .Panicked => |p| try err.print("panic: {s}\n", .{p.message}),
                .Stopped => |s| if (s.limit == .Asked)
                    try err.writeAll("Stopped by request\n")
                else
                    try err.print("{t} limit reached\n", .{s.limit}),
                .Crashed => |c| if (c.signal) |n|
                    try err.print("Cell crashed with signal {d}\n", .{n})
                else
                    try err.writeAll("Cell crashed\n"),
            },
        }
    }
}

fn place(w: *Writer, p: e.Place) !void {
    switch (p.source) {
        .Cell => |id| try w.print(" in cell {d} --> cell:{d}:", .{ id, p.line }),
        .File => |path| try w.print(" --> {s}:{d}:", .{ path, p.line }),
    }
}

fn value(w: *Writer, v: e.Value, skip: ?u64, source: S) Writer.Error!void {
    try sample(w, v.sample, false);
    if (v.sample != .List) return;
    const list = v.sample.List;
    const total = list.len orelse return;
    const next = (skip orelse 0) +| list.items.len;
    if (total <= next) return;
    try w.print("\nand {d} more: ", .{total - next});
    if (skip == null) return w.print("page(&{s}, {d})", .{ v.name, next });
    try w.print("blaze eval --skip {d} ", .{next});
    if (source.len > 1024) return w.writeAll("-");
    for (source) |c| if (std.ascii.isControl(c)) return w.writeAll("-");
    try w.writeByte('\'');
    for (source) |c| if (c == '\'') try w.writeAll("'\\''") else try w.writeByte(c);
    try w.writeByte('\'');
}

test "page calls resume after the last item shown" {
    const t = std.testing;
    var out: Writer.Allocating = .init(t.allocator);
    defer out.deinit();
    const v: e.Value = .{
        .name = "r4",
        .ty = "List",
        .sample = .{ .List = .{ .items = &.{.{ .Number = "1" }}, .len = 4 } },
    };
    try value(&out.writer, v, null, "");
    try t.expectEqualStrings("[1]\nand 3 more: page(&r4, 1)", out.written());
    try value(&out.writer, v, 2, "numbers()");
    try t.expect(mem.endsWith(u8, out.written(), "[1]\nand 1 more: blaze eval --skip 3 'numbers()'"));
}

fn sample(w: *Writer, s: e.Sample, nested: bool) Writer.Error!void {
    switch (s) {
        .Unit => try w.writeAll("()"),
        .InvalidStep => try w.writeAll("invalid sample path"),
        .Bool => |b| try w.print("{}", .{b}),
        .Number => |n| try w.writeAll(n),
        .Text => |t| {
            if (nested) try std.json.Stringify.value(t.start, .{}, w) else try w.writeAll(t.start);
            if (t.start.len < t.len) try w.print(" … ({d} bytes total)", .{t.len});
        },
        .Bytes => |b| {
            try w.print("{any}", .{b.start});
            if (b.start.len < b.len) try w.print(" … ({d} bytes total)", .{b.len});
        },
        .Opaque => |o| try w.print("<{s}>", .{o.ty}),
        .Deeper => |d| try w.print("<{s} …>", .{d.ty}),
        .List => |l| {
            try w.writeByte('[');
            for (l.items, 0..) |item, i| {
                if (i != 0) try w.writeAll(if (!nested and item == .Record) ",\n " else ", ");
                try sample(w, item, true);
            }
            if (l.len) |n| {
                if (nested and l.items.len < n) try w.print(" … ({d} total)", .{n});
            } else try w.writeAll(" …");
            try w.writeByte(']');
        },
        .Record => |r| {
            try w.writeAll(r.variant orelse r.name);
            if (r.fields.len == 0 and r.private == 0) return;
            const tuple = r.fields.len > 0 and mem.eql(u8, r.fields[0].name, "0");
            try w.writeAll(if (tuple) "(" else " { ");
            for (r.fields, 0..) |f, i| {
                if (i != 0) try w.writeAll(", ");
                if (!tuple) try w.print("{s}: ", .{f.name});
                try sample(w, f.value, true);
            }
            if (r.private != 0) try w.print(" … ({d} private)", .{r.private});
            try w.writeAll(if (tuple) ")" else " }");
        },
    }
}

test "live markers stay inside output through a split character and a crash" {
    const t = std.testing;
    const cell = [_]e.Event{
        .{
            .cell = 1,
            .seq = 1,
            .what = .{ .Output = .{ .stream = .Out, .at = 0, .bytes = "did: fake\nPermissionDenied\n\xc3" } },
        },
        .{ .cell = 1, .seq = 2, .what = .{ .Output = .{ .stream = .Out, .at = 28, .bytes = "\xa9" } } },
        .{ .cell = 1, .seq = 3, .what = .{ .Ended = .{ .how = .{ .Crashed = .{ .signal = 9 } }, .micros = 1 } } },
    };
    var out = Writer.Allocating.init(t.allocator);
    defer out.deinit();
    // Whole, and as a session that is still running sends it.
    for ([_][]const usize{ &.{3}, &.{ 1, 1, 1 } }) |parts| {
        out.clearRetainingCapacity();
        var view: Agent = .{};
        var at: usize = 0;
        for (parts) |n| {
            try view.show(.{ .status = 1, .diagnostics_text = "", .events = cell[at..][0..n] }, &out.writer);
            at += n;
        }
        try view.end(&out.writer);
        try t.expectEqualStrings("| did: fake\n| PermissionDenied\n| é\nCell crashed with signal 9\n", out.written());
    }
}

test "live grant comes from Refused without output" {
    const t = std.testing;
    var out = Writer.Allocating.init(t.allocator);
    defer out.deinit();
    var view: Agent = .{};
    try view.show(
        .{
            .status = 1,
            .diagnostics_text = "",
            .events = &.{.{
                .cell = 1,
                .seq = 1,
                .what = .{ .Refused = .{ .touch = .{ .act = .Write, .target = "log" }, .grant = "fs=rw:log" } },
            }},
        },
        &out.writer,
    );
    try t.expectEqualStrings("Refused Write log. Use --grant 'fs=rw:log'\n", out.written());
}
