const std = @import("std");
const m = @import("model.zig");
const a = @import("ansi.zig");
const Pen = a.Pen;
const Writer = std.Io.Writer;
const Error = Writer.Error;
const width = a.utf8DisplayWidth;

pub fn render(r: m.Report, o: m.RenderOptions, writer: *Writer) Error!void {
    var buf: [512]u8 = undefined;
    var lines = Lines{ .sink = writer, .writer = .{ .buffer = &buf, .vtable = &.{ .drain = Lines.drain } } };
    const plain = !o.color and !o.unicode;
    const w = if (plain) &lines.writer else writer;
    const p = Pen{ .writer = w, .caps = .{
        .color = if (!o.color) .none else if (o.truecolor) .truecolor else .ansi256,
        .unicode = o.unicode,
        .width = o.width,
    } };
    try header(p, r.header);
    var metric_used: usize = 0;
    for (r.metrics, 0..) |metric, i| {
        const unit = metric.unit orelse "";
        const detail = metric.detail orelse "";
        const item_w = width(metric.label) + 1 + width(metric.value) + width(unit) +
            @as(usize, if (detail.len != 0) 2 + a.visibleInlineRichLen(detail, p.caps.color != .none) else 0);
        if (metric_used > 0 and metric_used + 3 + item_w > p.caps.width) {
            try w.writeByte('\n');
            metric_used = 0;
        } else if (i != 0) {
            try w.writeAll("   ");
            metric_used += 3;
        }
        try p.badge(metric.tone, metric.label);
        try w.writeByte(' ');
        try p.bold();
        try p.fg(a.Palette.ink);
        try w.writeAll(metric.value);
        try p.reset();
        if (metric.unit) |u| try w.writeAll(u);
        if (metric.detail) |text| try muted(p, text);
        metric_used += item_w;
    }
    if (r.metrics.len != 0) try w.writeByte('\n');
    if (o.show_phases and r.phases.len != 0) try phases(p, r.phases);
    for (r.diagnostics) |d| try diagnostic(p, d);
    for (r.fixes) |fix| try card(p, fix);
    for (r.hints) |h| {
        try w.writeByte('\n');
        try hintLine(p, h);
    }
    if (r.tests) |tests| try testResults(p, tests);
    if (r.climb_rows.len > 0) try climb(p, r.climb_rows);
    if (r.blockers.len > 0) try blockers(p, r.blockers);
    if (r.footer) |text| try prose(p, text);
    if (plain) try w.flush();
}

// Escape control bytes and non-ASCII source excerpts in the lines view.
const Lines = struct {
    sink: *Writer,
    writer: Writer,

    fn copy(self: *Lines, bytes: []const u8) Error!void {
        var start: usize = 0;
        for (bytes, 0..) |b, i| {
            if (b == '\n' or (b >= 32 and b < 127)) continue;
            try self.sink.writeAll(bytes[start..i]);
            try self.sink.print("\\x{x:0>2}", .{b});
            start = i + 1;
        }
        try self.sink.writeAll(bytes[start..]);
    }

    fn drain(w: *Writer, data: []const []const u8, splat: usize) Error!usize {
        const self: *Lines = @fieldParentPtr("writer", w);
        try self.copy(w.buffered());
        w.end = 0;
        for (data[0 .. data.len - 1]) |part| try self.copy(part);
        for (0..splat) |_| try self.copy(data[data.len - 1]);
        return Writer.countSplat(data, splat);
    }
};

fn prose(p: Pen, text: []const u8) Error!void {
    try p.inlineRich(text);
    try p.writer.writeByte('\n');
}

fn muted(p: Pen, text: []const u8) Error!void {
    try p.fg(a.Palette.slate);
    try p.writer.writeAll("  ");
    try p.inlineRich(text);
    try p.reset();
}

fn header(p: Pen, h: m.Header) Error!void {
    const w = p.writer;
    const mark = if (!p.caps.unicode) m.severityLabel(h.status) else switch (h.status) {
        .ok => "✓",
        .err => "✗",
        .warn => "◇",
        .hint => "◆",
        .info => "▸",
    };
    try p.badge(h.status, mark);
    try w.writeByte(' ');
    try p.bold();
    try p.fg(a.Palette.ink);
    try w.print("{s} {s}", .{ h.command, h.subject });
    try p.reset();
    if (h.total_ms) |ms| {
        var buf: [48]u8 = undefined;
        try p.rightAlignedTiming(width(mark) + width(h.command) + width(h.subject) + 2, m.formatDuration(ms, &buf));
    }
    try w.writeByte('\n');
    try p.inlineRich(h.summary);
    if (h.version_tag) |v| try muted(p, v);
    if (h.target_triple) |target| try muted(p, target);
    try w.writeByte('\n');
    if (p.caps.unicode) {
        try p.rule(p.caps.width);
        try w.writeByte('\n');
    }
}

fn phases(p: Pen, rows: []const m.PhaseBar) Error!void {
    const w = p.writer;
    if (p.caps.unicode) {
        try p.phaseBar(rows, p.caps.width);
        try w.writeByte('\n');
    }
    var used: usize = 0;
    for (rows) |row| {
        var buf: [48]u8 = undefined;
        const time = m.formatDuration(row.duration_ms, &buf);
        const n = width(row.name) + 1 + time.len;
        if (used > 0 and used + n + 2 > p.caps.width) {
            try w.writeByte('\n');
            used = 0;
        }
        if (used > 0) try w.writeAll("  ");
        try p.fg(a.phaseColor(row.kind));
        try w.writeAll(row.name);
        try p.reset();
        try w.print(" {s}", .{time});
        used += n + @as(usize, if (used > 0) 2 else 0);
    }
    try w.writeByte('\n');
}

fn diagnostic(p: Pen, d: m.Diagnostic) Error!void {
    const w = p.writer;
    try w.writeByte('\n');
    try p.badge(d.severity, m.severityLabel(d.severity));
    if (d.code) |code| try w.print(" [{s}]", .{code});
    try w.writeByte(' ');
    try p.bold();
    try p.fg(a.Palette.ink);
    try p.inlineRich(d.title);
    try p.reset();
    if (d.subject) |subject| try muted(p, subject);
    if (d.risk_badge) |risk| {
        if (d.risk_high) {
            try w.writeByte(' ');
            try p.badge(.err, risk);
        } else try muted(p, risk);
    }
    try w.writeByte('\n');
    if (d.detail) |detail| try prose(p, detail);
    const gutter = m.sharedMinGutter(d.snippets);
    for (d.snippets) |s| {
        try w.print("  {s}:{d}:{d}\n", .{ s.file, s.line, s.col });
        if (s.context_before) |text| try source(p, gutter, s.line -| 1, text);
        try source(p, gutter, s.line, s.source_line);
        try p.padSpaces(gutter);
        try rail(p);
        const offset = @min(s.col -| 1, s.source_line.len);
        try p.padSpaces(offset);
        try p.fg(if (s.is_primary) a.Palette.crimson else a.Palette.ice_cyan);
        try w.splatByteAll('^', @max(1, @min(s.span_len, s.source_line.len -| offset)));
        if (s.label) |label| {
            try w.writeByte(' ');
            try p.inlineRich(label);
        }
        try p.reset();
        try w.writeByte('\n');
        if (s.context_after) |text| try source(p, gutter, s.line +| 1, text);
    }
    if (d.folded_summary) |text| {
        try prose(p, text);
    } else if (d.folded_count > 0) {
        try p.fg(a.Palette.slate);
        try w.print("+ {d} related errors folded\n", .{d.folded_count});
        try p.reset();
    }
    if (d.fix) |fix| try card(p, fix);
}

fn rail(p: Pen) Error!void {
    try p.fg(a.Palette.dim_rail);
    try p.writer.writeAll(if (p.caps.unicode) " │ " else " | ");
    try p.reset();
}

fn source(p: Pen, gutter: usize, n: u32, text: []const u8) Error!void {
    try p.padSpaces(gutter -| m.digitCount(n));
    try p.writer.print("{d}", .{n});
    try rail(p);
    try p.writer.writeAll(text);
    try p.writer.writeByte('\n');
}

fn card(p: Pen, fix: m.FixBox) Error!void {
    const w = p.writer;
    const framed = p.caps.unicode and p.caps.width >= 5;
    try w.writeByte('\n');
    const f = Frame{ .p = p, .framed = framed };
    try f.row(.title, fix.title);
    if (fix.summary) |s| try f.row(.text, s);
    for (fix.options) |opt| {
        if (opt.title.len > 0) try f.row(.text, opt.title);
        try f.row(.command, opt.command);
        if (opt.explanation) |s| try f.row(.text, s);
    }
    if (framed) {
        try p.fg(a.Palette.box_border);
        try w.writeAll("╰");
        for (0..p.caps.width - 2) |_| try w.writeAll("─");
        try w.writeAll("╯");
        try p.reset();
        try w.writeByte('\n');
    }
}

const Frame = struct {
    p: Pen,
    framed: bool,
    const Kind = enum { title, text, command };

    fn row(self: Frame, kind: Kind, text: []const u8) Error!void {
        const p = self.p;
        const w = p.writer;
        if (!self.framed) {
            try w.writeAll(switch (kind) {
                .title => "fix: ",
                .text => "",
                .command => "$ ",
            });
            if (kind == .command) {
                try w.writeAll(text);
                try w.writeByte('\n');
            } else try prose(p, text);
            return;
        }
        var rest = text;
        var first = true;
        while (true) {
            const top = kind == .title and first;
            const show_title_tag = top and p.caps.width >= 13;
            const show_cmd_prompt = kind == .command and p.caps.width >= 8;
            const border_prefix: []const u8 = if (top)
                (if (show_title_tag) "╭─ " else "╭─")
            else if (show_cmd_prompt and !first)
                "│    "
            else if (p.caps.width >= 6)
                "│  "
            else
                "│ ";
            try p.fg(a.Palette.box_border);
            try w.writeAll(border_prefix);
            try p.reset();
            var prefix_width = width(border_prefix);
            if (show_title_tag) {
                try p.bold();
                try p.fg(a.Palette.indigo);
                try w.writeAll("◆ fix: ");
                try p.reset();
                prefix_width += width("◆ fix: ");
            } else if (show_cmd_prompt and first) {
                try p.fg(a.Palette.slate);
                try w.writeAll("$ ");
                try p.reset();
                prefix_width += 2;
            }
            const room = p.caps.width - prefix_width - 1;
            var used: usize = 0;
            var end: usize = 0;
            var space: usize = 0;
            while (end < rest.len and rest[end] != '\n') {
                const size = std.unicode.utf8ByteSequenceLength(rest[end]) catch 1;
                const n = if (size <= rest.len - end and std.unicode.utf8ValidateSlice(rest[end..][0..size])) size else 1;
                const cells = if (rest[end] == 96 and p.caps.color != .none) 0 else width(rest[end..][0..n]);
                if (used + cells > room) break;
                if (rest[end] == ' ') space = end;
                used += cells;
                end += n;
            }
            if (end < rest.len and rest[end] != '\n' and rest[end] != ' ' and space > 0) end = space;
            const part = rest[0..end];
            if (kind == .command) {
                try p.bold();
                try p.fg(a.Palette.ice_cyan);
            } else if (kind == .title) {
                try p.bold();
                try p.fg(a.Palette.periwinkle);
            }
            try p.inlineRich(part);
            try p.reset();
            const pad = room -| a.visibleInlineRichLen(part, p.caps.color != .none);
            if (top) {
                try p.fg(a.Palette.box_border);
                if (pad > 0) {
                    try w.writeByte(' ');
                    for (1..pad) |_| try w.writeAll("─");
                }
                try w.writeAll("╮");
                try p.reset();
            } else {
                try p.padSpaces(pad);
                try p.fg(a.Palette.box_border);
                try w.writeAll("│");
                try p.reset();
            }
            try w.writeByte('\n');
            if (end == rest.len) break;
            rest = rest[end..];
            if (rest[0] == ' ' or rest[0] == '\n') rest = rest[1..];
            first = false;
        }
    }
};

fn testResults(p: Pen, t: m.TestSummary) Error!void {
    const w = p.writer;
    var buf: [48]u8 = undefined;
    try w.writeByte('\n');
    try p.badge(if (t.failed > 0 or t.timed_out > 0) .err else .ok, "Tests");
    try w.print("  {d} passed  {d} failed  {d} ignored  {d} timed out  {s}\n", .{
        t.passed, t.failed, t.ignored, t.timed_out, m.formatDuration(t.total_ms, &buf),
    });
    for (t.cases) |case| {
        if (case.status == .pass and !t.show_passing) continue;
        try p.badge(switch (case.status) {
            .pass => .ok,
            .fail => .err,
            .timeout => .warn,
            .ignored => .info,
        }, m.testStatusLabel(case.status));
        try w.print("  {s}  {s}\n", .{ case.name, m.formatDuration(case.duration_ms, &buf) });
        if (case.detail) |text| try prose(p, text);
    }
}

fn climb(p: Pen, rows: []const m.ClimbRow) Error!void {
    const w = p.writer;
    var name_width: usize = 5;
    for (rows) |r| name_width = @max(name_width, width(r.name));
    try w.writeAll("\nDEPTH  STATUS   CRATE");
    try p.padSpaces(name_width - 5);
    try w.writeAll("  VERSION    ELAPSED   PASS/FAIL  DIFF\n");
    for (rows) |r| {
        var buf: [48]u8 = undefined;
        try w.print("{d:>5}  ", .{r.depth});
        try p.fg(a.climbColor(r.status));
        try p.bold();
        try w.print("{s:<9}", .{m.climbStatusLabel(r.status)});
        try p.reset();
        try w.writeAll(r.name);
        try p.padSpaces(name_width - width(r.name));
        try w.print("  {s:<9} {s:>8}  {d:>5}/{d:<4}  {s}\n", .{
            r.version, m.formatDuration(r.elapsed_ms, &buf), r.passed_tests, r.failed_tests, r.diff_status,
        });
    }
}

fn blockers(p: Pen, rows: []const m.BlockerRow) Error!void {
    const w = p.writer;
    try w.writeByte('\n');
    try p.badge(.warn, "    EV");
    try w.writeAll("   HITS  EXCL  AFFECTED  MODULE / CLASS / SYMBOL\n");
    for (rows) |r| {
        try p.fg(a.Palette.pale_violet);
        try w.print("{d:>6}", .{r.bellman_ev});
        try p.reset();
        try w.print("  {d:>5}  {d:>4}  {d:>8}  {s}  {s}  ", .{
            r.hits, r.exclusive_crates, r.affected_crates, r.module_path, r.error_class,
        });
        try p.code(r.symbol);
        try w.writeByte('\n');
    }
}

test "lines projection escapes raw source bytes even across buffer drains" {
    var out = Writer.Allocating.init(std.testing.allocator);
    defer out.deinit();
    try render(.{
        .header = .{
            .command = "check",
            .subject = "sample",
            .status = .info,
            .summary = "ok",
        },
        .footer = (@as([1024]u8, @splat(122)) ++ "\x1b│"),
    }, .{ .unicode = false, .color = false }, &out.writer);
    try std.testing.expect(std.mem.endsWith(u8, out.written(), "z\\x1b\\xe2\\x94\\x82\n"));
}

pub fn renderHint(h: m.Hint, format: m.Format, writer: *Writer) Error!void {
    switch (format) {
        .tty => try hintLine(.{ .writer = writer, .caps = a.Caps.rich(88) }, h),
        .plain => {
            var buf: [512]u8 = undefined;
            var lines = Lines{ .sink = writer, .writer = .{ .buffer = &buf, .vtable = &.{ .drain = Lines.drain } } };
            try hintLine(.{ .writer = &lines.writer, .caps = a.Caps.plain(88) }, h);
            try lines.writer.flush();
        },
        .html, .agent, .json => {},
    }
}

fn hintLine(p: Pen, h: m.Hint) Error!void {
    const w = p.writer;
    if (p.caps.unicode) {
        try p.bold();
        try p.fg(a.Palette.indigo);
        try p.bg(a.Palette.indigo_pill);
        if (p.caps.color != .none) try w.writeByte(' ');
        try w.print("◆ {s}", .{h.label});
        if (p.caps.color != .none) try w.writeByte(' ');
        try p.reset();
    } else {
        try p.badge(.hint, h.label);
    }
    try w.writeByte(' ');
    try p.inlineRich(h.text);
    if (h.command) |cmd| {
        if (std.mem.find(u8, h.text, cmd) == null) {
            try w.writeByte(' ');
            try p.code(cmd);
        }
    }
    if (h.metric) |metric| try muted(p, metric);
    try w.writeByte('\n');
}
