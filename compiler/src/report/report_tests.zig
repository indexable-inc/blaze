const std = @import("std");
const r = @import("mod.zig");
const t = std.testing;
const Buffer = std.Io.Writer.Allocating;
const formats = [_]r.Format{ .tty, .plain, .json, .agent, .html };

fn has(text: []const u8, word: []const u8) !void {
    if (std.mem.find(u8, text, word) == null) {
        std.debug.print("Missing {s}\n", .{word});
        return error.MissingText;
    }
}

fn absent(text: []const u8, word: []const u8) !void {
    if (std.mem.find(u8, text, word) != null) {
        std.debug.print("Unexpected {s}\n", .{word});
        return error.UnexpectedText;
    }
}

fn linesOnly(text: []const u8) !void {
    for ([_][]const u8{ "\x1b", "╭", "╰", "│", "─", "█", "╮", "╯" }) |mark| {
        try absent(text, mark);
    }
}

fn minimal() r.Report {
    return .{ .header = .{
        .command = "check",
        .subject = "example",
        .status = .ok,
        .summary = "Complete",
    } };
}

test "auto format precedence and explicit overrides across all environments" {
    for (0..16) |bits| {
        const tty = bits & 1 != 0;
        const no = bits & 2 != 0;
        const force = bits & 4 != 0;
        const ci = bits & 8 != 0;
        const rich = !no and (force or (tty and !ci));
        const want: r.Format = if (rich) .tty else .plain;
        try t.expectEqual(want, r.detectFormat(tty, no, force, ci, null));
        const caps = r.detectCaps(tty, no, force, ci, null);
        try t.expectEqual(rich, caps.unicode);
        try t.expectEqual(rich, caps.color != .none);
        for (formats) |flag| {
            try t.expectEqual(flag, r.parseFormat(@tagName(flag)).?);
            try t.expectEqual(flag, r.detectFormat(tty, no, force, ci, flag));
            try t.expectEqual(flag == .tty, r.detectCaps(tty, no, force, ci, flag).color != .none);
        }
        try t.expectEqual(@as(?r.Format, null), r.parseFormat("unknown"));
    }
}

test "narrow cards conserve columns even for long tokens" {
    var report = minimal();
    const cmd = "blaze check very-long-filename.rs";
    report.fixes = &.{.{
        .title = "Verify the replacement",
        .summary = "Check this change first.",
        .options = &.{.{ .title = "Check", .command = cmd }},
    }};
    for (0..36) |columns| {
        var out = Buffer.init(t.allocator);
        defer out.deinit();
        try r.renderWithOptions(report, .tty, .{
            .width = @intCast(columns),
            .color = false,
        }, &out.writer);
        if (columns < 5) {
            try absent(out.written(), "╭");
            try has(out.written(), cmd);
            continue;
        }
        var rows = std.mem.tokenizeScalar(u8, out.written(), '\n');
        var count: usize = 0;
        while (rows.next()) |row| {
            if (count == 0 and !std.mem.startsWith(u8, row, "╭")) continue;
            try t.expectEqual(columns, r.ansi.utf8DisplayWidth(row));
            count += 1;
            if (std.mem.endsWith(u8, row, "╯")) break;
        }
        try t.expect(count >= 5);
    }
}

test "multi-site diagnostics share source and underline rails" {
    var out = Buffer.init(t.allocator);
    defer out.deinit();
    try r.renderWithOptions(r.sampleRipgrepReport(), .tty, .{ .color = false }, &out.writer);
    const text = out.written();
    try has(text, "124 │ matches.take");
    try has(text, "  7 │ let limit");
    try has(text, "    │              ^^^^^");
    try has(text, "+ 3 related errors folded");
}

test "256 color inline styling handles an unfinished span" {
    var out = Buffer.init(t.allocator);
    defer out.deinit();
    const pen = r.Pen{ .writer = &out.writer, .caps = .ansi256(80) };
    const prose = "use `rg` or `find";
    try pen.inlineRich(prose);
    try absent(out.written(), "`");
    try has(out.written(), "find");
    try has(out.written(), "\x1b[1m");
    try t.expectEqual(14, r.ansi.visibleInlineRichLen(prose, true));
    try t.expectEqual(prose.len, r.ansi.visibleInlineRichLen(prose, false));
}

test "each projection contains the build and remedy" {
    const report = r.sampleRipgrepReport();
    for (formats) |format| {
        var out = Buffer.init(t.allocator);
        defer out.deinit();
        try r.render(report, format, &out.writer);
        const text = out.written();
        try has(text, "ripgrep");
        try has(text, "271.4");
        try has(text, "blaze explain fast-run");
        try has(text, "blaze check . --test");
        switch (format) {
            .tty => {
                try has(text, "\x1b[38;2;");
                try absent(text, "`");
                try has(text, "╭");
            },
            .plain => {
                try linesOnly(text);
                try has(text, "`");
                for (text) |c| try t.expect(c < 128);
            },
            .json, .agent => try linesOnly(text),
            .html => {
                try has(text, "<!DOCTYPE html>");
                try has(text, "<details open>");
                try has(text, "<code>");
                try absent(text, "`");
                try t.expect(std.mem.count(u8, text, ">Copy</button>") >= 2);
            },
        }
    }
}

test "JSON schema, nonfinite measurements and control characters round trip" {
    var report = r.sampleRipgrepReport();
    report.header.total_ms = std.math.inf(f64);
    report.footer = "\"\\\x08\x0c\n\r\t\x00\x1f & café";
    report.phases = &.{.{ .name = "invalid", .duration_ms = std.math.nan(f64) }};
    var out = Buffer.init(t.allocator);
    defer out.deinit();
    try r.render(report, .json, &out.writer);
    const parsed = try std.json.parseFromSlice(std.json.Value, t.allocator, out.written(), .{});
    defer parsed.deinit();
    const root = parsed.value.object;
    try t.expectEqual(1, root.get("schema_version").?.integer);
    try t.expectEqualStrings(report.footer.?, root.get("footer").?.string);
    try t.expect(root.get("header").?.object.get("total_ms").? == .null);
    const phase = root.get("phases").?.array.items[0];
    try t.expect(phase.object.get("duration_ms").? == .null);
    inline for (@typeInfo(r.Report).@"struct".field_names) |key| {
        try t.expect(root.get(key) != null);
    }
    const diagnostic = root.get("diagnostics").?.array.items[0].object;
    try t.expect(diagnostic.get("snippets").?.array.items.len >= 2);
    try t.expect(diagnostic.get("fix").? == .object);
}

test "agent records cannot be split by embedded separators" {
    var report = r.sampleRipgrepReport();
    report.footer = "a\tb\nc\r\x1b│";
    var out = Buffer.init(t.allocator);
    defer out.deinit();
    try r.render(report, .agent, &out.writer);
    const text = out.written();
    try linesOnly(text);
    try has(text, "a\\tb\\nc\\r");
    const tags = [_][]const u8{
        "HEADER", "METRIC",       "PHASE", "DIAG",  "SNIPPET", "FIX",
        "HINT",   "TEST_SUMMARY", "TEST",  "CLIMB", "BLOCKER",
    };
    var seen: [tags.len]bool = @splat(false);
    var lines = std.mem.tokenizeScalar(u8, text, '\n');
    while (lines.next()) |line| {
        const end = std.mem.findScalar(u8, line, '\t') orelse return error.NoFields;
        for (tags, 0..) |tag, i| {
            if (std.mem.eql(u8, line[0..end], tag)) {
                seen[i] = true;
                break;
            }
        } else return error.UnknownRecord;
    }
    for (seen) |found| try t.expect(found);
}

test "HTML escapes markup in titles, inline code, commands and tooltips" {
    const payload = "<script>alert(1)</script>";
    var report = minimal();
    report.header.subject = payload;
    report.header.summary = "`" ++ payload ++ "`";
    report.hints = &.{.{ .text = "x & y", .command = payload }};
    report.phases = &.{.{ .name = payload, .duration_ms = 1 }};
    report.footer = "\"'&<>";
    var out = Buffer.init(t.allocator);
    defer out.deinit();
    try r.render(report, .html, &out.writer);
    const text = out.written();
    try absent(text, payload);
    try has(text, "<code>&lt;script&gt;alert(1)&lt;/script&gt;</code>");
    try has(text, "&quot;");
    try has(text, "&amp;&lt;&gt;");
    try t.expectEqual(1, std.mem.count(u8, text, "<script>"));
}

test "empty collections remain explicit in machine JSON" {
    var out = Buffer.init(t.allocator);
    defer out.deinit();
    try r.render(minimal(), .json, &out.writer);
    const parsed = try std.json.parseFromSlice(std.json.Value, t.allocator, out.written(), .{});
    defer parsed.deinit();
    const root = parsed.value.object;
    try t.expect(root.get("tests").? == .null);
    try t.expect(root.get("footer").? == .null);
    try t.expectEqual(0, root.get("metrics").?.array.items.len);
    try t.expectEqual(0, root.get("diagnostics").?.array.items.len);
}

test "duration units and phase totals" {
    var buf: [40]u8 = undefined;
    try t.expectEqualStrings("250us", r.model.formatDuration(0.25, &buf));
    try t.expectEqualStrings("10.5ms", r.model.formatDuration(10.5, &buf));
    try t.expectEqualStrings("1.50s", r.model.formatDuration(1500, &buf));
    try t.expectApproxEqAbs(@as(f64, 271.4), r.model.totalPhaseMs(r.sampleRipgrepReport().phases), 0.0001);
}

test "builders derive failure severity from typed outcomes" {
    const check = r.checkReport("demo", 12, &.{
        .{ .severity = .warn, .title = "unused" },
        .{ .severity = .err, .title = "unknown" },
    });
    try t.expectEqual(r.Severity.err, check.header.status);
    const tests = r.testReport("demo", .{
        .passed = 1,
        .failed = 0,
        .timed_out = 1,
        .total_ms = 5000,
    });
    try t.expectEqual(r.Severity.err, tests.header.status);
    const sample = r.sampleRipgrepReport();
    const climb = r.climbReport("demo", 100, sample.climb_rows, sample.blockers);
    try t.expectEqual(r.Severity.err, climb.header.status);
}

test "warm render latency per projection using retained writer storage" {
    const report = r.sampleRipgrepReport();
    const iterations = 100;
    for (formats) |format| {
        var out = Buffer.init(t.allocator);
        defer out.deinit();
        try r.render(report, format, &out.writer);
        const size = out.written().len;
        const start = std.Io.Clock.Timestamp.now(std.testing.io, .boot);
        for (0..iterations) |_| {
            out.clearRetainingCapacity();
            try r.render(report, format, &out.writer);
            try t.expectEqual(size, out.written().len);
        }
        const end = std.Io.Clock.Timestamp.now(std.testing.io, .boot);
        const ns = start.durationTo(end).raw.nanoseconds;
        std.debug.print("\n{s} {d} ns/render ({d} bytes)", .{
            @tagName(format), @divTrunc(ns, iterations), size,
        });
    }
    std.debug.print("\n", .{});
}

test "presentation overrides leave the borrowed report and machine data intact" {
    const report = r.sampleRipgrepReport();
    const options = r.RenderOptions{
        .title_override = "Custom build",
        .show_phases = false,
    };
    for (formats) |format| {
        var out = Buffer.init(t.allocator);
        defer out.deinit();
        try r.renderWithOptions(report, format, options, &out.writer);
        switch (format) {
            .agent, .json => {
                try has(out.written(), "ripgrep");
                try has(out.written(), "sema");
                try absent(out.written(), "Custom build");
            },
            .plain, .tty, .html => {
                try has(out.written(), "Custom build");
                try absent(out.written(), "ripgrep");
                try absent(out.written(), "12.1ms  lower");
            },
        }
    }
    try t.expectEqualStrings("ripgrep 16.0.0", report.header.subject);
}

test "standalone hint uses styled pills only on rich terminals" {
    _ = r.tty;
    _ = r.ansi;
    for (formats) |fmt| {
        var out = Buffer.init(t.allocator);
        defer out.deinit();
        try r.renderHint(r.importHint("1 ms"), fmt, &out.writer);
        const text = out.written();
        switch (fmt) {
            .tty => {
                try has(text, "⚡ ");
                try has(text, "\x1b[38;2;");
                try absent(text, "`");
                try absent(text, "'");
            },
            .plain => try linesOnly(text),
            .agent, .html, .json => try t.expectEqual(0, text.len),
        }
    }
}

test "output options consume only their own values" {
    var cfg = r.OutputConfig.init(null, null);
    var i: usize = 0;
    const args = &[_][]const u8{ "--format", "json", "--report-html=report.html", "--format=bad" };
    try t.expect(try cfg.consume(args, &i));
    try t.expectEqual(r.Format.json, cfg.format);
    i += 1;
    try t.expect(try cfg.consume(args, &i));
    try t.expectEqualStrings("report.html", cfg.report_html.?);
    i += 1;
    try t.expectError(error.InvalidFormat, cfg.consume(args, &i));
}

test "writeHtmlReport succeeds through an existing symlinked parent directory" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const io = t.io;
    try tmp.dir.createDirPath(io, "real");
    try tmp.dir.symLink(io, "real", "link", .{ .is_directory = true });
    const root = try tmp.dir.realPathFileAlloc(io, ".", t.allocator);
    defer t.allocator.free(root);
    const dest = try std.fs.path.join(t.allocator, &.{ root, "link", "report.html" });
    defer t.allocator.free(dest);
    try r.writeHtmlReport(io, dest, r.sampleRipgrepReport());
    const written = try tmp.dir.readFileAlloc(io, "real/report.html", t.allocator, .limited(256 * 1024));
    defer t.allocator.free(written);
    try has(written, "<!DOCTYPE html>");
    try has(written, "ripgrep 16.0.0");
}

test "explain topics render cleanly across all five projections" {
    for ([_][]const u8{ "fast-run", "inc-test", "superopt", "all" }) |topic| {
        const rep = r.explainReport(topic) orelse return error.MissingTopic;
        try t.expectEqualStrings("explain", rep.header.command);
        for (formats) |fmt| {
            var out = Buffer.init(t.allocator);
            defer out.deinit();
            try r.render(rep, fmt, &out.writer);
            try t.expect(out.written().len > 0);
            if (fmt == .tty) {
                try has(out.written(), "╭─ fix:");
                try absent(out.written(), "`");
            } else if (fmt == .plain) {
                try linesOnly(out.written());
            }
        }
    }
    try t.expectEqual(@as(?r.Report, null), r.explainReport("unknown-topic"));
}
