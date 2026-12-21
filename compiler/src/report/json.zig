//! Streaming machine views. JSON retains every field, including nulls and
//! empty collections. Agent records omit absent optionals and attach child
//! records immediately after the parent. No temporary document is built.
const std = @import("std");
const m = @import("model.zig");
const Writer = std.Io.Writer;
const Error = Writer.Error;

const Encoding = enum { json, agent };

/// The schema uses model field names and enum tags, never display labels.
/// Non-finite timings are represented by null, distinct from measured zero.
pub fn renderJson(report: m.Report, writer: *Writer) Error!void {
    try jsonValue(writer, report);
    try writer.writeByte('\n');
}

fn jsonValue(w: *Writer, value: anytype) Error!void {
    const T = @TypeOf(value);
    switch (@typeInfo(T)) {
        .@"struct" => |info| {
            try w.writeByte('{');
            if (T == m.Report) try w.writeAll("\"schema_version\":1");
            inline for (info.field_names, 0..) |name, i| {
                if (T == m.Report or i != 0) try w.writeByte(',');
                try w.writeAll("\"" ++ name ++ "\":");
                try jsonValue(w, @field(value, name));
            }
            try w.writeByte('}');
        },
        .pointer => {
            if (T == []const u8) {
                try string(w, value, .json);
            } else {
                try w.writeByte('[');
                for (value, 0..) |item, i| {
                    if (i != 0) try w.writeByte(',');
                    try jsonValue(w, item);
                }
                try w.writeByte(']');
            }
        },
        .optional => {
            if (value) |item| {
                try jsonValue(w, item);
            } else {
                try w.writeAll("null");
            }
        },
        .@"enum" => try string(w, @tagName(value), .json),
        .int, .float, .bool => try scalar(w, value),
        else => @compileError("Unsupported field in report schema: " ++ @typeName(T)),
    }
}

fn scalar(w: *Writer, value: anytype) Error!void {
    switch (@typeInfo(@TypeOf(value))) {
        .bool => try w.writeAll(if (value) "true" else "false"),
        .int => try w.print("{d}", .{value}),
        .float => {
            if (std.math.isFinite(value)) {
                try w.print("{d}", .{value});
            } else {
                try w.writeAll("null");
            }
        },
        else => unreachable,
    }
}

const digits = "0123456789ABCDEF";

fn escapeUnit(w: *Writer, unit: u16) Error!void {
    try w.writeAll(&.{
        '\\',                     'u',
        digits[unit >> 12],       digits[(unit >> 8) & 15],
        digits[(unit >> 4) & 15], digits[unit & 15],
    });
}

/// Escape control characters in both views. Agent strings are delimited
/// by tabs, so a double quote has no special meaning in that view.
fn escapeAscii(w: *Writer, byte: u8, comptime mode: Encoding) Error!void {
    switch (byte) {
        '"' => try w.writeAll(if (mode == .json) "\\\"" else "\""),
        '\\' => try w.writeAll("\\\\"),
        8 => try w.writeAll("\\b"),
        12 => try w.writeAll("\\f"),
        '\n' => try w.writeAll("\\n"),
        '\r' => try w.writeAll("\\r"),
        '\t' => try w.writeAll("\\t"),
        else => try escapeUnit(w, byte),
    }
}

const Rune = struct {
    code: u21,
    len: usize,
};

fn readRune(input: []const u8) ?Rune {
    const len = std.unicode.utf8ByteSequenceLength(input[0]) catch return null;
    if (len > input.len) return null;
    const code = std.unicode.utf8Decode(input[0..len]) catch return null;
    return .{ .code = code, .len = len };
}

/// Escape terminal controls, line separators and decorative rails even
/// when supplied by a diagnostic. JSON readers recover the original text.
fn needsEscape(code: u21) bool {
    return switch (code) {
        0x80...0x9f, 0x2028, 0x2029, 0x2500...0x259f => true,
        else => false,
    };
}

/// Flush contiguous clean runs in one write. A producer may hand us bytes
/// from an invalid source file, which must not corrupt the entire stream.
fn string(w: *Writer, bytes: []const u8, comptime mode: Encoding) Error!void {
    if (mode == .json) try w.writeByte('"');
    var start: usize = 0;
    var i: usize = 0;
    while (i < bytes.len) {
        const c = bytes[i];
        if (c < 128) {
            if (c >= 32 and c != 127 and c != '\\' and c != '"') {
                i += 1;
                continue;
            }
            try w.writeAll(bytes[start..i]);
            try escapeAscii(w, c, mode);
            i += 1;
        } else if (readRune(bytes[i..])) |rune| {
            if (!needsEscape(rune.code)) {
                i += rune.len;
                continue;
            }
            try w.writeAll(bytes[start..i]);
            try escapeUnit(w, @intCast(rune.code));
            i += rune.len;
        } else {
            try w.writeAll(bytes[start..i]);
            try escapeUnit(w, 0xfffd);
            i += 1;
        }
        start = i;
    }
    try w.writeAll(bytes[start..]);
    if (mode == .json) try w.writeByte('"');
}

const Record = struct {
    writer: *Writer,

    fn begin(self: Record, comptime name: []const u8) Error!void {
        try self.writer.writeAll(name);
    }

    fn end(self: Record) Error!void {
        try self.writer.writeByte('\n');
    }

    fn field(self: Record, comptime key: []const u8, value: anytype) Error!void {
        const T = @TypeOf(value);
        if (@typeInfo(T) == .optional) {
            if (value) |present| try self.field(key, present);
            return;
        }
        try self.writer.writeAll("\t" ++ key ++ "=");
        switch (@typeInfo(T)) {
            .pointer => try string(self.writer, value, .agent),
            .@"enum" => try self.writer.writeAll(@tagName(value)),
            .int, .float, .bool => try scalar(self.writer, value),
            else => @compileError("Expected a scalar agent field"),
        }
    }

    /// Nested records are emitted by the caller. Use model names for all
    /// ordinary fields so machine consumers can share a single vocabulary.
    fn fields(self: Record, value: anytype) Error!void {
        const info = @typeInfo(@TypeOf(value)).@"struct";
        inline for (info.field_names, info.field_types) |key, T| {
            if (comptime isScalar(T)) try self.field(key, @field(value, key));
        }
    }

    fn row(self: Record, comptime name: []const u8, value: anytype) Error!void {
        try self.begin(name);
        try self.fields(value);
        try self.end();
    }

    /// Flatten each option into an actionable line. Preserve the box itself
    /// even when it contains advice without any executable alternatives.
    fn fix(self: Record, box: m.FixBox, parent: ?usize) Error!void {
        if (box.options.len == 0) {
            try self.fixRow(box, parent, null);
        }
        for (box.options) |option| try self.fixRow(box, parent, option);
    }

    fn fixRow(self: Record, box: m.FixBox, parent: ?usize, option: ?m.FixOption) Error!void {
        try self.begin("FIX");
        try self.field("diag", parent);
        try self.fields(box);
        if (option) |choice| {
            try self.field("option", choice.title);
            try self.field("command", choice.command);
            try self.field("explanation", choice.explanation);
            try self.field("is_primary", choice.is_primary);
        }
        try self.end();
    }
};

fn isScalar(comptime T: type) bool {
    return switch (@typeInfo(T)) {
        .optional => |opt| isScalar(opt.child),
        .pointer => T == []const u8,
        .@"struct" => false,
        .int, .float, .bool, .@"enum" => true,
        else => @compileError("Unsupported agent field"),
    };
}

/// Split records at LF, fields at TAB, and key/value pairs at the first
/// '=' only, before decoding escapes. Diagnostic indices are zero-based.
/// The footer rides on HEADER so consumers need no sentinel record.
pub fn renderAgent(report: m.Report, writer: *Writer) Error!void {
    const out = Record{ .writer = writer };
    try out.begin("HEADER");
    try out.fields(report.header);
    try out.field("footer", report.footer);
    try out.end();

    for (report.metrics) |metric| try out.row("METRIC", metric);
    for (report.phases) |phase| try out.row("PHASE", phase);

    for (report.diagnostics, 0..) |diag, index| {
        try out.begin("DIAG");
        try out.field("id", index);
        try out.fields(diag);
        try out.end();
        for (diag.snippets) |snippet| {
            try out.begin("SNIPPET");
            try out.field("diag", index);
            try out.fields(snippet);
            try out.end();
        }
        if (diag.fix) |box| try out.fix(box, index);
    }

    for (report.fixes) |box| try out.fix(box, null);
    for (report.hints) |hint| try out.row("HINT", hint);
    if (report.tests) |summary| {
        try out.row("TEST_SUMMARY", summary);
        for (summary.cases) |case| try out.row("TEST", case);
    }
    for (report.climb_rows) |row| try out.row("CLIMB", row);
    for (report.blockers) |row| try out.row("BLOCKER", row);
}

test "machine views replace malformed source bytes without dropping adjacent text" {
    const report = m.Report{ .header = .{
        .command = "check",
        .subject = "sample",
        .status = .err,
        .summary = "a\xffb\xe2",
    } };
    var out = Writer.Allocating.init(std.testing.allocator);
    defer out.deinit();
    try renderJson(report, &out.writer);
    const parsed = try std.json.parseFromSlice(std.json.Value, std.testing.allocator, out.written(), .{});
    defer parsed.deinit();
    const header = parsed.value.object.get("header") orelse return error.MissingHeader;
    const summary = header.object.get("summary") orelse return error.MissingSummary;
    try std.testing.expectEqualStrings("a�b�", summary.string);

    var agent = Writer.Allocating.init(std.testing.allocator);
    defer agent.deinit();
    try renderAgent(report, &agent.writer);
    try std.testing.expect(std.mem.endsWith(u8, agent.written(), "summary=a\\uFFFDb\\uFFFD\n"));
}
