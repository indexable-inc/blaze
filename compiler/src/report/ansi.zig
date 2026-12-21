//! Terminal styling primitives. No implicit line breaks, environment or buffers.
const std = @import("std");
const model = @import("model.zig");
const Writer = std.Io.Writer;
const Error = Writer.Error;

pub const ColorMode = enum { none, ansi256, truecolor };

pub const Rgb = struct {
    r: u8,
    g: u8,
    b: u8,

    fn hex(value: u24) Rgb {
        return .{
            .r = @truncate(value >> 16),
            .g = @truncate(value >> 8),
            .b = @truncate(value),
        };
    }

    // Midpoints between xterm cube samples 0, 95, 135, 175, 215, 255.
    fn level(channel: u8) u8 {
        return switch (channel) {
            0...47 => 0,
            48...114 => 1,
            115...154 => 2,
            155...194 => 3,
            195...234 => 4,
            235...255 => 5,
        };
    }

    fn index(self: Rgb) u8 {
        const lo = @min(self.r, self.g, self.b);
        const hi = @max(self.r, self.g, self.b);
        if (hi - lo < 30 and lo > 3 and hi < 244) {
            const mean = (@as(u16, self.r) + self.g + self.b) / 3;
            return 232 + @as(u8, @intCast((mean - 3) / 10));
        }
        return 16 + 36 * level(self.r) + 6 * level(self.g) + level(self.b);
    }
};

pub const Palette = struct {
    // Surfaces & monochrome chrome
    pub const midnight = Rgb.hex(0x0F172A);
    pub const indigo_pill = Rgb.hex(0x1E1B4B);
    pub const box_border = Rgb.hex(0x334155);
    pub const dim_rail = Rgb.hex(0x475569);
    pub const slate = Rgb.hex(0x64748B);
    pub const silver = Rgb.hex(0x94A3B8);
    pub const ice = Rgb.hex(0xCBD5E1);
    pub const ink = Rgb.hex(0xEEF2FF);

    // Cool obsidian semantic accents (zero orange / amber / yellow)
    pub const glacier = Rgb.hex(0x2DD4BF);
    pub const glacier_bright = Rgb.hex(0x5EEAD4);
    pub const ice_cyan = Rgb.hex(0x7DD3FC);
    pub const sky = Rgb.hex(0x38BDF8);
    pub const indigo = Rgb.hex(0x818CF8);
    pub const periwinkle = Rgb.hex(0xA5B4FC);
    pub const violet = Rgb.hex(0xA78BFA);
    pub const pale_violet = Rgb.hex(0xC084FC);
    pub const crimson = Rgb.hex(0xFB7185);
};

pub const Caps = struct {
    color: ColorMode,
    unicode: bool,
    width: u16,

    pub fn rich(width: u16) Caps {
        return .{ .color = .truecolor, .unicode = true, .width = width };
    }

    pub fn ansi256(width: u16) Caps {
        return .{ .color = .ansi256, .unicode = true, .width = width };
    }

    pub fn plain(width: u16) Caps {
        return .{ .color = .none, .unicode = false, .width = width };
    }
};

pub fn severityColor(sev: model.Severity) Rgb {
    return switch (sev) {
        .ok => Palette.glacier,
        .hint => Palette.indigo,
        .info => Palette.ice_cyan,
        .warn => Palette.pale_violet,
        .err => Palette.crimson,
    };
}

pub fn severityBg(sev: model.Severity) Rgb {
    return switch (sev) {
        .hint => Palette.indigo_pill,
        .ok, .info, .warn, .err => Palette.midnight,
    };
}

pub fn phaseColor(kind: model.PhaseKind) Rgb {
    return switch (kind) {
        .lex => Palette.sky,
        .parse => Palette.ice,
        .sema => Palette.indigo,
        .lower => Palette.violet,
        .opt => Palette.glacier,
        .codegen => Palette.silver,
        .jit => Palette.indigo,
        .link => Palette.ice,
        .exec => Palette.sky,
        .cache => Palette.glacier,
        .io => Palette.silver,
        .other => Palette.slate,
    };
}

pub fn climbColor(status: model.ClimbStatus) Rgb {
    return switch (status) {
        .pass => Palette.glacier,
        .lex, .parse, .sema => Palette.indigo,
        .lower, .opt, .codegen => Palette.pale_violet,
        .exec, .timeout, .fail => Palette.crimson,
        .skipped => Palette.slate,
    };
}

// Narrow ambiguous glyphs, wide CJK and emoji. Invalid bytes occupy a replacement cell.
fn cells(cp: u21) usize {
    return switch (cp) {
        0...31, 127...159, 0x300...0x36f, 0x1ab0...0x1aff, 0x1dc0...0x1dff, 0x200b...0x200f, 0x202a...0x202e, 0x2060...0x206f, 0x20d0...0x20ff, 0xfe00...0xfe0f, 0xfe20...0xfe2f, 0xfeff, 0x1f3fb...0x1f3ff, 0xe0100...0xe01ef => 0,
        0x1100...0x115f, 0x2329, 0x232a, 0x26a1, 0x2705, 0x274c, 0x2e80...0x303e, 0x3040...0xa4cf, 0xac00...0xd7a3, 0xf900...0xfaff, 0xfe10...0xfe19, 0xfe30...0xfe6f, 0xff01...0xff60, 0xffe0...0xffe6, 0x1f300...0x1f3fa, 0x1f400...0x1faff, 0x20000...0x3fffd => 2,
        else => 1,
    };
}

pub fn utf8DisplayWidth(text: []const u8) usize {
    var rest = text;
    var width: usize = 0;
    var joined = false;
    while (rest.len > 0) {
        const n = std.unicode.utf8ByteSequenceLength(rest[0]) catch {
            rest = rest[1..];
            width += 1;
            continue;
        };
        if (rest.len < n) return width + rest.len;
        const cp = std.unicode.utf8Decode(rest[0..n]) catch {
            rest = rest[1..];
            width += 1;
            continue;
        };
        rest = rest[n..];
        if (!joined) width += cells(cp);
        joined = cp == 0x200d;
    }
    return width;
}

pub fn visibleInlineRichLen(text: []const u8, colored: bool) usize {
    if (!colored) return utf8DisplayWidth(text);
    var parts = std.mem.splitScalar(u8, text, '`');
    var width: usize = 0;
    while (parts.next()) |part| width += utf8DisplayWidth(part);
    return width;
}

pub const Pen = struct {
    writer: *Writer,
    caps: Caps,

    fn paint(self: Pen, comptime channel: []const u8, color: Rgb) Error!void {
        switch (self.caps.color) {
            .none => {},
            .ansi256 => try self.writer.print("\x1b[" ++ channel ++ ";5;{d}m", .{color.index()}),
            .truecolor => try self.writer.print("\x1b[" ++ channel ++ ";2;{d};{d};{d}m", .{ color.r, color.g, color.b }),
        }
    }

    pub fn fg(self: Pen, color: Rgb) Error!void {
        try self.paint("38", color);
    }

    pub fn bg(self: Pen, color: Rgb) Error!void {
        try self.paint("48", color);
    }

    pub fn bold(self: Pen) Error!void {
        if (self.caps.color != .none) try self.writer.writeAll("\x1b[1m");
    }

    pub fn dim(self: Pen) Error!void {
        if (self.caps.color != .none) try self.writer.writeAll("\x1b[2m");
    }

    pub fn reset(self: Pen) Error!void {
        if (self.caps.color != .none) try self.writer.writeAll("\x1b[0m");
    }

    pub fn code(self: Pen, text: []const u8) Error!void {
        switch (self.caps.color) {
            .none => return self.writer.print("`{s}`", .{text}),
            .ansi256 => try self.bold(),
            .truecolor => {
                try self.bold();
                try self.fg(Palette.ice_cyan);
                try self.bg(Palette.midnight);
            },
        }
        try self.writer.writeAll(text);
        try self.reset();
    }

    pub fn inlineRich(self: Pen, text: []const u8) Error!void {
        if (self.caps.color == .none) return self.writer.writeAll(text);
        var rest = text;
        while (std.mem.findScalar(u8, rest, '`')) |start| {
            try self.writer.writeAll(rest[0..start]);
            rest = rest[start + 1 ..];
            const end = std.mem.findScalar(u8, rest, '`') orelse break;
            try self.code(rest[0..end]);
            rest = rest[end + 1 ..];
        }
        try self.writer.writeAll(rest);
    }

    pub fn badge(self: Pen, sev: model.Severity, text: []const u8) Error!void {
        try self.bold();
        try self.fg(severityColor(sev));
        try self.bg(severityBg(sev));
        try self.writer.writeAll(text);
        try self.reset();
    }

    pub fn rule(self: Pen, width: usize) Error!void {
        try self.fg(Palette.dim_rail);
        if (self.caps.unicode) {
            for (0..width) |_| try self.writer.writeAll("─");
        } else try self.writer.splatByteAll('-', width);
        try self.reset();
    }

    pub fn padSpaces(self: Pen, n: usize) Error!void {
        try self.writer.splatByteAll(' ', n);
    }

    pub fn rightAlignedTiming(self: Pen, left_width: usize, ms_text: []const u8) Error!void {
        const free = self.caps.width -| left_width;
        try self.padSpaces(@max(1, free -| utf8DisplayWidth(ms_text)));
        try self.fg(Palette.slate);
        try self.writer.writeAll(ms_text);
        try self.reset();
    }

    /// Round cumulative boundaries so small segments cannot accumulate excess cells.
    pub fn phaseBar(self: Pen, phases: []const model.PhaseBar, bar_width: usize) Error!void {
        const total = model.totalPhaseMs(phases);
        if (total <= 0 or !std.math.isFinite(total)) return;
        var elapsed: f64 = 0;
        var used: usize = 0;
        for (phases) |phase| {
            const ms = phase.duration_ms;
            if (!std.math.isFinite(ms) or ms <= 0) continue;
            elapsed += ms;
            const edge: usize = @intFromFloat(@round(elapsed / total * @as(f64, @floatFromInt(bar_width))));
            if (edge <= used) continue;
            try self.fg(phaseColor(phase.kind));
            if (self.caps.unicode) {
                for (used..edge) |_| try self.writer.writeAll("█");
            } else try self.writer.splatByteAll('#', edge - used);
            used = edge;
        }
        try self.reset();
    }
};

test "display cells account for combining accents, wide glyphs and truncated input" {
    try std.testing.expectEqual(4, utf8DisplayWidth("e\u{301}中✓"));
    try std.testing.expectEqual(1, utf8DisplayWidth("\xe4"));
    try std.testing.expectEqual(2, visibleInlineRichLen("`中`", true));
    try std.testing.expectEqual(4, visibleInlineRichLen("`中`", false));
}

test "cumulative waterfall boundaries conserve columns" {
    var out = Writer.Allocating.init(std.testing.allocator);
    defer out.deinit();
    const pen = Pen{ .writer = &out.writer, .caps = Caps.plain(7) };
    const phase = model.PhaseBar{ .name = "parse", .duration_ms = 1 };
    try pen.phaseBar(&.{ phase, phase, phase }, 7);
    try std.testing.expectEqualStrings("#######", out.written());
}
