//! Decoded format strings. All slices borrow the input or the crate arena.
const std = @import("std");
const runs = @import("../../front/lex_runs.zig");
const A = std.mem.Allocator;

pub const Format = struct {
    /// One more literal than fields, including empty literals.
    pieces: []const []const u8,
    fields: []const Field,
    implicit: u32,
};

pub const Ref = union(enum) { index: u32, name: []const u8 };
pub const Count = union(enum) { none, literal: u16, argument: Ref };
pub const Alignment = enum { left, right, center };
pub const Style = enum {
    display,
    debug,
    binary,
    octal,
    lower_hex,
    upper_hex,
    lower_exp,
    upper_exp,
    pointer,
    lower_hex_debug,
    upper_hex_debug,
};

pub const Field = struct {
    /// Byte offset of the opening brace.
    start: usize,
    argument: Ref,
    fill: u21 = ' ',
    alignment: ?Alignment = null,
    sign: enum { none, plus, minus } = .none,
    alternate: bool = false,
    zero_pad: bool = false,
    width: Count = .none,
    precision: Count = .none,
    style: Style = .display,
};

const Parser = struct {
    text: []const u8,
    i: usize = 0,
    implicit: u32 = 0,

    fn peek(p: Parser) u8 {
        return runs.at(p.text, p.i);
    }

    fn eat(p: *Parser, byte: u8) bool {
        if (p.peek() != byte) return false;
        p.i += 1;
        return true;
    }

    fn next(p: *Parser) !Ref {
        if (p.implicit == std.math.maxInt(u32)) return error.TooManyFormatArguments;
        p.implicit += 1;
        return .{ .index = p.implicit - 1 };
    }

    fn number(p: *Parser) !?u16 {
        const start = p.i;
        var n: u32 = 0;
        while (std.ascii.isDigit(p.peek())) : (p.i += 1) {
            n = n * 10 + (p.peek() - '0');
            if (n > std.math.maxInt(u16)) return error.FormatNumberOverflow;
        }
        return if (start == p.i) null else @intCast(n);
    }

    fn identifier(p: *Parser) ?[]const u8 {
        const start = p.i;
        while (p.i < p.text.len) {
            const c = p.peek();
            if (c < 128) {
                if (c != '_' and !std.ascii.isAlphabetic(c) and
                    (start == p.i or !std.ascii.isDigit(c))) break;
                p.i += 1;
            } else {
                const r = runs.rune(p.text[p.i..]);
                if (r.kind != .start and (start == p.i or r.kind != .continuation)) break;
                p.i += r.len;
            }
        }
        return if (start == p.i) null else p.text[start..p.i];
    }

    fn nameRef(name: []const u8) !Ref {
        if (std.mem.eql(u8, name, "_")) return error.InvalidFormatIdentifier;
        return .{ .name = name };
    }

    fn count(p: *Parser) !Count {
        if (try p.number()) |n| {
            if (p.eat('$')) return .{ .argument = .{ .index = n } };
            return .{ .literal = n };
        }
        // Without '$', this is a style, not a count.
        const save = p.i;
        if (p.identifier()) |name| {
            if (p.eat('$')) return .{ .argument = try nameRef(name) };
            p.i = save;
        }
        return .none;
    }

    fn alignment(c: u8) ?Alignment {
        return switch (c) {
            '<' => .left,
            '>' => .right,
            '^' => .center,
            else => null,
        };
    }

    fn spec(p: *Parser, out: *Field) !void {
        if (p.i == p.text.len) return error.UnclosedFormatField;
        const size = runs.rune(p.text[p.i..]).len;
        if (alignment(runs.at(p.text, p.i + size))) |al| {
            out.fill = std.unicode.utf8Decode(p.text[p.i..][0..size]) catch return error.InvalidFormatUtf8;
            out.alignment = al;
            p.i += size + 1;
        } else if (alignment(p.peek())) |al| {
            out.alignment = al;
            p.i += 1;
        }
        if (p.eat('+')) out.sign = .plus else if (p.eat('-')) out.sign = .minus;
        out.alternate = p.eat('#');
        // 0$ refers to argument zero. 01$ pads to argument one's width.
        if (p.peek() == '0' and runs.at(p.text, p.i + 1) != '$') {
            out.zero_pad = true;
            p.i += 1;
        }
        out.width = try p.count();
        if (p.eat('.')) {
            out.precision = if (p.eat('*')) .{ .argument = try p.next() } else try p.count();
            if (out.precision == .none) return error.MissingFormatPrecision;
        }
        if (p.eat('?')) {
            out.style = .debug;
        } else if (p.identifier()) |name| {
            if (name.len != 1) return error.UnknownFormatStyle;
            out.style = switch (name[0]) {
                'b' => .binary,
                'o' => .octal,
                'p' => .pointer,
                'e' => .lower_exp,
                'E' => .upper_exp,
                'x' => if (p.eat('?')) .lower_hex_debug else .lower_hex,
                'X' => if (p.eat('?')) .upper_hex_debug else .upper_hex,
                else => return error.UnknownFormatStyle,
            };
        }
    }

    fn whitespace(p: *Parser) !void {
        while (p.i < p.text.len) {
            if (p.peek() < 128) {
                if (!std.ascii.isWhitespace(p.peek()) and p.peek() != 11) return;
                p.i += 1;
                continue;
            }
            const size = runs.rune(p.text[p.i..]).len;
            const cp = std.unicode.utf8Decode(p.text[p.i..][0..size]) catch return error.InvalidFormatUtf8;
            switch (cp) {
                0x85, 0xa0, 0x1680, 0x2000...0x200a, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000 => p.i += size,
                else => return,
            }
        }
    }

    fn field(p: *Parser) !Field {
        var out: Field = .{ .start = p.i - 1, .argument = undefined };
        const explicit: ?Ref = if (try p.number()) |n|
            .{ .index = n }
        else if (p.identifier()) |name|
            try nameRef(name)
        else
            null;
        if (p.eat(':')) try p.spec(&out);
        try p.whitespace();
        if (!p.eat('}')) {
            if (p.i == p.text.len) return error.UnclosedFormatField;
            return error.InvalidFormatField;
        }
        // Precision '*' consumes its implicit argument before the value.
        out.argument = explicit orelse try p.next();
        return out;
    }
};

pub fn parse(a: A, text: []const u8) !Format {
    if (!std.unicode.utf8ValidateSlice(text)) return error.InvalidFormatUtf8;
    var p: Parser = .{ .text = text };
    var pieces: std.ArrayList([]const u8) = .empty;
    var fields: std.ArrayList(Field) = .empty;
    var escaped: std.ArrayList(u8) = .empty;
    var piece_start: usize = 0;
    var start: usize = 0;
    while (true) {
        while (p.i < text.len and p.peek() != '{' and p.peek() != '}') p.i += 1;
        const literal = text[start..p.i];
        const c = p.peek();
        if (p.i < text.len) {
            p.i += 1;
            if (p.eat(c)) {
                // A single backing allocation keeps slices stable across fields.
                if (escaped.capacity == 0) try escaped.ensureTotalCapacityPrecise(a, text.len);
                escaped.appendSliceAssumeCapacity(literal);
                escaped.appendAssumeCapacity(c);
                start = p.i;
                continue;
            }
            if (c == '}') return error.UnmatchedFormatBrace;
        }
        if (escaped.items.len != piece_start) {
            escaped.appendSliceAssumeCapacity(literal);
            try pieces.append(a, escaped.items[piece_start..]);
            piece_start = escaped.items.len;
        } else {
            try pieces.append(a, literal);
        }
        if (c == 0) break;
        try fields.append(a, try p.field());
        start = p.i;
    }
    return .{ .pieces = pieces.items, .fields = fields.items, .implicit = p.implicit };
}

/// Named arguments also have positional indices. Implicit captures do not.
pub fn validate(a: A, fmt: Format, positional: u32, named: []const []const u8, allow_captures: bool) ![]const []const u8 {
    var names: std.StringHashMapUnmanaged(?usize) = .empty;
    var captures: std.ArrayList([]const u8) = .empty;
    const total = std.math.add(usize, positional, named.len) catch return error.TooManyFormatArguments;
    if (total > fmt.fields.len *| 3) return error.UnusedFormatArgument;
    const used = try a.alloc(bool, total);
    @memset(used, false);
    for (named, positional..) |name, i| {
        const slot = try names.getOrPut(a, name);
        if (slot.found_existing) return error.DuplicateFormatArgument;
        slot.value_ptr.* = i;
    }
    for (fmt.fields) |field| {
        const refs = [_]?Ref{
            field.argument,
            if (field.width == .argument) field.width.argument else null,
            if (field.precision == .argument) field.precision.argument else null,
        };
        for (refs) |maybe| {
            switch (maybe orelse continue) {
                .index => |i| {
                    if (i >= total) return error.MissingFormatArgument;
                    used[i] = true;
                },
                .name => |name| {
                    const slot = try names.getOrPut(a, name);
                    if (!slot.found_existing) {
                        if (!allow_captures) return error.MissingFormatArgument;
                        try captures.append(a, name);
                        slot.value_ptr.* = null;
                    } else if (slot.value_ptr.*) |i| {
                        used[i] = true;
                    }
                },
            }
        }
    }
    if (std.mem.indexOfScalar(bool, used, false) != null) return error.UnusedFormatArgument;
    return captures.items;
}

test "rust.names format literals, implicit positions, named counts and captures" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fmt = try parse(a, "{{{:.*}}} {2:☆^+#0w$.1$x?} {π:0$}{}{π:01$X? \n}");
    try t.expectEqual(5, fmt.fields.len);
    try t.expectEqual(6, fmt.pieces.len);
    try t.expectEqualStrings("{", fmt.pieces[0]);
    try t.expectEqualStrings("} ", fmt.pieces[1]);
    try t.expectEqualStrings("", fmt.pieces[5]);
    try t.expectEqual(3, fmt.implicit);
    try t.expectEqual(0, fmt.fields[0].precision.argument.index);
    try t.expectEqual(1, fmt.fields[0].argument.index);
    try t.expectEqual(2, fmt.fields[3].argument.index);
    const f = fmt.fields[1];
    try t.expectEqual('☆', f.fill);
    try t.expect(f.alignment == .center and f.sign == .plus and f.alternate and f.zero_pad);
    try t.expectEqualStrings("w", f.width.argument.name);
    try t.expect(f.style == .lower_hex_debug);
    try t.expect(!fmt.fields[2].zero_pad and fmt.fields[4].zero_pad);
    try t.expectEqual(1, fmt.fields[4].width.argument.index);
    const captures = try validate(a, fmt, 3, &.{"w"}, true);
    try t.expectEqual(1, captures.len);
    try t.expectEqualStrings("π", captures[0]);
    try t.expectError(error.MissingFormatArgument, validate(a, fmt, 3, &.{"w"}, false));
    try t.expectError(error.UnusedFormatArgument, validate(a, fmt, 4, &.{"w"}, true));
    try t.expectError(error.DuplicateFormatArgument, validate(a, fmt, 3, &.{ "w", "w" }, true));
}

test "rust.names format rejects malformed fields" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const Case = struct { []const u8, anyerror };
    for ([_]Case{
        .{ "}", error.UnmatchedFormatBrace },
        .{ "{{{", error.UnclosedFormatField },
        .{ "{_}", error.InvalidFormatIdentifier },
        .{ "{0:🦀>65536}", error.FormatNumberOverflow },
        .{ "{:q}", error.UnknownFormatStyle },
        .{ "{:.}", error.MissingFormatPrecision },
        .{ "{a.b}", error.InvalidFormatField },
        .{ "{0:\xff}", error.InvalidFormatUtf8 },
    }) |case| try std.testing.expectError(case[1], parse(arena.allocator(), case[0]));
}
