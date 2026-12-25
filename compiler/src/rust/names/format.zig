//! Decoded format strings. All slices borrow the input or the crate arena.
const std = @import("std");
const runs = @import("../syntax/lex_runs.zig");
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const ascii = std.ascii;
const math = std.math;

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

    fn plain(f: Field) bool {
        return f.style == .display and f.fill == ' ' and f.alignment == null and f.sign == .none and
            !f.alternate and !f.zero_pad and f.width == .none and f.precision == .none;
    }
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
        if (p.implicit == math.maxInt(u32)) return error.TooManyFormatArguments;
        p.implicit += 1;
        return .{ .index = p.implicit - 1 };
    }

    fn number(p: *Parser) !?u16 {
        const start = p.i;
        var n: u32 = 0;
        while (ascii.isDigit(p.peek())) : (p.i += 1) {
            n = n * 10 + (p.peek() - '0');
            if (n > math.maxInt(u16)) return error.FormatNumberOverflow;
        }
        return if (start == p.i) null else @intCast(n);
    }

    fn identifier(p: *Parser) ?[]const u8 {
        const start = p.i;
        while (p.i < p.text.len) {
            const c = p.peek();
            if (c < 128) {
                if (c != '_' and !ascii.isAlphabetic(c) and
                    (start == p.i or !ascii.isDigit(c))) break;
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
            // `{:.e}` says nothing more than `{:e}`, and rustc takes it.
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
                if (!ascii.isWhitespace(p.peek()) and p.peek() != 11) return;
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
    var pieces: ArrayList([]const u8) = .empty;
    var fields: ArrayList(Field) = .empty;
    var escaped: ArrayList(u8) = .empty;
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
pub fn validate(
    a: A,
    fmt: Format,
    positional: u32,
    named: []const []const u8,
    allow_captures: bool,
) ![]const []const u8 {
    return (try bind(a, fmt, positional, named, allow_captures)).captures;
}

const Bindings = struct {
    names: std.StringHashMapUnmanaged(u32),
    captures: []const []const u8,

    fn index(self: Bindings, ref: Ref) u32 {
        return switch (ref) {
            .index => |i| i,
            .name => |name| self.names.get(name).?,
        };
    }

    fn count(self: Bindings, c: Count) Lowered.Amount {
        return switch (c) {
            .none => .none,
            .literal => |n| .{ .literal = n },
            .argument => |ref| .{ .arg = self.index(ref) },
        };
    }
};

fn bind(a: A, fmt: Format, positional: u32, named: []const []const u8, allow_captures: bool) !Bindings {
    var names: std.StringHashMapUnmanaged(u32) = .empty;
    var captures: ArrayList([]const u8) = .empty;
    const total = math.add(usize, positional, named.len) catch return error.TooManyFormatArguments;
    if (total > math.maxInt(u32)) return error.TooManyFormatArguments;
    if (total > fmt.fields.len *| 3) return error.UnusedFormatArgument;
    const used = try a.alloc(bool, total);
    @memset(used, false);
    for (named, positional..) |name, i| {
        const slot = try names.getOrPut(a, name);
        if (slot.found_existing) return error.DuplicateFormatArgument;
        slot.value_ptr.* = @intCast(i);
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
                        if (captures.items.len >= math.maxInt(u32) - total) return error.TooManyFormatArguments;
                        slot.value_ptr.* = @intCast(total + captures.items.len);
                        try captures.append(a, name);
                    } else if (slot.value_ptr.* < total) {
                        used[slot.value_ptr.*] = true;
                    }
                },
            }
        }
    }
    if (std.mem.indexOfScalar(bool, used, false) != null) return error.UnusedFormatArgument;
    return .{ .names = names, .captures = captures.items };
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
    const bare = try parse(a, "{:.e}");
    try t.expect(bare.fields[0].precision == .none and bare.fields[0].style == .lower_exp);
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
        .{ "{a.b}", error.InvalidFormatField },
        .{ "{0:\xff}", error.InvalidFormatUtf8 },
    }) |case| try std.testing.expectError(case[1], parse(arena.allocator(), case[0]));
}

const tt = @import("tt.zig");
const ids = @import("../ids.zig");

pub const Arg = union(enum) {
    expr: struct { start: u32, end: u32 },
    capture: ids.Symbol,
};

pub const Input = struct {
    args: []const Arg,
    literal: u32,
    texts: []const ids.Symbol,
    fields: []const Field,
    bindings: Bindings,

    /// How the text names one input.
    pub const Use = struct {
        placeholders: u32 = 0,
        /// `{}` without options.
        plain: u32 = 0,
        /// `{}` or `{:?}` with any options.
        shown: u32 = 0,
        counts: u32 = 0,
    };

    pub fn uses(self: Input, a: A) ![]const Use {
        const out = try a.alloc(Use, self.args.len);
        @memset(out, .{});
        for (self.fields) |f| {
            const use = &out[self.bindings.index(f.argument)];
            use.placeholders += 1;
            use.plain += @intFromBool(f.plain());
            use.shown += @intFromBool(switch (f.style) {
                .display, .debug, .lower_hex_debug, .upper_hex_debug => true,
                .binary, .octal, .lower_hex, .upper_hex, .lower_exp, .upper_exp, .pointer => false,
            });
            for ([_]Count{ f.width, f.precision }) |c| {
                if (c == .argument) out[self.bindings.index(c.argument)].counts += 1;
            }
        }
        return out;
    }

    /// Call expression once per input in source order, even for repeated references.
    pub fn lower(self: Input, a: A, callbacks: anytype) !Lowered {
        const args = try a.alloc(ids.Expr, self.args.len);
        for (args, self.args, 0..) |*dest, arg, i| dest.* = try callbacks.expression(@as(u32, @intCast(i)), arg);
        const Piece = std.meta.Elem(@FieldType(Lowered, "pieces"));
        const n = try math.mul(usize, 2, self.fields.len);
        const pieces = try a.alloc(Piece, try math.add(usize, n, 1));
        for (self.fields, 0..) |f, i| {
            pieces[i * 2] = .{ .text = self.texts[i] };
            const style: Style = switch (f.style) {
                .lower_hex_debug, .upper_hex_debug => .debug,
                .display, .debug, .binary, .octal, .lower_hex, .upper_hex, .lower_exp, .upper_exp, .pointer => f.style,
            };
            pieces[i * 2 + 1] = .{ .arg = .{
                .index = self.bindings.index(f.argument),
                .constructor = try callbacks.formatConstructor(style),
                .options = .{
                    .fill = f.fill,
                    .alignment = if (f.alignment) |al| switch (al) {
                        .left => .left,
                        .right => .right,
                        .center => .center,
                    } else .none,
                    .plus = f.sign == .plus,
                    .minus = f.sign == .minus,
                    .alternate = f.alternate,
                    .zero = f.zero_pad,
                    .debug_hex = if (f.style == .lower_hex_debug)
                        .lower
                    else if (f.style == .upper_hex_debug)
                        .upper
                    else
                        .none,
                    .width = self.bindings.count(f.width),
                    .precision = self.bindings.count(f.precision),
                },
            } };
        }
        pieces[n] = .{ .text = self.texts[self.fields.len] };
        return .{ .args = args, .pieces = pieces, .written = args.len != 0 };
    }
};

pub fn arguments(a: A, v: tt.View, start: u32, end: u32, newline: bool) !Input {
    const tags = v.tokens.tags;
    if (start >= end or end >= tags.len) return error.ExpectedFormatLiteral;
    var lit = start;
    while (lit < end and tags[lit] == .open_none) lit += 1;
    if (lit == end or (tags[lit] != .str_lit and tags[lit] != .raw_str_lit)) return error.ExpectedFormatLiteral;
    var i = lit + 1;
    for (0..lit - start) |_| {
        if (i >= end or tags[i] != .close_none) return error.ExpectedFormatLiteral;
        i += 1;
    }
    const text = try @import("../syntax/lexer.zig").unescapeStringLit(
        a,
        v.word(lit),
        @fromBackingInt(@backingInt(tags[lit])),
    );
    return decoded(a, v, lit, i, end, text, newline, true);
}

pub fn decoded(
    a: A,
    v: tt.View,
    lit: u32,
    first: u32,
    end: u32,
    text: []const u8,
    newline: bool,
    captures: bool,
) !Input {
    const tags = v.tokens.tags;
    var i = first;
    const fmt = try parse(a, text);
    var args: ArrayList(Arg) = .empty;
    var named: ArrayList([]const u8) = .empty;
    while (i < end) {
        if (tags[i] != .comma) return error.ExpectedFormatComma;
        i += 1;
        if (i == end) break;
        if (i + 1 < end and tt.ident(tags[i]) and tags[i + 1] == .eq) {
            try named.append(a, v.word(i));
            i += 2;
        } else if (named.items.len != 0) return error.PositionalAfterNamed;
        if (i >= end) return error.MissingFormatExpression;
        var parsed = try @import("../syntax/parse.zig").parse(a, &v.tokens, .expr, i);
        defer parsed.tree.deinit(a);
        if (parsed.tree.faults().len != 0 or parsed.end <= i or parsed.end > end) return error.InvalidFormatExpression;
        try args.append(a, .{ .expr = .{ .start = i, .end = parsed.end } });
        i = parsed.end;
    }
    const bindings = try bind(a, fmt, @intCast(args.items.len - named.items.len), named.items, captures);
    for (bindings.captures) |name| try args.append(a, .{ .capture = try v.symbols.intern(name) });
    const texts = try a.alloc(ids.Symbol, fmt.pieces.len);
    for (texts, fmt.pieces, 0..) |*sym, piece, j| {
        sym.* = try v.symbols.intern(if (newline and j == fmt.fields.len)
            try std.mem.concat(a, u8, &.{ piece, "\n" })
        else
            piece);
    }
    return .{ .args = args.items, .literal = lit, .texts = texts, .fields = fmt.fields, .bindings = bindings };
}

test "rust.builtin format expression boundaries, captures, indices and options" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const v = try tt.lex(a, symbols,
        \\"{0:☆^+#0w$.p$x?} {x:?} {0:?} {x:?}", f::<A,B>(1,2), w = 3,
    , .rust2021);
    const input = try arguments(a, v, 0, @intCast(v.tokens.tags.len - 1), true);
    const callbacks = struct {
        fn expression(_: @This(), i: u32, _: Arg) !ids.Expr {
            return @fromBackingInt(i);
        }

        fn formatConstructor(_: @This(), style: Style) !ids.Symbol {
            try t.expectEqual(Style.debug, style);
            return @fromBackingInt(17);
        }
    }{};
    const result = try input.lower(a, callbacks);
    try t.expectEqual(4, result.args.len);
    try t.expectEqualStrings("p", symbols.get(input.args[2].capture));
    try t.expectEqualStrings("x", symbols.get(input.args[3].capture));
    const opts = result.pieces[1].arg.options;
    try t.expect(opts.alignment == .center and opts.plus and opts.alternate and opts.zero and opts.debug_hex == .lower);
    try t.expectEqual('☆', opts.fill);
    try t.expectEqual(1, opts.width.arg);
    try t.expectEqual(2, opts.precision.arg);
    try t.expectEqual(3, result.pieces[7].arg.index);
    try t.expectEqualStrings("\n", symbols.get(result.pieces[8].text));
    const Case = struct { []const u8, anyerror };
    for ([_]Case{
        .{ "\"{}\", a = 0, b", error.PositionalAfterNamed },
        .{ "\"{x} {1}\", 0", error.MissingFormatArgument },
        .{ "\"{x}\", x = ", error.MissingFormatExpression },
        .{ "\"{x}\", x = 0, x = 1", error.DuplicateFormatArgument },
    }) |case| {
        const bad = try tt.lex(a, symbols, case[0], .rust2024);
        try t.expectError(case[1], arguments(a, bad, 0, @intCast(bad.tokens.tags.len - 1), false));
    }
}

/// What a body keeps of it.
pub const Lowered = struct {
    /// Decoded text and placeholders in order.
    pieces: []const union(enum) {
        text: ids.Symbol,
        arg: struct { index: u32, constructor: ids.Symbol, options: Options },
    },
    args: []const ids.Expr,
    /// The source has arguments, even if folding left none. A constant may not format those.
    written: bool,
    pub const Amount = union(enum) { none, literal: u32, arg: u32 };
    pub const Options = struct {
        fill: u21 = ' ',
        alignment: enum { none, left, right, center } = .none,
        plus: bool = false,
        minus: bool = false,
        alternate: bool = false,
        zero: bool = false,
        debug_hex: enum { none, lower, upper } = .none,
        width: Amount = .none,
        precision: Amount = .none,
    };
};
