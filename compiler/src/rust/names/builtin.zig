//! Dispatch only after resolution to a declaration carrying rustc_builtin_macro.
//! The key is the attribute's argument, or the declared name for a bare attribute.
const std = @import("std");
const tt = @import("tt.zig");
const ids = @import("../ids.zig");
const cfg = @import("cfg.zig");
const format = @import("format.zig");
const lexer = @import("../../front/lexer.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const Tag = @import("../syntax/tokens.zig").Tag;
const A = std.mem.Allocator;
const Bytes = std.ArrayList(u8);

pub const Env = struct { key: []const u8, value: []const u8 };
pub const Options = struct {
    cfg: cfg.Set = .{},
    env: []const Env = &.{},
    file: ?[]const u8 = null,
    source: ?[]const u8 = null,
    offset: ?u32 = null,
    module: ?[]const u8 = null,
    read: ?@import("modules.zig").Read = null,
    /// Absolute paths obtained from language items.
    some_path: ?[]const u8 = null,
    none_path: ?[]const u8 = null,
};

const Key = enum {
    cfg,
    cfg_select,
    concat,
    concat_bytes,
    stringify,
    env,
    option_env,
    include,
    include_str,
    include_bytes,
    line,
    column,
    file,
    module_path,
    format_args,
    format_args_nl,
    const_format_args,
    compile_error,
};

pub fn run(a: A, name: []const u8, v: tt.View, start: u32, end: u32, opts: Options) !Tokens {
    const key = std.meta.stringToEnum(Key, name) orelse return error.UnsupportedBuiltin;
    if (start > end or end >= v.tokens.tags.len) return error.InvalidArguments;
    const tags = v.tokens.tags;
    const last = if (end > start and tags[end - 1] == .comma) end - 1 else end;
    switch (key) {
        .cfg => {
            const yes = try cfg.eval(v, start, last, opts.cfg);
            return literal(a, v, start, if (yes) .kw_true else .kw_false, "");
        },
        .cfg_select => return select(a, v, start, end, opts.cfg),
        .concat, .concat_bytes => {
            const bytes = key == .concat_bytes;
            return string(a, v, start, try concat(a, v, start, end, bytes), bytes);
        },
        .stringify => return string(a, v, start, try stringify(a, v, start, end), false),
        .env, .option_env => {
            if (start >= last) return error.MissingVariable;
            const var_name = try decode(a, v, start);
            if (last - start != 1) {
                if (key != .env or last - start != 3 or tags[start + 1] != .comma) return error.ExpectedLiteral;
                _ = try decode(a, v, start + 2);
            }
            for (opts.env) |entry| {
                if (!std.mem.eql(u8, entry.key, var_name)) continue;
                if (key == .env) return string(a, v, start, entry.value, false);
                const path = opts.some_path orelse return error.MissingLanguageItem;
                const text = try quote(a, entry.value, false);
                return generated(a, v, start, try std.fmt.allocPrint(a, "{s}({s})", .{ path, text }));
            }
            if (key == .env) return error.UndefinedEnvironmentVariable;
            return generated(a, v, start, opts.none_path orelse return error.MissingLanguageItem);
        },
        .include, .include_bytes, .include_str => {
            if (last <= start or last - start != 1) return error.ExpectedLiteral;
            const path = try decode(a, v, start);
            if (std.mem.findScalar(u8, path, 0) != null) return error.InvalidIncludePath;
            const file = opts.file orelse return error.MissingLocation;
            const read = opts.read orelse return error.MissingReader;
            const abs = if (std.fs.path.isAbsolute(path)) path else try std.fs.path.join(a, &.{ std.fs.path.dirname(file) orelse ".", path });
            const contents = try read(a, abs);
            if (key == .include) {
                if (!std.unicode.utf8ValidateSlice(contents)) return error.InvalidUtf8;
                return (try tt.lex(a, v.symbols, contents, v.tokens.editionAt(start))).tokens;
            }
            return string(a, v, start, contents, key == .include_bytes);
        },
        .line, .column, .file, .module_path => {
            if (start != end) return error.UnexpectedArguments;
            if (key == .file) return string(a, v, start, opts.file orelse return error.MissingLocation, false);
            if (key == .module_path) return string(a, v, start, opts.module orelse return error.MissingModule, false);
            const offset = opts.offset orelse return error.MissingLocation;
            const source = opts.source orelse return error.MissingLocation;
            if (offset > source.len) return error.InvalidOffset;
            const prefix = source[0..offset];
            const begin = if (std.mem.lastIndexOfScalar(u8, prefix, '\n')) |n| n + 1 else 0;
            const pos = if (key == .line) std.mem.countScalar(u8, prefix, '\n') else try std.unicode.utf8CountCodepoints(prefix[begin..]);
            return literal(a, v, start, .int_lit, try std.fmt.allocPrint(a, "{d}u32", .{pos + 1}));
        },
        .format_args, .format_args_nl, .const_format_args => {
            if (start >= last) return error.ExpectedLiteral;
            _ = try format.parse(a, try decode(a, v, start));
            return error.FormatArgumentsLowering;
        },
        .compile_error => return error.CompileError,
    }
}

fn generated(a: A, v: tt.View, at: u32, source: []const u8) !Tokens {
    const origin = v.origin(at);
    const out = try tt.lex(a, v.symbols, source, origin.edition);
    const origins = try a.alloc(Tokens.Origin, out.tokens.tags.len);
    for (origins, 0..) |*o, i| {
        o.* = origin;
        o.joint = out.origin(@intCast(i)).joint;
    }
    return .{ .tags = out.tokens.tags, .text = out.tokens.text, .edition = origin.edition, .origin = origins };
}

fn literal(a: A, v: tt.View, at: u32, tag: Tag, text: []const u8) !Tokens {
    const o = v.origin(at);
    const sym: ids.Symbol = try v.symbols.intern(text);
    return .{
        .tags = try a.dupe(Tag, &.{ tag, .eof }),
        .text = try a.dupe(ids.Symbol, &.{ sym, .empty }),
        .origin = try a.dupe(Tokens.Origin, &.{ o, o }),
        .edition = o.edition,
    };
}

fn string(a: A, v: tt.View, at: u32, raw: []const u8, bytes: bool) !Tokens {
    return literal(a, v, at, if (bytes) .byte_str_lit else .str_lit, try quote(a, raw, bytes));
}

fn quote(a: A, raw: []const u8, bytes: bool) ![]const u8 {
    if (!bytes and !std.unicode.utf8ValidateSlice(raw)) return error.InvalidUtf8;
    const hex = "0123456789abcdef";
    var out: Bytes = .empty;
    try out.ensureTotalCapacity(a, try std.math.add(usize, raw.len, 3));
    if (bytes) try out.append(a, 'b');
    try out.append(a, '"');
    for (raw) |b| {
        if (b == '"' or b == '\\') {
            try out.appendSlice(a, &.{ '\\', b });
        } else if (b < 32 or b == 127 or (bytes and b >= 128)) {
            try out.appendSlice(a, &.{ '\\', 'x', hex[b >> 4], hex[b & 15] });
        } else try out.append(a, b);
    }
    try out.append(a, '"');
    return out.items;
}

fn decode(a: A, v: tt.View, i: u32) ![]const u8 {
    const tag = v.tokens.tags[i];
    if (tag != .str_lit and tag != .raw_str_lit) return error.ExpectedLiteral;
    return lexer.unescapeStringLit(a, v.word(i), @fromBackingInt(@backingInt(tag)));
}

fn stop(v: tt.View, start: u32, end: u32, needle: Tag) !u32 {
    var i = start;
    while (i < end) : (i += 1) {
        const tag = v.tokens.tags[i];
        if (tag == needle) break;
        if (tag == .l_paren or tag == .l_bracket or tag == .l_brace) {
            const close = v.mate[i];
            if (close <= i or close >= end) return error.InvalidDelimiter;
            i = close;
        }
    }
    return i;
}

fn select(a: A, v: tt.View, start: u32, end: u32, set: cfg.Set) !Tokens {
    const tags = v.tokens.tags;
    var from: ?u32 = null;
    var to: u32 = 0;
    var i = start;
    while (i < end) {
        const arrow = try stop(v, i, end, .fat_arrow);
        if (arrow == i or arrow == end or arrow + 1 == end) return error.InvalidCfgArm;
        const wildcard = arrow == i + 1 and std.mem.eql(u8, v.word(i), "_");
        const active = wildcard or try cfg.eval(v, i, arrow, set);
        i = arrow + 1;
        const block = tags[i] == .l_brace;
        const close = if (block) v.mate[i] else try stop(v, i, end, .comma);
        if (close <= i or (block and close >= end)) return error.InvalidCfgArm;
        if (from == null and active) {
            from = i + @as(u32, @intFromBool(block));
            to = close;
        }
        i = close + @as(u32, @intFromBool(block));
        if (i < end and tags[i] == .comma) i += 1;
        if (wildcard and i != end) return error.InvalidCfgArm;
    }
    const first = from orelse return error.NoMatchingCfgArm;
    const n = to - first;
    const out = try a.alloc(Tag, n + 1);
    const text = try a.alloc(ids.Symbol, n + 1);
    const origins = try a.alloc(Tokens.Origin, n + 1);
    @memcpy(out[0..n], tags[first..to]);
    @memcpy(text[0..n], v.tokens.text[first..to]);
    for (origins, first..) |*o, j| o.* = v.origin(@intCast(j));
    out[n] = .eof;
    text[n] = .empty;
    return .{ .tags = out, .text = text, .origin = origins, .edition = v.tokens.edition };
}

fn integer(text: []const u8) !u128 {
    var n = text.len;
    for ([_][]const u8{ "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize" }) |suffix| {
        if (std.mem.endsWith(u8, text, suffix)) {
            n -= suffix.len;
            break;
        }
    }
    return std.fmt.parseInt(u128, std.mem.trimEnd(u8, text[0..n], "_"), 0);
}

fn byte(v: tt.View, i: u32) !u8 {
    const raw = v.word(i);
    return switch (v.tokens.tags[i]) {
        .byte_lit => std.math.cast(u8, lexer.charValue(raw) orelse return error.InvalidByte) orelse error.InvalidByte,
        .int_lit => std.math.cast(u8, try integer(raw)) orelse error.InvalidByte,
        else => error.InvalidByte,
    };
}

fn byteArray(a: A, v: tt.View, out: *Bytes, start: u32, end: u32) !void {
    var i = start;
    if (end - start == 3 and v.tokens.tags[i + 1] == .semi and v.tokens.tags[i + 2] == .int_lit) {
        const n = try integer(v.word(i + 2));
        if (n +| out.items.len > 16 * 1024 * 1024) return error.ByteRepeatLimit;
        try out.appendNTimes(a, try byte(v, i), @intCast(n));
        return;
    }
    while (i < end) {
        try out.append(a, try byte(v, i));
        i += 1;
        if (i == end) break;
        if (v.tokens.tags[i] != .comma) return error.ExpectedComma;
        i += 1;
    }
}

fn concat(a: A, v: tt.View, start: u32, end: u32, bytes: bool) ![]const u8 {
    const tags = v.tokens.tags;
    var out: Bytes = .empty;
    var i = start;
    while (i < end) {
        if (!bytes and tags[i] == .minus) {
            i += 1;
            if (i == end or (tags[i] != .int_lit and tags[i] != .float_lit)) return error.ExpectedNumber;
            try out.append(a, '-');
        }
        const word = v.word(i);
        if (bytes) switch (tags[i]) {
            .byte_lit => try out.append(a, try byte(v, i)),
            .byte_str_lit, .raw_byte_str_lit => try out.appendSlice(a, try lexer.unescapeStringLit(a, word, @fromBackingInt(@backingInt(tags[i])))),
            .l_bracket => {
                const close = v.mate[i];
                if (close <= i or close >= end) return error.InvalidDelimiter;
                try byteArray(a, v, &out, i + 1, close);
                i = close;
            },
            else => return error.ExpectedByteLiteral,
        } else switch (tags[i]) {
            .str_lit, .raw_str_lit => try out.appendSlice(a, try decode(a, v, i)),
            .char_lit => {
                const cp = lexer.charValue(word) orelse return error.InvalidCharacter;
                var buf: [4]u8 = undefined;
                const n = try std.unicode.utf8Encode(@intCast(cp), &buf);
                try out.appendSlice(a, buf[0..n]);
            },
            .kw_true, .kw_false => try out.appendSlice(a, word),
            .int_lit => try out.print(a, "{d}", .{try integer(word)}),
            .float_lit => {
                var len = word.len;
                for ([_][]const u8{ "f16", "f32", "f64", "f128" }) |suffix| {
                    if (std.mem.endsWith(u8, word, suffix)) {
                        len -= suffix.len;
                        break;
                    }
                }
                for (word[0..len]) |ch| if (ch != '_') {
                    try out.append(a, ch);
                };
            },
            else => return error.ExpectedLiteral,
        }
        i += 1;
        if (i == end) break;
        if (tags[i] != .comma) return error.ExpectedComma;
        i += 1;
    }
    return out.items;
}

fn stringify(a: A, v: tt.View, start: u32, end: u32) ![]const u8 {
    var out: Bytes = .empty;
    var i = start;
    const tags = v.tokens.tags;
    while (i < end) : (i += 1) {
        const tag = tags[i];
        if (i > start) {
            const prev = tags[i - 1];
            const attached = if (v.tokens.starts) |s| s[i] - s[i - 1] == v.word(i - 1).len + @as(usize, if (prev == .raw_ident) 2 else 0) else v.origin(i - 1).joint or switch (tag) {
                .r_paren, .r_bracket, .comma, .semi, .dot, .colon_colon, .question => true,
                .l_paren => @import("../syntax/tokens.zig").isIdentLike(prev) or prev == .bang,
                else => prev == .l_paren or prev == .l_bracket or prev == .dot or prev == .colon_colon,
            };
            if (!attached) try out.append(a, ' ');
        }
        if (tag == .raw_ident) try out.appendSlice(a, "r#");
        const word = v.word(i);
        if (word.len == 0) return error.MissingTokenSpelling;
        try out.appendSlice(a, word);
    }
    return out.items;
}

test "rust.names builtin values, selected token origins and unsupported lowering" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const opts: Options = .{
        .env = &.{.{ .key = "key", .value = "β" }},
        .source = "x\nβ ",
        .offset = 5,
        .module = "a::b",
        .file = "x.rs",
        .read = struct {
            fn load(_: A, path: []const u8) anyerror![]const u8 {
                if (!std.mem.endsWith(u8, path, "msg")) return error.BadPath;
                return "ok";
            }
        }.load,
    };
    const cases = [_]struct { []const u8, []const u8, []const u8 }{
        .{ "concat", "\"abcd\", 0x10u8, true, 'β', -42,", "\"abcd16trueβ-42\"" },
        .{ "concat_bytes", "b\"ab\", b'c', [0x44, 255], [33; 2]", "b\"abcD\\xff!!\"" },
        .{ "stringify", "a::b(r#type, x)", "\"a::b(r#type, x)\"" },
        .{ "env", "\"key\"", "\"β\"" },
        .{ "cfg_select", "any() => { disabled } _ => { enabled }", "enabled" },
        .{ "column", "", "3u32" },
        .{ "line", "", "2u32" },
        .{ "module_path", "", "\"a::b\"" },
        .{ "include_str", "\"msg\"", "\"ok\"" },
        .{ "include_bytes", "\"msg\"", "b\"ok\"" },
        .{ "include", "\"msg\"", "ok" },
    };
    for (cases) |case| {
        const view = try tt.lex(a, symbols, case[1], .rust2021);
        const out = try run(a, case[0], view, 0, @intCast(view.tokens.tags.len - 1), opts);
        try t.expectEqual(2, out.tags.len);
        try t.expectEqualStrings(case[2], symbols.get(out.text[0]));
        if (std.mem.eql(u8, case[0], "cfg_select")) try t.expectEqual(view.origin(10), out.origin.?[0]);
    }
    const empty = try tt.lex(a, symbols, "", .rust2024);
    try t.expectError(error.UnsupportedBuiltin, run(a, "unknown", empty, 0, 0, opts));
    const arg = try tt.lex(a, symbols, "\"{}\"", .rust2024);
    try t.expectError(error.FormatArgumentsLowering, run(a, "format_args", arg, 0, 1, opts));
}
