//! Dispatch only after resolution to a declaration carrying rustc_builtin_macro.
//! The key is the attribute's argument, or the declared name for a bare attribute.
const std = @import("std");
const tt = @import("tt.zig");
const ids = @import("../ids.zig");
const cfg = @import("cfg.zig");
const input = @import("builtin/input.zig");
pub const State = input.State;
pub const deferred = @import("builtin/derive.zig").deferred;
pub const attributes = @import("builtin/derive.zig").attributes;
pub const expression = input.expression;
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
    included: ?*input.Included = null,
    source: ?[]const u8 = null,
    offset: ?u32 = null,
    module: ?[]const u8 = null,
    read: ?@import("modules.zig").Read = null,
    /// Absolute paths obtained from language items.
    some_path: ?[]const u8 = null,
    none_path: ?[]const u8 = null,
};

const Key = enum {
    assert,
    core_panic,
    std_panic,
    unreachable_,
    @"asm",
    naked_asm,
    global_asm,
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
    pattern_type,
};

pub fn run(a: A, name: []const u8, v: tt.View, start: u32, end: u32, opts: Options) !Tokens {
    const key = if (std.mem.eql(u8, name, "unreachable")) Key.unreachable_ else std.meta.stringToEnum(Key, name) orelse return error.UnsupportedBuiltin;
    if (start > end or end >= v.tokens.tags.len) return error.InvalidArguments;
    const tags = v.tokens.tags;
    const last = if (end > start and tags[end - 1] == .comma) end - 1 else end;
    switch (key) {
        .assert, .core_panic, .std_panic, .unreachable_, .@"asm", .naked_asm, .global_asm => return error.RequiresExpansionContext,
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
                if (opts.included) |dest| dest.* = .{ .file = abs, .source = contents };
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
        .pattern_type => return input.pattern(a, v, start, end),
        .format_args, .format_args_nl, .const_format_args, .compile_error => return error.RequiresExpansionContext,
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

pub fn decode(a: A, v: tt.View, i: u32) ![]const u8 {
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

pub fn concat(a: A, v: tt.View, start: u32, end: u32, bytes: bool) ![]const u8 {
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

pub fn stringify(a: A, v: tt.View, start: u32, end: u32) ![]const u8 {
    var out: Bytes = .empty;
    var i = start;
    const tags = v.tokens.tags;
    while (i < end) : (i += 1) {
        const tag = tags[i];
        if (tag == .open_none or tag == .close_none) continue;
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

test "rust.builtin values, selected token origins and expansion context" {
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
    try t.expectError(error.RequiresExpansionContext, run(a, "format_args", arg, 0, 1, opts));
}

const Crate = @import("crate.zig").Crate;
const Place = @import("defs.zig").Place;

fn lang(c: *const Crate, comptime word: []const u8) ?ids.Def {
    for (c.langItems()) |item| if (std.mem.eql(u8, c.text(item.name), word)) return item.def;
    return null;
}

fn moduleName(c: *const Crate, scope: ids.Def) ![]const u8 {
    var parts: std.ArrayList([]const u8) = .empty;
    var d = scope;
    while (d != ids.Def.none) : (d = c.row(d).parent) if (c.row(d).kind == .module) {
        try parts.append(c.a, c.text(c.row(d).name));
    };
    std.mem.reverse([]const u8, parts.items);
    return std.mem.join(c.a, "::", parts.items);
}

pub fn expand(c: *Crate, h: *const Crate, scope: ids.Def, name: []const u8, p: Place, start: u32, end: u32) !Tokens {
    const v = c.view(p.buffer);
    var at = p;
    while (!c.builtins.files.contains(at.buffer) and c.sources()[@backingInt(at.buffer)].from == .call) at = c.sources()[@backingInt(at.buffer)].from.call;
    const file = c.sources()[@backingInt(at.buffer)];
    const loc = c.builtins.files.get(at.buffer) orelse input.Included{ .file = file.from.file, .source = c.data.items[@backingInt(at.buffer)].src };
    const key = if (std.mem.eql(u8, name, "unreachable")) Key.unreachable_ else std.meta.stringToEnum(Key, name) orelse return @import("builtin/special.zig").expand(c, p, name, start, end);
    const target: ids.Buffer = @fromBackingInt(@as(u32, @intCast(c.buffers.items.len)));
    var options: Options = .{ .cfg = c.options.cfg, .env = c.options.env, .file = loc.file, .source = loc.source, .offset = if (file.tokens.starts) |s| s[@backingInt(file.tree.token(at.node))] else null, .read = c.options.read };
    if (key == .cfg_select) return select(c.a, v, start, end, options.cfg) catch |err| {
        if (err != error.InvalidCfg) return err;
        try c.fault(p, .gap, try std.mem.concat(c.a, u8, &.{ "cfg_select: InvalidCfg in ", loc.file }));
        return error.BuiltinReported;
    };
    if (key == .module_path) options.module = try moduleName(c, scope);
    switch (key) {
        .compile_error => {
            const last = if (end > start and v.tokens.tags[end - 1] == .comma) end - 1 else end;
            try c.fault(p, .compile_error, try input.message(c, scope, v, start, last));
            return error.BuiltinReported;
        },
        .core_panic, .std_panic, .unreachable_, .@"asm", .naked_asm, .global_asm, .format_args, .format_args_nl, .const_format_args => return input.expand(c, h, scope, p, key, start, end, target),
        else => {},
    }
    if (key == .include or key == .include_str or key == .include_bytes) {
        const last = if (start < end and v.tokens.tags[end - 1] == .comma) end - 1 else end;
        var included: input.Included = undefined;
        if (key == .include) options.included = &included;
        const result = if (last > start + 1) blk: {
            const path = try input.message(c, scope, v, start, last);
            const file_arg = try string(c.a, v, start, path, false);
            break :blk try run(c.a, name, try tt.index(c.a, c.symbols, file_arg, p.buffer), 0, 1, options);
        } else try run(c.a, name, v, start, end, options);
        if (key == .include) try c.builtins.files.put(c.a, target, included);
        return result;
    }
    if (key == .concat) return string(c.a, v, start, try input.join(c, scope, v, start, end, 0), false);
    if (key == .assert) {
        const panic = lang(h, "panic") orelse return error.MissingLanguageItem;
        const result = assertion(c.a, v, start, end, c.row(panic).name) catch |err| {
            if (err == error.FormattedAssertion) return input.expand(c, h, scope, p, key, start, end, target);
            return err;
        };
        try c.direct.put(c.a, .{ .buffer = target, .token = @intCast(result.tags.len - 6) }, panic);
        return result;
    }
    if (key == .option_env) {
        const some = lang(h, "Some") orelse return error.MissingLanguageItem;
        const none = lang(h, "None") orelse return error.MissingLanguageItem;
        options.some_path = c.text(c.row(some).name);
        options.none_path = c.text(c.row(none).name);
        const result = try run(c.a, name, v, start, end, options);
        const variant = if (result.tags.len == 2) none else some;
        const row = h.row(variant);
        if (h.lookup(row.parent, .values, row.name)) |res| {
            const child = res.def;
            if (h.row(child).kind != .constructor) return error.MissingConstructor;
            try c.direct.put(c.a, .{ .buffer = target, .token = 0 }, child);
            return result;
        }
        return error.MissingConstructor;
    }
    return run(c.a, name, v, start, end, options);
}

// Preserve call-site hygiene in the predicate. The generated callee resolves
// directly to the language item, even when a local shadows its spelling.
fn assertion(a: A, v: tt.View, start: u32, end: u32, panic: ids.Symbol) !Tokens {
    if (start >= end) return error.MissingPredicate;
    const parsed = try @import("../syntax/parse.zig").parse(a, &v.tokens, .expr, start);
    if (parsed.tree.errors.items.len != 0 or parsed.end > end or parsed.end <= start) return error.InvalidPredicate;
    const stop_at = parsed.end;
    if (stop_at != end and (stop_at + 1 != end or v.tokens.tags[stop_at] != .comma)) return error.FormattedAssertion;
    const msg = try std.mem.concat(a, u8, &.{ "assertion failed: ", try stringify(a, v, start, stop_at) });
    const n: usize = stop_at - start;
    const tags = try a.alloc(Tag, n + 11);
    const text = try a.alloc(ids.Symbol, tags.len);
    const origin = try a.alloc(Tokens.Origin, tags.len);
    @memset(text, .empty);
    @memset(origin, v.origin(start));
    @memcpy(tags[0..3], &[_]Tag{ .kw_if, .bang, .l_paren });
    text[0] = try v.symbols.intern("if");
    @memcpy(tags[3..][0..n], v.tokens.tags[start..stop_at]);
    @memcpy(text[3..][0..n], v.tokens.text[start..stop_at]);
    for (origin[3..][0..n], start..) |*o, i| o.* = v.origin(@intCast(i));
    @memcpy(tags[3 + n ..], &[_]Tag{ .r_paren, .l_brace, .ident, .l_paren, .str_lit, .r_paren, .r_brace, .eof });
    text[n + 5] = panic;
    text[n + 7] = try v.symbols.intern(try quote(a, msg, false));
    return .{ .tags = tags, .text = text, .origin = origin, .edition = v.tokens.edition };
}

test "rust.builtin resolved aliases keep derive methods, user operands and program errors" {
    const fixture = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\#[rustc_diagnostic_item="Clone"] trait Duplicate {fn dup(&self)->Self;}
            \\#[rustc_diagnostic_item="Copy"] #[lang="copy"] trait Bitwise {}
            \\#[rustc_diagnostic_item="PartialEq"] trait Compare {fn same(&self,rhs:&Self)->bool;}
            \\#[lang="structural_peq"] trait Structural {}
            \\#[rustc_builtin_macro(Clone)] pub macro Dup($t:item){}
            \\#[rustc_builtin_macro(Copy)] pub macro Bits($t:item){}
            \\#[rustc_builtin_macro(PartialEq)] pub macro Same($t:item){}
            \\#[repr(packed)] #[derive(Dup,Bits,Same)] struct S<T>(T,u8);
            \\#[derive(Dup,Same)] enum E {A=5,B(u32)=1}
            \\#[lang="panic"] fn fail(x:&str)->!{loop{}}
            \\#[lang="panic_fmt"] fn report(x:&str)->!{loop{}}
            \\#[rustc_builtin_macro(assert)] macro_rules! check {()=>{}}
            \\#[rustc_builtin_macro(core_panic)] macro_rules! abort {()=>{}}
            \\#[rustc_builtin_macro(compile_error)] macro_rules! reject {()=>{}}
            \\fn f(v:u32){check!(v!=0,"oops {v}");abort!("oops {}",v)}
            \\reject!("diagnostic");
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const c = try @import("crate.zig").build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "sample", .file = "src/lib.rs", .read = fixture.read, .edition = .rust2024 });
    for (c.faults()) |f| if (f.code != .compile_error) std.debug.print("{s}: {s}\n", .{ @tagName(f.code), f.text });
    try std.testing.expectEqual(1, c.faults().len);
    try std.testing.expectEqualStrings("diagnostic", c.faults()[0].text);
    try std.testing.expectEqual(2, c.builtins.inputs.count());
    try std.testing.expectEqual(7, std.mem.countScalar(@import("defs.zig").Kind, c.rows.items(.kind), .impl));
}

pub fn attribute(c: *Crate, scope: ids.Def, place: Place, at: Place) !enum { keep, remove, ordinary } {
    if (c.proc(at) != null) return .ordinary;
    const t = c.ast(at.buffer);
    const attr = t.as(.attr, at.node);
    const q = t.as(.path, attr.path);
    if (q.segments.len == 0) return .ordinary;
    var small: [8]ids.Symbol = undefined;
    const path = Place{ .buffer = at.buffer, .node = attr.path };
    const seg = c.segments(path, if (q.segments.len <= small.len) &small else try c.a.alloc(ids.Symbol, q.segments.len));
    if (try @import("builtin/extra.zig").helper(c, scope, place, at)) return .keep;
    const res = c.table.resolve(scope, .macros, seg, q.global == .yes) orelse return .ordinary;
    if (res.unresolved != 0 or res.res != .def) return .ordinary;
    const d = res.res.def;
    const key = c.home(d).metadata.items[d.index].builtin orelse return .ordinary;
    const name = c.text(if (key == .empty) c.row(d).name else key);
    const kind = std.meta.stringToEnum(enum { @"test", bench, test_case, cfg_eval }, name) orelse return .ordinary;
    try c.record(path, res);
    if (attr.args.start != attr.args.end) try c.fault(at, .invalid_attribute, name);
    // Collection already applies nested cfg before derives run.
    if (kind == .cfg_eval) return .keep;
    for (c.options.cfg.flags) |flag| if (std.mem.eql(u8, flag, "test")) {
        if (kind != .test_case and t.tag(place.node) != .item_fn) try c.fault(at, .invalid_attribute, name);
        try c.builtins.tests.append(c.a, .{ .place = place, .kind = switch (kind) {
            .@"test" => .unit,
            .bench => .bench,
            .test_case => .case,
            .cfg_eval => unreachable,
        } });
        return .keep;
    };
    return .remove;
}

test "rust.builtin test collection follows attribute identity and cfg" {
    const fixture = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\#[rustc_builtin_macro(test)] pub macro sample($t:item){}
            \\#[rustc_builtin_macro(bench)] pub macro measure($t:item){}
            \\#[sample] fn a(){}
            \\#[measure] fn b(x:&mut u32){}
            \\#[cfg(any())] #[sample] fn c(){}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    for ([_]bool{ false, true }) |enabled| {
        const c = try @import("crate.zig").build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "sample", .file = "src/lib.rs", .read = fixture.read, .edition = .rust2024, .cfg = .{ .flags = if (enabled) &.{"test"} else &.{} } });
        try std.testing.expectEqual(0, c.faults().len);
        try std.testing.expectEqual(@as(usize, if (enabled) 2 else 0), c.builtins.tests.items.len);
    }
}
