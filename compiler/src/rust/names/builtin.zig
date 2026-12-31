//! Dispatch only after resolution to a declaration carrying rustc_builtin_macro.
//! The key is the attribute's argument, or the declared name for a bare attribute.
const std = @import("std");
const tt = @import("tt.zig");
const ids = @import("../ids.zig");
const cfg = @import("cfg.zig");
const input = @import("builtin/input.zig");
const reach = @import("../package/reach.zig");
pub const State = input.State;
pub const deferred = @import("builtin/derive.zig").deferred;
pub const attributes = @import("builtin/derive.zig").attributes;
pub const expression = input.expression;
const lexer = @import("../syntax/lexer.zig");
const Tokens = tokens.Tokens;
const Tag = tokens.Tag;
const A = std.mem.Allocator;
const tokens = @import("../syntax/tokens.zig");
const mem = std.mem;
const meta = std.meta;
const testing = std.testing;
const Bytes = std.ArrayList(u8);

pub const Env = struct { key: []const u8, value: []const u8 };
pub const Options = struct {
    cfg: cfg.Set = .{},
    needs: *cfg.Needs,
    file: ?[]const u8 = null,
    included: ?*input.Included = null,
    module: ?[]const u8 = null,
    read: ?@import("modules.zig").Read = null,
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
    const key = if (mem.eql(u8, name, "unreachable"))
        Key.unreachable_
    else
        meta.stringToEnum(Key, name) orelse return error.UnsupportedBuiltin;
    if (start > end or end >= v.tokens.tags.len) return error.InvalidArguments;
    const tags = v.tokens.tags;
    const last = if (end > start and tags[end - 1] == .comma) end - 1 else end;
    switch (key) {
        .assert,
        .core_panic,
        .std_panic,
        .unreachable_,
        .@"asm",
        .naked_asm,
        .global_asm,
        => return error.RequiresExpansionContext,
        .cfg => {
            const yes = try cfg.eval(v, start, last, opts.cfg, opts.needs);
            return literal(a, v, start, if (yes) .kw_true else .kw_false, "");
        },
        .cfg_select => return select(a, v, start, end, opts.cfg, opts.needs),
        .concat, .concat_bytes => {
            const bytes = key == .concat_bytes;
            return string(a, v, start, try concat(a, v, start, end, bytes), bytes);
        },
        .stringify => return string(a, v, start, try stringify(a, v, start, end), false),
        .env, .option_env => return error.RequiresExpansionContext,
        .include, .include_bytes, .include_str => {
            if (last <= start or last - start != 1) return error.ExpectedLiteral;
            const path = try decode(a, v, start);
            const included = try input.readInclude(
                a,
                opts.read orelse return error.MissingReader,
                opts.file orelse return error.MissingLocation,
                path,
                key == .include_bytes,
            );
            if (opts.included) |dest| dest.* = included;
            if (key == .include) {
                return (try tt.lexInto(
                    a,
                    a,
                    v.symbols,
                    included.source,
                    v.tokens.editionAt(start),
                    .spelled,
                    included.file,
                )).tokens;
            }
            return string(a, v, start, included.source, key == .include_bytes);
        },
        .module_path => {
            if (start != end) return error.UnexpectedArguments;
            return string(a, v, start, opts.module orelse return error.MissingModule, false);
        },
        .line, .column, .file => return error.RequiresExpansionContext,
        .pattern_type => return input.pattern(a, v, start, end),
        .format_args, .format_args_nl, .const_format_args, .compile_error => return error.RequiresExpansionContext,
    }
}

/// Compiler-written syntax follows Rust ownership rules. Keep hygiene, and leave
/// each copied operand alone: Tokens.editionAt reads its own origin.
pub fn generatedOrigin(v: tt.View, at: u32) Tokens.Origin {
    var o = v.origin(at);
    if (@import("../edition.zig").enabled(.modes, o.edition)) o.edition = .blaze;
    return o;
}

pub fn generated(a: A, v: tt.View, at: u32, source: []const u8) !Tokens {
    return generatedAt(a, v, generatedOrigin(v, at), source);
}

pub fn generatedAt(a: A, v: tt.View, origin: Tokens.Origin, source: []const u8) !Tokens {
    const out = try tt.lex(a, v.symbols, source, origin.edition);
    const origins = try a.alloc(Tokens.Origin, out.tokens.tags.len);
    for (origins, 0..) |*o, i| {
        o.* = origin;
        o.joint = out.origin(@intCast(i)).joint;
    }
    return .{
        .tags = out.tokens.tags,
        .text = out.tokens.text,
        .edition = origin.edition,
        .origin = .{ .loose = origins },
        .blaze_file = false,
    };
}

fn literal(a: A, v: tt.View, at: u32, tag: Tag, text: []const u8) !Tokens {
    // The caller could have written this string, so it keeps their edition.
    const o = v.origin(at);
    const sym: ids.Symbol = try v.symbols.intern(text);
    return .{
        .tags = try a.dupe(Tag, &.{ tag, .eof }),
        .text = .{ .all = try a.dupe(ids.Symbol, &.{ sym, .empty }) },
        .origin = .{ .loose = try a.dupe(Tokens.Origin, &.{ o, o }) },
        .edition = o.edition,
        .blaze_file = false,
    };
}

fn string(a: A, v: tt.View, at: u32, raw: []const u8, bytes: bool) !Tokens {
    return literal(a, v, at, if (bytes) .byte_str_lit else .str_lit, try quote(a, raw, bytes));
}

pub fn quote(a: A, raw: []const u8, bytes: bool) ![]const u8 {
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
            const close = v.mate(i);
            if (close <= i or close >= end) return error.InvalidDelimiter;
            i = close;
        }
    }
    return i;
}

fn select(a: A, v: tt.View, start: u32, end: u32, set: cfg.Set, needs: *cfg.Needs) !Tokens {
    const tags = v.tokens.tags;
    var from: ?u32 = null;
    var to: u32 = 0;
    var i = start;
    while (i < end) {
        const arrow = try stop(v, i, end, .fat_arrow);
        if (arrow == i or arrow == end or arrow + 1 == end) return error.InvalidCfgArm;
        const wildcard = arrow == i + 1 and mem.eql(u8, v.word(i), "_");
        const active = wildcard or try cfg.eval(v, i, arrow, set, needs);
        i = arrow + 1;
        const block = tags[i] == .l_brace;
        const close = if (block) v.mate(i) else blk: {
            var parsed = try @import("../syntax/parse.zig").parse(a, &v.tokens, .arm_expr, i);
            defer parsed.tree.deinit(a);
            if (parsed.tree.faults().len != 0 or parsed.end > end) return error.InvalidCfgArmExpression;
            break :blk parsed.end;
        };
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
    v.tokens.text.copy(text[0..n], first);
    for (origins, first..) |*o, j| o.* = v.origin(@intCast(j));
    out[n] = .eof;
    text[n] = .empty;
    return .{
        .tags = out,
        .text = .{ .all = text },
        .origin = .{ .loose = origins },
        .edition = v.tokens.edition,
        .blaze_file = v.tokens.blaze_file,
    };
}

const scale = @import("../syntax/scale.zig");

fn integer(text: []const u8) !u128 {
    if (try scale.parse(text)) |value| return value;
    var n = text.len;
    for ([_][]const u8{
        "u8",
        "u16",
        "u32",
        "u64",
        "u128",
        "usize",
        "i8",
        "i16",
        "i32",
        "i64",
        "i128",
        "isize",
    }) |suffix| {
        if (mem.endsWith(u8, text, suffix)) {
            n -= suffix.len;
            break;
        }
    }
    return std.fmt.parseInt(u128, mem.trimEnd(u8, text[0..n], "_"), 0);
}

fn byte(v: tt.View, i: u32) !u8 {
    const raw = v.word(i);
    return switch (v.tokens.tags[i]) {
        .byte_lit => std.math.cast(u8, lexer.charValue(raw) orelse return error.InvalidByte) orelse error.InvalidByte,
        .int_lit, .float_lit => std.math.cast(u8, try integer(raw)) orelse error.InvalidByte,
        else => error.InvalidByte,
    };
}

fn byteArray(a: A, v: tt.View, out: *Bytes, start: u32, end: u32) !void {
    var i = start;
    if (end - start == 3 and
        v.tokens.tags[i + 1] == .semi and
        (v.tokens.tags[i + 2] == .int_lit or v.tokens.tags[i + 2] == .float_lit))
    {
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
            .byte_str_lit, .raw_byte_str_lit => try out.appendSlice(
                a,
                try lexer.unescapeStringLit(a, word, @fromBackingInt(@backingInt(tags[i]))),
            ),
            .l_bracket => {
                const close = v.mate(i);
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
            .float_lit => if (try scale.parse(word)) |value| {
                try out.print(a, "{d}", .{value});
            } else {
                var len = word.len;
                for ([_][]const u8{ "f16", "f32", "f64", "f128" }) |suffix| {
                    if (mem.endsWith(u8, word, suffix)) {
                        len -= suffix.len;
                        break;
                    }
                }
                for (word[0..len]) |ch| {
                    if (ch != '_') {
                        try out.append(a, ch);
                    }
                }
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

/// As rustc prints tokens, but on one line.
pub fn stringify(a: A, v: tt.View, start: u32, end: u32) ![]const u8 {
    var out: Bytes = .empty;
    const tags = v.tokens.tags;
    // Invisible delimiters print nothing, so the token before may be further back.
    var last: ?u32 = null;
    var i = start;
    while (i < end) : (i += 1) {
        const tag = tags[i];
        if (tag == .open_none or tag == .close_none) continue;
        if (last) |p| if (spaced(v, p, i)) try out.append(a, ' ');
        last = i;
        if (tag == .raw_ident) try out.appendSlice(a, "r#");
        const word = v.word(i);
        if (word.len == 0) return error.MissingTokenSpelling;
        try out.appendSlice(a, word);
    }
    return out.items;
}

/// Whether a space is printed between two tokens that follow each other.
fn spaced(v: tt.View, p: u32, i: u32) bool {
    const prev = v.tokens.tags[p];
    const tag = v.tokens.tags[i];
    // Inside braces the opening one decides for both ends.
    if (prev == .l_brace) return tag != .r_brace and v.origin(p).spacing != .joined;
    if (tag == .r_brace) return v.origin(v.mate(i)).spacing != .joined;
    if (prev == .l_paren or prev == .l_bracket or tag == .r_paren or tag == .r_bracket) return false;
    const origin = v.origin(p);
    if (origin.spacing == .joined) return false;
    const name = tokens.isIdentLike(prev) and
        (prev != .kw_gen or @backingInt(origin.edition) < @backingInt(@TypeOf(origin.edition).rust2024));
    if (prev == .dot) return tt.punctuation(tag);
    return switch (tag) {
        .comma, .semi, .dot => tt.punctuation(prev),
        .bang => !name,
        .l_paren => origin.spacing == .captured or !(name or prev == .kw_fn or prev == .kw_Self or prev == .kw_pub),
        .l_bracket => prev != .pound,
        else => prev != .dollar or !tt.ident(tag),
    };
}

test "rust.builtin values, selected token origins and expansion context" {
    const t = testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    var needs: cfg.Needs = .{};
    const opts: Options = .{
        .needs = &needs,
        .module = "a::b",
        .file = "x.rs",
        .read = struct {
            fn load(_: A, path: []const u8) anyerror![]const u8 {
                if (!mem.endsWith(u8, path, "msg")) return error.BadPath;
                return "ok";
            }
        }.load,
    };
    const cases = [_]struct { []const u8, []const u8, []const u8 }{
        .{ "concat", "\"abcd\", 0x10u8, true, 'β', -42,", "\"abcd16trueβ-42\"" },
        .{ "concat", "10k, -1.5k, 2MiB", "\"10000-15002097152\"" },
        .{ "concat_bytes", "[0.065k; 0.002k]", "b\"AA\"" },
        .{ "concat_bytes", "b\"ab\", b'c', [0x44, 255], [33; 2]", "b\"abcD\\xff!!\"" },
        .{ "stringify", "a::b(r#type, x)", "\"a::b(r#type, x)\"" },
        .{ "cfg_select", "any() => { disabled } _ => { enabled }", "enabled" },
        .{ "module_path", "", "\"a::b\"" },
        .{ "include_str", "\"msg\"", "\"ok\"" },
        .{ "include_bytes", "\"msg\"", "b\"ok\"" },
        .{ "include", "\"msg\"", "ok" },
    };
    for (cases) |case| {
        const view = try tt.lex(a, symbols, case[1], .rust2021);
        const out = try run(a, case[0], view, 0, @intCast(view.tokens.tags.len - 1), opts);
        try t.expectEqual(2, out.tags.len);
        try t.expectEqualStrings(case[2], symbols.get(out.text.at(0)));
        if (mem.eql(u8, case[0], "cfg_select")) try t.expectEqual(view.origin(10), out.origin.at(0));
    }
    // An arm that ends with a block needs no comma.
    for ([_][]const u8{ "any() => if a { b } else { c } _ => d", "any() => match a {} all() => d, _ => e" }) |text| {
        const view = try tt.lex(a, symbols, text, .rust2021);
        const out = try run(a, "cfg_select", view, 0, @intCast(view.tokens.tags.len - 1), opts);
        try t.expectEqual(2, out.tags.len);
        try t.expectEqualStrings("d", symbols.get(out.text.at(0)));
    }
    const open = try tt.lex(a, symbols, "any() => a _ => d", .rust2021);
    try t.expectError(
        error.InvalidCfgArmExpression,
        run(a, "cfg_select", open, 0, @intCast(open.tokens.tags.len - 1), opts),
    );
    const empty = try tt.lex(a, symbols, "", .rust2024);
    try t.expectError(error.UnsupportedBuiltin, run(a, "unknown", empty, 0, 0, opts));
    const arg = try tt.lex(a, symbols, "\"{}\"", .rust2024);
    try t.expectError(error.RequiresExpansionContext, run(a, "format_args", arg, 0, 1, opts));
}

const Crate = @import("crate.zig").Crate;
const Place = @import("defs.zig").Place;

fn lang(c: *const Crate, word: []const u8) ?ids.Def {
    for (c.langItems()) |item| if (mem.eql(u8, c.text(item.name), word)) return item.def;
    return null;
}

pub fn moduleName(c: *const Crate, scope: ids.Def) ![]const u8 {
    var parts: std.ArrayList([]const u8) = .empty;
    var d = scope;
    while (d != ids.Def.none) : (d = c.column(d, .parent)) {
        if (c.column(d, .kind) == .module) {
            try parts.append(c.work, c.text(c.column(d, .name)));
        }
    }
    mem.reverse([]const u8, parts.items);
    return mem.join(c.a, "::", parts.items);
}

pub fn expand(c: *Crate, h: *const Crate, scope: ids.Def, name: []const u8, p: Place, start: u32, end: u32) !Tokens {
    return expandInner(c, h, scope, name, p, start, end) catch |err| {
        switch (err) {
            error.EagerRecursionLimit => try c.fault(p, .recursion_limit, name),
            // The script ran for checking only, and that can skip what it makes for the crate.
            error.FileNotFound, error.UndefinedEnvironmentVariable => {
                if (c.unkeyed.without.len == 0) return err;
                try c.fault(p, .missing_library, try mem.join(c.a, ", ", c.unkeyed.without));
            },
            else => try c.fault(p, .refused_file, reach.why(err) orelse return err),
        }
        return error.BuiltinReported;
    };
}

fn expandInner(c: *Crate, h: *const Crate, scope: ids.Def, name: []const u8, p: Place, start: u32, end: u32) !Tokens {
    const v = c.view(p.buffer);
    var at = p;
    while (!c.texts.contains(at.buffer)) at = c.sources()[@backingInt(at.buffer)].from.call;
    const loc = c.texts.getPtr(at.buffer).?;
    const key = if (mem.eql(u8, name, "unreachable"))
        Key.unreachable_
    else
        meta.stringToEnum(Key, name) orelse return @import("builtin/special.zig").expand(c, p, name, start, end);
    const target = try c.nextBuffer();
    var needs: cfg.Needs = .{};
    var options: Options = .{ .cfg = c.unkeyed.cfg, .needs = &needs, .file = loc.file, .read = c.options.read };
    if (key == .module_path) options.module = try moduleName(c, c.table.enclosingModule(c.scope(scope)));
    switch (key) {
        .line, .column, .file => {
            if (start != end) return error.UnexpectedArguments;
            const n = try input.location(c, p.buffer, @backingInt(c.ast(p.buffer).token(p.node)), name);
            if (key == .file) return string(c.work, v, start, n, false);
            return literal(c.work, v, start, .int_lit, try mem.concat(c.work, u8, &.{ n, "u32" }));
        },
        .compile_error => {
            const last = if (end > start and v.tokens.tags[end - 1] == .comma) end - 1 else end;
            try c.fault(p, .compile_error, try input.message(c, scope, p, v, start, last));
            return error.BuiltinReported;
        },
        .assert,
        .core_panic,
        .std_panic,
        .unreachable_,
        .@"asm",
        .naked_asm,
        .global_asm,
        .format_args,
        .format_args_nl,
        .const_format_args,
        => return input.expand(c, h, scope, p, key, start, end, target),
        else => {},
    }
    if (key == .include or key == .include_str or key == .include_bytes) {
        const last = if (start < end and v.tokens.tags[end - 1] == .comma) end - 1 else end;
        // The text of an included file is a file of the crate from here on.
        const a = if (key == .include) c.a else c.work;
        var included: input.Included = undefined;
        options.included = &included;
        const result = if (last > start + 1) blk: {
            const path = try input.message(c, scope, p, v, start, last);
            const file_arg = try string(c.work, v, start, path, false);
            break :blk try run(a, name, try tt.index(c.work, c.symbols, file_arg, p.buffer), 0, 1, options);
        } else try run(a, name, v, start, end, options);
        try c.raw.append(c.a, if (key == .include) included.file else try c.a.dupe(u8, included.file));
        if (key == .include) try c.texts.put(c.a, target, try .of(c.a, included.file, included.source));
        return result;
    }
    if (key == .concat) return string(c.work, v, start, try input.join(c, scope, p, v, start, end, 0), false);
    if (key == .env or key == .option_env) {
        const resolved = try input.variable(c, scope, p, v, start, end, 0, key == .option_env);
        if (key == .env) return string(c.work, v, start, try resolved.required(c, p), false);
        const variant = lang(h, if (resolved.value == null) "None" else "Some") orelse return error.MissingLanguageItem;
        const source = if (resolved.value) |value|
            try std.fmt.allocPrint(c.work, "__variant({s})", .{try quote(c.work, value, false)})
        else
            "__variant::<&'static str>";
        const result = try generated(c.work, v, start, source);
        const row = h.row(variant);
        if (h.table.resolve(row.parent, .values, &.{row.name}, .scope)) |res| {
            if (res.unresolved != 0 or res.res != .def) return error.MissingConstructor;
            const child = res.res.def;
            if (h.column(child, .kind) != .constructor) return error.MissingConstructor;
            try c.direct.put(c.a, .{ .buffer = target, .token = 0 }, child);
            return result;
        }
        return error.MissingConstructor;
    }
    const out = try run(c.work, name, v, start, end, options);
    try c.gate(p, &needs);
    return out;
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
            \\#[derive(Dup,Same)] struct Names {__Packed:u8,__Return:u16}
            \\#[derive(Dup)] enum Choice {__Fmt,__Disc(u8)}
            \\struct Outcome;
            \\#[rustc_diagnostic_item="Formatter"] struct Sink<'a>(&'a ());
            \\#[rustc_diagnostic_item="Debug"] trait Inspect {fn show(&self,s:&mut Sink<'_>)->Outcome;}
            \\trait Other {}
            \\impl<'a> Sink<'a> {
            \\    fn wrong(&mut self,n:&str,v:&[&dyn Other])->Outcome {Outcome}
            \\    fn positional(&mut self,n:&str,v:&[&dyn Inspect])->Outcome {Outcome}
            \\    fn named(&mut self,n:&str,k:&[&str],v:&[&dyn Inspect])->Outcome {Outcome}
            \\}
            \\#[rustc_builtin_macro(Debug)] pub macro Show($t:item){}
            \\#[derive(Show)] struct Report(u8);
            \\#[lang="panic"] fn fail(x:&str)->!{loop{}}
            \\#[lang="panic_fmt"] fn report(x:&str)->!{loop{}}
            \\#[rustc_builtin_macro(assert)] macro_rules! check {()=>{}}
            \\#[rustc_builtin_macro(core_panic)] macro_rules! abort {()=>{}}
            \\#[rustc_builtin_macro(compile_error)] macro_rules! reject {()=>{}}
            \\fn f(v:u32){check!(v!=0,"oops {v}");abort!("oops {}",v);abort!("{}",v,);check!(v!=0,"{}",g::<u8,u8>(v))}
            \\fn g<A,B>(v:u32)->u32{v}
            \\#[lang="panic_display"] fn show(x:&u32)->!{loop{}}
            \\reject!("diagnostic");
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const c = try @import("crate.zig").build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "src/lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    });
    for (c.faults()) |f| if (f.code != .compile_error) std.debug.print("{s}: {s}\n", .{ @tagName(f.code), f.text });
    try testing.expectEqual(1, c.faults().len);
    try testing.expectEqualStrings("diagnostic", c.faults()[0].text);
    try testing.expectEqual(2, c.builtins.inputs.count());
    try testing.expectEqual(13, mem.countScalar(@import("defs.zig").Kind, c.rows.items(.kind), .impl));
    const field = try c.intern("__Packed");
    var copies: usize = 0;
    for (c.sources(), 0..) |src, buffer| {
        if (src.from != .call) continue;
        for (0..src.tokens.text.len()) |i| {
            if (src.tokens.text.at(i) != field or
                c.direct.contains(.{ .buffer = @fromBackingInt(@as(u32, @intCast(buffer))), .token = @intCast(i) }))
            {
                continue;
            }
            const span = src.tokens.origin.at(i).span;
            try testing.expectEqual(field, c.view(span.buffer).tokens.text.at(span.token));
            copies += 1;
        }
    }
    try testing.expectEqual(4, copies);
}

pub const attribute = @import("builtin/attributes.zig").attribute;

test "rust.builtin every builtin macro that the library declares has a key" {
    const t = testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // The library of this checkout.
    var dir = std.Io.Dir.cwd().openDir(t.io, "../library", .{ .iterate = true }) catch |err|
        return if (err == error.FileNotFound) error.SkipZigTest else err;
    defer dir.close(t.io);
    var walk = try dir.walk(a);
    var count: usize = 0;
    var missing: usize = 0;
    while (try walk.next(t.io)) |entry| {
        if (entry.kind != .file or !mem.endsWith(u8, entry.path, ".rs")) continue;
        const text = try dir.readFileAlloc(t.io, entry.path, t.allocator, .limited(16 << 20));
        defer t.allocator.free(text);
        const mark = "#[rustc_builtin_macro";
        var lines = mem.splitScalar(u8, text, '\n');
        while (lines.next()) |line| {
            const given = mem.cutPrefix(u8, mem.trimStart(u8, line, " "), mark) orelse continue;
            const name = if (given[0] == '(')
                given[1..mem.findAny(u8, given, ",)").?]
            else name: while (lines.next()) |next| {
                try t.expect(mem.find(u8, next, mark) == null);
                for ([_][]const u8{ "macro_rules! ", "macro " }) |word| {
                    const at = mem.find(u8, next, word) orelse continue;
                    const after = next[at + word.len ..];
                    if (mem.trim(u8, next[0..at], " ").len != 0 and !mem.endsWith(u8, next[0..at], "pub ")) continue;
                    break :name after[0 .. mem.findAny(u8, after, " ({") orelse after.len];
                }
            } else return error.AttributeWithoutMacro;
            count += 1;
            const known = meta.stringToEnum(Key, name) != null or mem.eql(u8, name, "unreachable") or
                meta.stringToEnum(@import("builtin/derive.zig").Key, name) != null or
                meta.stringToEnum(@import("builtin/attributes.zig").Key, name) != null or
                meta.stringToEnum(@import("builtin/special.zig").Key, name) != null or
                // Only the older compiler has it.
                mem.eql(u8, name, "blaze_unreachable");
            if (known) continue;
            missing += 1;
            std.debug.print("library/{s}: no key for the builtin macro {s}\n", .{ entry.path, name });
        }
    }
    try t.expect(count > 60);
    try t.expectEqual(0, missing);
}
