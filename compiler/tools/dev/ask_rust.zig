//! The same for Rust and Blaze, which share one parser. A local may hide another here, so the uses are not told apart:
//! all that a word stands for in a function changes together, to a word that the function does not have. The tree says
//! which tokens are such uses. In a macro call and in the text of a format they are not told, so what is unclear there
//! is refused.
const std = @import("std");
const syntax = @import("rust_lexer");
const names = @import("ask_names.zig");
const edits = @import("tidy_edits.zig");
const ArrayList = std.ArrayList;
const testing = std.testing;
const Edition = @FieldType(syntax.Tokens, "edition");
const Edits = edits.Edits;
const Function = names.Function;
const Allocator = std.mem.Allocator;
const Index = syntax.tree.Index;
const mem = std.mem;
const S = []const u8;

/// Of the formatter.
const columns_max = 100;
/// No clearer name is shorter.
const length_useful = 4;

const Role = enum {
    /// A keyword, a sign, a literal, or a name that no local has: a field, a method, a type.
    other,
    local,
    /// In a macro call or an attribute.
    loose,
    /// A string that names locals between braces.
    text,
};

pub const File = struct {
    a: Allocator,
    source: S,
    tokens: syntax.Tokens,
    tree: syntax.tree.Tree,
    blaze: bool,
    lines: []const usize,
    /// Of an opening bracket, the one that closes it.
    mates: []const u32,
    roles: []Role,
    /// Tokens that bind a local.
    binds: std.DynamicBitSetUnmanaged,
    /// `x` that stands for `x: x`, and where the binding or value starts.
    short: std.AutoHashMapUnmanaged(u32, usize) = .empty,

    pub fn parse(a: Allocator, source: S, blaze: bool) !File {
        // The manifest has the edition. A file that parses in a newer one means the same there.
        const editions: []const Edition = if (blaze)
            &.{ .blaze2027, .blaze, .rust2024 }
        else
            &.{ .rust2024, .rust2021, .rust2015 };
        for (editions) |edition| {
            return parseAs(a, source, edition) catch |err| if (err == error.DoesNotParse) continue else return err;
        }
        return error.DoesNotParse;
    }

    fn parseAs(a: Allocator, source: S, edition: Edition) !File {
        const symbols = try a.create(syntax.Symbols);
        try symbols.init(a);
        const tokens = try syntax.lex(a, symbols, source, edition);
        const parsed = try syntax.parseFull(a, &tokens);
        if (parsed.tree.faults().len != 0) return error.DoesNotParse;
        const roles = try a.alloc(Role, tokens.tags.len);
        @memset(roles, .other);
        var f: File = .{
            .a = a,
            .source = source,
            .tokens = tokens,
            .tree = parsed.tree,
            .blaze = edition.isBlaze(),
            .lines = undefined,
            .mates = undefined,
            .roles = roles,
            .binds = try .initEmpty(a, tokens.tags.len),
        };
        f.lines = try f.linesOf();
        f.mates = try f.matesOf();
        try f.setRoles();
        return f;
    }

    fn startOf(f: File, token: u32) usize {
        return f.tokens.starts.?.at(token);
    }

    fn word(f: File, token: u32) S {
        return if (f.tokens.tags[token] == .ident) f.tokens.symbols.?.get(f.tokens.text.at(token)) else "";
    }

    fn linesOf(f: File) ![]const usize {
        const out = try f.a.alloc(usize, f.tokens.tags.len);
        var at: usize = 0;
        var line: usize = 0;
        for (out, 0..) |*slot, i| {
            const start = f.startOf(@intCast(i));
            line += mem.countScalar(u8, f.source[at..start], '\n');
            at = start;
            slot.* = line;
        }
        return out;
    }

    fn matesOf(f: File) ![]const u32 {
        const out = try f.a.alloc(u32, f.tokens.tags.len);
        var open: ArrayList(u32) = .empty;
        for (f.tokens.tags, out, 0..) |tag, *mate, i| {
            mate.* = @intCast(i);
            switch (tag) {
                .l_brace, .l_paren, .l_bracket => try open.append(f.a, @intCast(i)),
                .r_brace, .r_paren, .r_bracket => out[open.pop() orelse return error.DoesNotParse] = @intCast(i),
                else => {},
            }
        }
        return out;
    }

    fn node(f: *const File, i: usize) Index {
        _ = f;
        return @fromBackingInt(@as(u32, @intCast(i)));
    }

    fn setRoles(f: *File) !void {
        const tree = &f.tree;
        for (0..tree.len()) |i| {
            const n = f.node(i);
            switch (tree.tag(n)) {
                .pat_bind => {
                    const name = @backingInt(tree.as(.pat_bind, n).name);
                    f.roles[name] = .local;
                    f.binds.set(name);
                },
                .pat_field => {
                    const field = tree.as(.pat_field, n);
                    if (field.shorthand == .yes) {
                        try f.short.put(f.a, @backingInt(field.name), f.startOf(@backingInt(tree.token(field.pat))));
                    }
                },
                .expr_struct_field => {
                    const field = tree.as(.expr_struct_field, n);
                    const name = @backingInt(field.name);
                    if (field.shorthand == .yes) try f.short.put(f.a, name, f.startOf(name));
                },
                .expr_path => {
                    const path = tree.as(.expr_path, n).path;
                    if (tree.tag(path) != .path) continue;
                    const p = tree.as(.path, path);
                    if (p.global != .no or p.qself != .none or p.segments.len != 1) continue;
                    f.roles[@backingInt(tree.token(tree.list(p.segments)[0]))] = .local;
                },
                .from_source => f.roles[@backingInt(tree.as(.from_source, n).name)] = .local,
                .expr_text => f.roles[@backingInt(tree.token(n))] = .text,
                inline .expr_macro,
                .stmt_macro,
                .item_macro_call,
                .pat_macro,
                .ty_macro,
                .attr,
                .expr_builtin,
                => |tag| {
                    f.setLoose(tree.as(tag, n).args);
                },
                else => {},
            }
        }
    }

    fn setLoose(f: *File, range: syntax.tree.Range) void {
        for (@backingInt(range.start)..@backingInt(range.end)) |i| switch (f.tokens.tags[i]) {
            .ident => f.roles[i] = .loose,
            .str_lit, .raw_str_lit => f.roles[i] = .text,
            else => {},
        };
    }

    fn textOf(f: File, token: u32) S {
        return f.source[f.startOf(token)..][0..f.tokens.symbols.?.get(f.tokens.text.at(token)).len];
    }
};

const Words = std.StringHashMapUnmanaged(void);

pub fn functions(a: Allocator, f: *const File) ![]const Function {
    const tree = &f.tree;
    var out: ArrayList(Function) = .empty;
    const labels = try argumentNames(a, f);
    const shared = try sharedRanges(a, f);
    var done: u32 = 0;
    for (try inOrder(a, f)) |n| {
        const item = tree.as(.item_fn, n);
        const name = @backingInt(item.name);
        if (name < done or item.body == .none) continue;
        var body = @backingInt(tree.token(item.body));
        while (f.tokens.tags[body] != .l_brace) body += 1;
        const last = f.mates[body];
        done = last;
        var first = name;
        for (tree.list(item.attrs)) |attr| first = @min(first, @backingInt(tree.token(attr)));
        const place = for (shared) |range| {
            if (range.first < name and last < range.last) break range.kind;
        } else null;
        if (place == .tests) continue;

        var fixed: Words = .empty;
        if (f.blaze) {
            for (tree.list(item.params)) |param| {
                // A caller may write its name.
                if (tree.tag(param) != .param) continue;
                const pat = tree.as(.param, param).pat;
                if (pat == .none or tree.tag(pat) != .pat_bind) continue;
                const token = @backingInt(tree.as(.pat_bind, pat).name);
                const handed = if (item.using.unwrap()) |using| token > @backingInt(using) else false;
                if (item.vis != .none or place != null or handed or labels.contains(f.word(token))) {
                    try fixed.put(a, f.word(token), {});
                }
            }
        }
        var x: Function = .{
            .name = f.word(name),
            .line = f.lines[name] + 1,
            .first = first,
            .last = last,
            .unclear = &.{},
            .weight = 0,
        };
        var unclear: ArrayList(S) = .empty;
        var rooms: ArrayList(usize) = .empty;
        for (first..last) |i| {
            if (!f.binds.isSet(i)) continue;
            const token: u32 = @intCast(i);
            const word = f.word(token);
            if (word.len == 0 or word.len > names.length_max or word[0] == '_' or std.ascii.isUpper(word[0])) continue;
            if (fixed.contains(word)) continue;
            try fixed.put(a, word, {});
            const reach = reachOf(f, token, last);
            if (reach < names.reach_min) continue;
            const room = roomFor(f, word, first, last);
            if (room < length_useful) continue;
            x.weight += reach;
            try unclear.append(a, word);
            try rooms.append(a, room);
        }
        x.unclear = unclear.items;
        x.rooms = rooms.items;
        if (unclear.items.len != 0) try out.append(a, x);
    }
    return out.items;
}

/// The most lines between one binding of the word and its last use. The next binding is another local.
fn reachOf(f: *const File, first: u32, last: u32) usize {
    const word = f.word(first);
    var reach: usize = 0;
    var bound = first;
    for (first..last) |i| {
        const token: u32 = @intCast(i);
        if (f.roles[token] == .other or !mem.eql(u8, f.word(token), word)) continue;
        if (f.binds.isSet(token)) bound = token;
        reach = @max(reach, f.lines[token] - f.lines[bound]);
    }
    return reach;
}

/// How long a name can be before a line that has it gets too long. There is no formatter for every Blaze file yet.
fn roomFor(f: *const File, word: S, first: u32, last: u32) usize {
    var room: usize = columns_max;
    var line: usize = std.math.maxInt(usize);
    var uses: usize = 0;
    for (first..last) |i| {
        const token: u32 = @intCast(i);
        if (f.roles[token] == .other or !mem.eql(u8, f.word(token), word)) continue;
        uses = if (f.lines[token] == line) uses + 1 else 1;
        line = f.lines[token];
        const start = if (mem.findScalarLast(u8, f.source[0..f.startOf(token)], '\n')) |at| at + 1 else 0;
        const end = mem.findScalarPos(u8, f.source, start, '\n') orelse f.source.len;
        room = @min(room, word.len + (columns_max -| (end - start)) / uses);
    }
    return room;
}

pub fn question(x: Function, a: Allocator, f: *const File) !S {
    return names.ask(a, x, f.source[f.startOf(x.first) .. f.startOf(x.last) + 1]);
}

fn inOrder(a: Allocator, f: *const File) ![]const Index {
    var out: ArrayList(Index) = .empty;
    for (0..f.tree.len()) |i| if (f.tree.tag(f.node(i)) == .item_fn) try out.append(a, f.node(i));
    mem.sort(Index, out.items, f, struct {
        fn before(file: *const File, x: Index, y: Index) bool {
            return @backingInt(file.tree.as(.item_fn, x).name) < @backingInt(file.tree.as(.item_fn, y).name);
        }
    }.before);
    return out.items;
}

const Shared = struct { first: u32, last: u32, kind: enum { trait, tests } };

/// Traits and what implements them, whose parameters have the same names, and tests, which a check does not read.
fn sharedRanges(a: Allocator, f: *const File) ![]const Shared {
    var out: ArrayList(Shared) = .empty;
    for (0..f.tree.len()) |i| {
        const n = f.node(i);
        const first = @backingInt(f.tree.token(n));
        const kind: @FieldType(Shared, "kind") = switch (f.tree.tag(n)) {
            .item_trait => .trait,
            .item_impl => if (f.tree.as(.item_impl, n).trait == .none) continue else .trait,
            .item_mod => kind: {
                const word = f.word(@backingInt(f.tree.as(.item_mod, n).name));
                if (!mem.startsWith(u8, word, "test") and !mem.endsWith(u8, word, "tests")) continue;
                break :kind .tests;
            },
            else => continue,
        };
        var open = first;
        while (f.tokens.tags[open] != .l_brace and f.tokens.tags[open] != .semi) open += 1;
        const range: Shared = .{ .first = first, .last = f.mates[open], .kind = kind };
        // Tests come first, since a trait may be in them.
        if (kind == .tests) try out.insert(a, 0, range) else try out.append(a, range);
    }
    return out.items;
}

/// Every `name:` of a call or a record in the file.
fn argumentNames(a: Allocator, f: *const File) !Words {
    var out: Words = .empty;
    for (0..f.tree.len()) |i| {
        const n = f.node(i);
        if (f.tree.tag(n) != .expr_struct_field) continue;
        try out.put(a, f.word(@backingInt(f.tree.as(.expr_struct_field, n).name)), {});
    }
    return out;
}

/// Puts the new name in place of the old one. Nothing changes if it cannot be done.
pub fn rename(e: *Edits, f: *const File, x: Function, change: names.Rename) !void {
    try names.allowed(x, change);
    const symbols = try e.a.create(syntax.Symbols);
    try symbols.init(e.a);
    const alone = try syntax.lex(e.a, symbols, change.new, .blaze2027);
    if (alone.tags.len != 2 or alone.tags[0] != .ident) return error.NotAName;
    if (isTaken(f, x, change.new)) return error.NameTaken;
    const from = f.startOf(x.first);
    const to = f.startOf(x.last);
    for (e.list.items) |edit| {
        if (edit.start < from or edit.end > to) continue;
        if (mem.eql(u8, edit.text, change.new)) return error.NameTaken;
    }

    var mine: Edits = .{ .a = e.a };
    for (x.first..x.last) |i| {
        const token: u32 = @intCast(i);
        const start = f.startOf(token);
        if (f.roles[token] == .text) {
            try renameInText(&mine, f.textOf(token), start, change);
            continue;
        }
        if (!mem.eql(u8, f.word(token), change.old)) continue;
        switch (f.roles[token]) {
            .other => continue,
            .text => unreachable,
            .local => {},
            .loose => if (!try isLooseUse(f, token)) continue,
        }
        if (f.short.get(token)) |at| {
            const field = try std.fmt.allocPrint(e.a, "{s}: ", .{change.old});
            if (at == start) {
                try mine.replace(start, start + change.old.len, try mem.concat(e.a, u8, &.{ field, change.new }));
                continue;
            }
            try mine.insert(at, field);
        }
        try mine.replace(start, start + change.old.len, change.new);
    }
    try names.renameQuoted(&mine, f.source, from, to, change);
    const before = e.list.items.len;
    try e.list.appendSlice(e.a, mine.list.items);
    errdefer e.list.shrinkRetainingCapacity(before);
    try fits(e.a, e.list.items, f.source);
}

/// Whether a word in a macro call is the local. An error where it may be one or the other.
fn isLooseUse(f: *const File, token: u32) !bool {
    const tags = f.tokens.tags;
    const before = tags[token - 1];
    const after = tags[token + 1];
    if (before == .dot or before == .colon_colon or after == .colon_colon) return false;
    if (after == .colon or after == .eq or after == .fat_arrow or before == .dollar) return error.UnclearInMacro;
    const starts = before == .l_brace or before == .comma;
    const ends = after == .r_brace or after == .comma;
    // `S { x, y }` has fields here, and `f(x, y)` does not.
    if (starts and ends and isInBraces(f, token)) return error.UnclearInMacro;
    return true;
}

fn isInBraces(f: *const File, token: u32) bool {
    var i = token;
    while (i > 0) {
        i -= 1;
        switch (f.tokens.tags[i]) {
            .l_brace, .l_paren, .l_bracket => if (f.mates[i] > token) return f.tokens.tags[i] == .l_brace,
            else => {},
        }
    }
    return false;
}

/// `{x}`, `{x:?}` and `{x.y}` name a local. Any other use between braces is refused.
fn renameInText(e: *Edits, text: S, start: usize, change: names.Rename) !void {
    var i: usize = 0;
    while (mem.findScalarPos(u8, text, i, '{')) |open| {
        if (open + 1 < text.len and text[open + 1] == '{') {
            i = open + 2;
            continue;
        }
        const close = mem.findScalarPos(u8, text, open, '}') orelse return;
        i = close + 1;
        const inside = text[open + 1 .. close];
        var at: usize = 0;
        while (mem.findPos(u8, inside, at, change.old)) |found| {
            at = found + change.old.len;
            if (found > 0 and isWordByte(inside[found - 1])) continue;
            if (at < inside.len and isWordByte(inside[at])) continue;
            if (found > 0 and inside[found - 1] == '.') continue;
            // Behind the colon, `x` is a way to print and `x$` a local.
            const colon = mem.findScalar(u8, inside, ':') orelse inside.len;
            if (found > colon) {
                if (at < inside.len and inside[at] == '$') return error.UnclearInText;
                continue;
            }
            if (found != 0 or (at < inside.len and inside[at] != ':' and inside[at] != '.')) return error.UnclearInText;
            try e.replace(start + open + 1, start + open + 1 + change.old.len, change.new);
        }
    }
}

fn isWordByte(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_';
}

fn isTaken(f: *const File, x: Function, word: S) bool {
    for (x.first..x.last) |i| {
        const token: u32 = @intCast(i);
        if (f.roles[token] == .text and mem.find(u8, f.textOf(token), word) != null) return true;
        if (mem.eql(u8, f.word(token), word) and f.tokens.tags[token - 1] != .dot) return true;
    }
    for (0..f.tree.len()) |i| {
        const n = f.node(i);
        const token = switch (f.tree.tag(n)) {
            inline .item_fn, .item_static, .item_const, .item_mod => |tag| f.tree.as(tag, n).name,
            .use_tree => use: {
                const use = f.tree.as(.use_tree, n);
                if (use.rename.unwrap()) |token| break :use token;
                if (use.prefix == .none) continue;
                const segments = f.tree.list(f.tree.as(.path, use.prefix).segments);
                if (segments.len == 0) continue;
                break :use f.tree.token(segments[segments.len - 1]);
            },
            else => continue,
        };
        if (mem.eql(u8, f.word(@backingInt(token)), word)) return true;
    }
    return false;
}

/// Two names that each have room in a line can be too long together.
fn fits(a: Allocator, list: anytype, source: S) !void {
    var growth: std.AutoHashMapUnmanaged(usize, usize) = .empty;
    for (list) |edit| {
        const line = if (mem.findScalarLast(u8, source[0..edit.start], '\n')) |at| at + 1 else 0;
        const slot = try growth.getOrPutValue(a, line, 0);
        slot.value_ptr.* += edit.text.len - (edit.end - edit.start);
        const end = mem.findScalarPos(u8, source, line, '\n') orelse source.len;
        if (end - line + slot.value_ptr.* > columns_max) return error.LineTooLong;
    }
}

test "two names that share a line are held to its length together" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    var e: Edits = .{ .a = arena.allocator() };
    const source = "fn f(o: A, v: B) { " ++ @as([64]u8, @splat('g')) ++ "(o, v) }\n";
    const f: File = try .parse(e.a, source, false);
    const x: Function = .{
        .name = "f",
        .line = 1,
        .first = 1,
        .last = @intCast(f.tokens.tags.len - 1),
        .unclear = &.{ "o", "v" },
        .weight = 1,
    };
    try rename(&e, &f, x, .{ .old = "o", .new = "out" });
    const kept = e.list.items.len;
    try testing.expectError(error.LineTooLong, rename(&e, &f, x, .{ .old = "v", .new = "value" }));
    try testing.expectEqual(kept, e.list.items.len);
}

fn expectRename(source: S, change: names.Rename, after: anyerror!S) !void {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    var e: Edits = .{ .a = arena.allocator() };
    const f: File = try .parse(e.a, source, true);
    const item = f.tree.as(.item_fn, (try inOrder(e.a, &f))[0]);
    const x: Function = .{
        .name = "f",
        .line = 1,
        .first = @backingInt(item.name),
        .last = @intCast(f.tokens.tags.len - 1),
        .unclear = &.{ "o", "v" },
        .weight = 1,
    };
    const expected = after catch |err| return testing.expectError(err, rename(&e, &f, x, change));
    try rename(&e, &f, x, change);
    try testing.expectEqualStrings(expected, try e.apply(source));
}

test "a Rust local gets its name at each use, and fields, methods and paths keep theirs" {
    try expectRename(
        \\fn f(o: Out) {
        \\    // Ends `o`.
        \\    let S { o, v } = o.o(o::o);
        \\    println!("{o} {o:?} {{o}} {:o}", o.o);
        \\    S { o, v: T { o: o } }
        \\}
        \\
    , .{ .old = "o", .new = "out" },
        \\fn f(out: Out) {
        \\    // Ends `out`.
        \\    let S { o: out, v } = out.o(o::o);
        \\    println!("{out} {out:?} {{o}} {:o}", out.o);
        \\    S { o: out, v: T { o: out } }
        \\}
        \\
    );
    try expectRename(
        "fn f() { let S { ref v } = s; g(v) }",
        .{ .old = "v", .new = "size" },
        "fn f() { let S { v: ref size } = s; g(size) }",
    );
}

test "a Rust local whose uses are not certain keeps its name" {
    const plain = "fn f(o: A) { g(o, 2) }";
    try expectRename(plain, .{ .old = "o", .new = "g" }, error.NameTaken);
    try expectRename(plain, .{ .old = "o", .new = "type" }, error.NotAName);
    try expectRename("fn f(o: A) { m!(S { o, b }) }", .{ .old = "o", .new = "out" }, error.UnclearInMacro);
    try expectRename("fn f(o: A) { m!(o = 1) }", .{ .old = "o", .new = "out" }, error.UnclearInMacro);
    try expectRename("fn f(o: A) { p!(\"{:o$}\", 1) }", .{ .old = "o", .new = "out" }, error.UnclearInText);
    try expectRename("fn f(o: A) { o }\nconst out: u8 = 1;\n", .{ .old = "o", .new = "out" }, error.NameTaken);
}
