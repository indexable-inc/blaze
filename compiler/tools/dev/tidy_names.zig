//! One name for one thing within a file: `std.mem.eql` written ten times becomes `mem.eql` with `const mem = std.mem;`
//! above, as the standard library writes it. A name that the file already gives is used, and one that it uses for
//! something else is not given.
const std = @import("std");
const edits = @import("tidy_edits.zig");
const Allocator = std.mem.Allocator;
const mem = std.mem;
const Edits = edits.Edits;
const File = edits.File;
const Node = edits.Node;
const Token = edits.Token;
const S = []const u8;
const ascii = std.ascii;

/// So often a path stands in a file before it gets a name.
const uses_min = 4;
const imports_min = 3;

/// Names that Zig programs give to one thing under `std`. Any other gets the name of the first part of its path.
const idioms = std.StaticStringMap(S).initComptime(.{
    .{ "std.debug.assert", "assert" },
    .{ "std.mem.Allocator", "Allocator" },
});

const Path = struct { start: usize, end: usize, text: S };

/// `std.a.b.c`, as long as it goes on.
fn pathAt(f: File, token: Token) ?Path {
    if (f.tagOf(token) != .identifier or !mem.eql(u8, f.slice(token), "std")) return null;
    if (token > 0 and f.tagOf(token - 1) == .period) return null;
    var last = token;
    while (f.tagOf(last + 1) == .period and f.tagOf(last + 2) == .identifier) last += 2;
    const text = f.source[f.startOf(token)..f.endOf(last)];
    // A path over several lines or with a comment is not one word.
    if (last == token or mem.findAny(u8, text, " \n/@") != null) return null;
    return .{ .start = f.startOf(token), .end = f.endOf(last), .text = text };
}

/// What the file calls at its top level: a name and what it stands for.
pub const Known = struct { name: S, value: S, node: Node };

pub fn known(a: Allocator, f: File) ![]const Known {
    var out: std.ArrayList(Known) = .empty;
    for (f.members()) |node| {
        const decl = f.tree.fullVarDecl(node) orelse continue;
        if (f.tagOf(decl.ast.mut_token) != .keyword_const or decl.ast.type_node != .none) continue;
        const value = decl.ast.init_node.unwrap() orelse continue;
        try out.append(a, .{ .name = f.slice(decl.ast.mut_token + 1), .value = f.textOf(value), .node = node });
    }
    return out.items;
}

/// Whether the file uses the word for anything but a field or a method.
pub fn taken(f: File, name: S) bool {
    if (std.zig.isPrimitive(name) or std.zig.Token.getKeyword(name) != null) return true;
    for (0..f.tree.tokens.len) |i| {
        const token: Token = @intCast(i);
        if (f.tagOf(token) != .identifier or !mem.eql(u8, f.slice(token), name)) continue;
        if (token == 0 or f.tagOf(token - 1) != .period) return true;
        // `.name = ` in a literal is a field, and `.name` alone may be a declaration of the result type.
    }
    return false;
}

/// How often the word is declared or stands alone as a name for something new.
fn declared(f: File, name: S) usize {
    var n: usize = 0;
    for (1..f.tree.tokens.len) |i| {
        const token: Token = @intCast(i);
        if (f.tagOf(token) != .identifier or !mem.eql(u8, f.slice(token), name)) continue;
        switch (f.tagOf(token - 1)) {
            .keyword_const, .keyword_var, .keyword_fn => n += 1,
            else => {},
        }
    }
    return n;
}

fn shorter(path: S) S {
    for (idioms.keys()) |idiom| if (isPrefix(idiom, path)) return idiom;
    const second = mem.findScalarPos(u8, path, "std.".len, '.') orelse path.len;
    return path[0..second];
}

fn isPrefix(prefix: S, path: S) bool {
    return mem.startsWith(u8, path, prefix) and (path.len == prefix.len or path[prefix.len] == '.');
}

fn nameOf(path: S) S {
    return idioms.get(path) orelse path[mem.findScalarLast(u8, path, '.').? + 1 ..];
}

pub const Header = struct { end: usize, strings: bool };

/// The block of names at the top of the file: imports, then paths into them, then strings when `strings` is set. A new
/// name goes to its end.
pub fn header(f: File, strings: bool) ?Header {
    var out: ?Header = null;
    var has_std = false;
    for (f.members()) |node| {
        const known_name = nameIn(f, node, strings);
        // The block starts at the first import, and ends at the first thing after `std` that is no name.
        if (known_name == null) {
            if (has_std) break;
            continue;
        }
        has_std = has_std or mem.eql(u8, f.textOf(known_name.?), "@import(\"std\")");
        const quoted = f.tree.nodeTag(known_name.?) == .string_literal;
        if (!has_std and quoted) continue;
        out = .{ .end = f.endOf(f.lastOf(node) + 1), .strings = quoted };
    }
    return if (has_std) out else null;
}

/// What a declaration gives a name to, if it does no more than that.
fn nameIn(f: File, node: Node, strings: bool) ?Node {
    const decl = f.tree.fullVarDecl(node) orelse return null;
    const value = decl.ast.init_node.unwrap() orelse return null;
    if (f.tagOf(decl.ast.mut_token) != .keyword_const) return null;
    const quoted = f.tree.nodeTag(value) == .string_literal;
    return if (isPath(f.textOf(value)) or strings and quoted) value else null;
}

/// `@import("a.zig").b`, `a.b.C` or `[]const u8`.
fn isPath(value: S) bool {
    if (mem.eql(u8, value, "[]const u8")) return true;
    const mark = "@import(\"";
    var rest = value;
    if (mem.startsWith(u8, value, mark)) {
        rest = value[(mem.findScalar(u8, value, ')') orelse return false) + 1 ..];
        if (rest.len == 0) return true;
        rest = rest[1..];
    }
    for (rest) |c| if (!ascii.isAlphanumeric(c) and c != '_' and c != '.') return false;
    return rest.len != 0 and !ascii.isDigit(rest[0]) and mem.findScalar(u8, rest, '.') != null or
        rest.ptr != value.ptr;
}

/// The given names first, and then by what they stand for.
const ByPath = struct {
    paths: []const S,
    given: usize,

    pub fn lessThan(by: ByPath, x: usize, y: usize) bool {
        if (@min(x, y) < by.given) return x < y;
        return mem.lessThan(u8, by.paths[x], by.paths[y]);
    }
};

pub fn standard(e: *Edits, f: File) !void {
    const all = try known(e.a, f);
    const has_std = for (all) |k| {
        if (mem.eql(u8, k.name, "std") and mem.eql(u8, k.value, "@import(\"std\")")) break true;
    } else false;
    if (!has_std) return;
    var names: std.array_hash_map.String(S) = .empty;
    for (all) |k| {
        if (isPrefix("std", k.value) and k.value.len > 4 and mem.findAny(u8, k.value, "( \n") == null and
            declared(f, k.name) == 1) _ = try names.getOrPutValue(e.a, k.value, k.name);
    }
    const given = names.count();
    var counts: std.array_hash_map.String(usize) = .empty;
    for (0..f.tree.tokens.len) |i| {
        const path = pathAt(f, @intCast(i)) orelse continue;
        const short = shorter(path.text);
        // The name of a namespace alone is no use of it.
        if (short.len == path.text.len and ascii.isLower(nameOf(short)[0]) and !idioms.has(short)) continue;
        const slot = try counts.getOrPutValue(e.a, short, 0);
        slot.value_ptr.* += 1;
    }
    for (counts.keys(), counts.values()) |path, n| {
        if (n < uses_min or names.contains(path) or taken(f, nameOf(path))) continue;
        try names.put(e.a, path, nameOf(path));
    }
    if (names.count() == 0) return;
    for (0..f.tree.tokens.len) |i| {
        const path = pathAt(f, @intCast(i)) orelse continue;
        const defines = for (all) |k| {
            if (path.start >= f.startOf(f.firstOf(k.node)) and path.end <= f.endOf(f.lastOf(k.node)) and
                mem.eql(u8, k.value, path.text)) break true;
        } else false;
        if (defines) continue;
        var best: ?usize = null;
        for (names.keys(), 0..) |prefix, n| {
            if (isPrefix(prefix, path.text) and (best == null or prefix.len > names.keys()[best.?].len)) best = n;
        }
        const prefix = names.keys()[best orelse continue];
        const lower = ascii.isLower(nameOf(prefix)[0]) and !idioms.has(prefix);
        if (lower and prefix.len == path.text.len and best.? >= given) continue;
        try e.replace(path.start, path.start + prefix.len, names.values()[best.?]);
    }
    const at = (header(f, false) orelse return).end;
    names.sortUnstable(ByPath{ .paths = names.keys(), .given = given });
    for (names.keys()[given..], names.values()[given..]) |path, name|
        try e.insert(at, try std.fmt.allocPrint(e.a, "\nconst {s} = {s};", .{ name, path }));
}

/// `[]const u8` where the file has a name for it.
pub fn bytes(e: *Edits, f: File) !void {
    const name = for (try known(e.a, f)) |k| {
        if (mem.eql(u8, k.value, "[]const u8") and declared(f, k.name) == 1) break k;
    } else return;
    const own = f.lastOf(name.node);
    for (0..f.count()) |i| {
        const node = File.at(i);
        if (f.tree.nodeTag(node) != .ptr_type_aligned) continue;
        if (!mem.eql(u8, f.textOf(node), "[]const u8") or f.lastOf(node) == own) continue;
        try e.replace(f.startOf(f.firstOf(node)), f.endOf(f.lastOf(node)), name.name);
    }
}

/// The nodes that a test holds, by their tokens.
fn tests(a: Allocator, f: File) ![]const [2]Token {
    var out: std.ArrayList([2]Token) = .empty;
    for (0..f.count()) |i| {
        const node = File.at(i);
        if (f.tree.nodeTag(node) == .test_decl) try out.append(a, .{ f.firstOf(node), f.lastOf(node) });
    }
    return out.items;
}

/// `@import("x.zig")` in the middle of code, where the file has a name for it or should have one.
pub fn imports(e: *Edits, f: File) !void {
    const all = try known(e.a, f);
    const in_tests = try tests(e.a, f);
    const Use = struct { node: Node, tested: bool };
    var uses: std.array_hash_map.String(std.ArrayList(Use)) = .empty;
    for (0..f.count()) |i| {
        const node = File.at(i);
        var buffer: [2]Node = undefined;
        const params = f.tree.builtinCallParams(&buffer, node) orelse continue;
        if (params.len != 1 or !mem.eql(u8, f.slice(f.tree.nodeMainToken(node)), "@import")) continue;
        const first = f.firstOf(node);
        const tested = for (in_tests) |range| {
            if (first >= range[0] and first <= range[1]) break true;
        } else false;
        const slot = try uses.getOrPutValue(e.a, f.textOf(node), .empty);
        try slot.value_ptr.append(e.a, .{ .node = node, .tested = tested });
    }
    const at = (header(f, false) orelse return).end;
    for (uses.keys(), uses.values()) |value, list| {
        var plain: usize = 0;
        for (list.items) |use| plain += @intFromBool(!use.tested);
        const old = for (all) |k| {
            if (mem.eql(u8, k.value, value) and declared(f, k.name) == 1) break k;
        } else null;
        if (old == null and plain < imports_min) continue;
        const name = if (old) |k| k.name else try stem(f, value) orelse continue;
        for (list.items) |use| {
            if (old) |k| if (f.lastOf(use.node) == f.lastOf(k.node)) continue;
            try e.replace(f.startOf(f.firstOf(use.node)), f.endOf(f.lastOf(use.node)), name);
        }
        if (old == null) try e.insert(at, try std.fmt.allocPrint(e.a, "\nconst {s} = {s};", .{ name, value }));
    }
}

/// `drops` for "../flow/drops.zig" and for "../flow/drops/mod.zig".
fn stem(f: File, value: S) !?S {
    const path = value["@import(\"".len .. value.len - "\")".len];
    if (!mem.endsWith(u8, path, ".zig")) return null;
    var name = std.fs.path.stem(path);
    if (mem.eql(u8, name, "mod")) name = std.fs.path.basename(std.fs.path.dirname(path) orelse return null);
    return if (!std.zig.isValidId(name) or taken(f, name)) null else name;
}

/// Names for things outside the file that nothing in it uses.
pub fn unused(e: *Edits, f: File) !void {
    for (try known(e.a, f)) |k| {
        const outside = isPrefix("std", k.value) or mem.startsWith(u8, k.value, "@import(") or
            mem.eql(u8, k.value, "[]const u8");
        const first = f.firstOf(k.node);
        if (!outside or f.tagOf(first) != .keyword_const) continue;
        var n: usize = 0;
        for (0..f.tree.tokens.len) |i| {
            const token: Token = @intCast(i);
            const word = switch (f.tagOf(token)) {
                .identifier => f.slice(token),
                // `@field(x, "name")` and `@hasDecl` reach a declaration by its text.
                .string_literal => mem.trim(u8, f.slice(token), "\""),
                else => continue,
            };
            n += @intFromBool(mem.eql(u8, word, k.name));
        }
        if (n != 1) continue;
        // A comment above belongs to it, and only a person can tell what it is worth.
        const start = f.startOf(first);
        const above = mem.trimEnd(u8, f.source[0..start], " \n");
        const line = above[if (mem.findScalarLast(u8, above, '\n')) |nl| nl + 1 else 0..];
        if (mem.startsWith(u8, mem.trimStart(u8, line, " "), "//") and
            mem.count(u8, f.source[above.len..start], "\n") < 2 and !mem.startsWith(u8, line, "//!")) continue;
        try e.replace(start, f.endOf(f.lastOf(k.node) + 1) + 1, "");
    }
}
