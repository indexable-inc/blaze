//! Locals whose name says too little for how far it reaches. A model gives the name, and this puts it in place of every
//! use. Zig refuses a local that hides another, so a word means one thing within a function: all uses change together,
//! and a new word that is free there changes no meaning.
const std = @import("std");
const edits = @import("tidy_edits.zig");
const Allocator = std.mem.Allocator;
const Edits = edits.Edits;
const File = edits.File;
const Node = edits.Node;
const Token = edits.Token;
const mem = std.mem;
const S = []const u8;
const ArrayList = std.ArrayList;
const testing = std.testing;

pub const rules =
    \\You review the names of locals in one function, in Zig, Rust or Blaze (close to Rust). Answer with the renames that make it clearly easier to read for
    \\a person who does not know the file. Rename only listed names. Keep a short name when it is the usual word of the
    \\field (rm in x86, i in a plain loop), and leave it out of the answer. A new name is one or two plain words in
    \\snake_case that say what the value is for, never its type, and never filler such as data, info, temp or value. It
    \\must not be a word that the function already uses. All uses of a name change together: one that stands for different
    \\things in different places gets a word that is true of all of them, or is left out. The type of a parameter tells you more than how it is used. An
    \\empty list is a good answer.
;

pub const Answer = struct { renames: []const Rename };
pub const Rename = struct { old: S, new: S };

/// A longer name is a word already.
pub const length_max = 2;
/// Within fewer lines, the declaration is still in view.
pub const reach_min = 25;
/// Every file here calls its allocator so.
const usual = "a";

pub const Function = struct {
    name: S,
    line: usize,
    first: Token,
    last: Token,
    unclear: []const S,
    /// The longest name that has room in place of each. Empty where the formatter makes room.
    rooms: []const usize = &.{},
    /// How far these names reach, in lines, together.
    weight: usize,
};

pub fn question(x: Function, a: Allocator, f: *const File) !S {
    return ask(a, x, f.source[f.startOf(x.first)..f.endOf(x.last)]);
}

pub fn ask(a: Allocator, x: Function, text: S) !S {
    var out: ArrayList(u8) = .empty;
    try out.appendSlice(a, "Names to judge:\n");
    for (x.unclear, 0..) |word, i| {
        try out.print(a, "- {s}", .{word});
        // More than anyone writes needs no mention.
        if (x.rooms.len != 0 and x.rooms[i] < 30) try out.print(a, ", the new name at most {d} letters", .{x.rooms[i]});
        try out.append(a, '\n');
    }
    try out.print(a, "\n{s}", .{text});
    return out.items;
}

pub fn functions(a: Allocator, file: *const File) ![]const Function {
    const f = file.*;
    const lines = try linesOf(a, f);
    var out: ArrayList(Function) = .empty;
    var done: Token = 0;
    for (try inOrder(a, f)) |node| {
        const first = f.firstOf(node);
        // One within another belongs to it.
        if (first < done) continue;
        const last = f.lastOf(node);
        // One that makes a type is a file of its own: its functions are asked about one by one.
        if (makesType(f, node)) continue;
        done = last;
        var x: Function = .{
            .name = f.slice(f.tree.nodeMainToken(node) + 1),
            .line = lines[f.tree.nodeMainToken(node)] + 1,
            .first = first,
            .last = last,
            .unclear = &.{},
            .weight = 0,
        };
        var unclear: ArrayList(S) = .empty;
        const fixed = try fixedIn(a, f, first, last) orelse continue;
        const locals = try localsIn(a, f, first, last);
        for (locals, 0..) |local, at| {
            const word = f.slice(local);
            if (word.len > length_max or word[0] == '_' or mem.eql(u8, word, usual) or fixed.contains(word)) continue;
            for (unclear.items) |known| {
                if (mem.eql(u8, known, word)) break;
            } else {
                const reach = reachOf(f, lines, locals[at..], last);
                if (reach < reach_min) continue;
                x.weight += reach;
                try unclear.append(a, word);
            }
        }
        x.unclear = unclear.items;
        if (unclear.items.len != 0) try out.append(a, x);
    }
    return out.items;
}

fn makesType(f: File, node: Node) bool {
    var buffer: [1]Node = undefined;
    const proto = f.tree.fullFnProto(&buffer, node) orelse return false;
    const result = proto.ast.return_type.unwrap() orelse return false;
    return mem.eql(u8, f.textOf(result), "type");
}

/// The functions of the file from its start, an outer one before those in it.
fn inOrder(a: Allocator, f: File) ![]const Node {
    var out: ArrayList(Node) = .empty;
    for (0..f.count()) |i| if (f.tree.nodeTag(File.at(i)) == .fn_decl) try out.append(a, File.at(i));
    mem.sort(Node, out.items, f, struct {
        fn before(file: File, x: Node, y: Node) bool {
            return file.firstOf(x) < file.firstOf(y);
        }
    }.before);
    return out.items;
}

fn linesOf(a: Allocator, f: File) ![]const usize {
    const out = try a.alloc(usize, f.tree.tokens.len);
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

/// Where the function declares a parameter, a constant, a variable or a capture.
fn localsIn(a: Allocator, f: File, first: Token, last: Token) ![]const Token {
    var out: ArrayList(Token) = .empty;
    for (0..f.count()) |i| {
        const node = File.at(i);
        if (f.firstOf(node) < first or f.lastOf(node) > last) continue;
        if (f.tree.fullVarDecl(node)) |decl| try out.append(a, decl.ast.mut_token + 1);
        var buffer: [1]Node = undefined;
        if (f.tree.fullFnProto(&buffer, node)) |proto| {
            var params = proto.iterate(&f.tree);
            while (params.next()) |param| if (param.name_token) |token| try out.append(a, token);
        }
        const captures: [2]?Token = if (f.tree.fullIf(node)) |full|
            .{ full.payload_token, full.error_token }
        else if (f.tree.fullWhile(node)) |full|
            .{ full.payload_token, full.error_token }
        else if (f.tree.fullFor(node)) |full|
            .{ full.payload_token, null }
        else if (f.tree.fullSwitchCase(node)) |full|
            .{ full.payload_token, null }
        else if (f.tree.nodeTag(node) == .@"catch" and f.tagOf(f.tree.nodeMainToken(node) + 1) == .pipe)
            .{ f.tree.nodeMainToken(node) + 2, null }
        else
            .{ null, null };
        for (captures) |capture| {
            var token = capture orelse continue;
            while (f.tagOf(token) != .pipe) : (token += 1) if (f.tagOf(token) == .identifier) try out.append(a, token);
        }
    }
    mem.sort(Token, out.items, {}, std.sort.asc(Token));
    return out.items;
}

/// Words that are more than a local: fields and declarations of a type in the function, and labels. Null where assembly
/// names locals in its text.
fn fixedIn(a: Allocator, f: File, first: Token, last: Token) !?std.StringHashMapUnmanaged(void) {
    var out: std.StringHashMapUnmanaged(void) = .empty;
    for (0..f.count()) |i| {
        const node = File.at(i);
        if (f.firstOf(node) < first or f.lastOf(node) > last) continue;
        switch (f.tree.nodeTag(node)) {
            .@"asm", .asm_simple => return null,
            else => {},
        }
        var buffer: [2]Node = undefined;
        const container = f.tree.fullContainerDecl(&buffer, node) orelse continue;
        for (container.ast.members) |member| {
            if (f.tree.fullVarDecl(member)) |decl| try out.put(a, f.slice(decl.ast.mut_token + 1), {});
            if (f.tree.fullContainerField(member)) |field| try out.put(a, f.slice(field.ast.main_token), {});
        }
    }
    for (first..last) |i| {
        const token: Token = @intCast(i);
        if (f.tagOf(token) != .identifier or f.tagOf(token + 1) != .colon) continue;
        switch (f.tagOf(token + 2)) {
            .l_brace,
            .keyword_while,
            .keyword_for,
            .keyword_switch,
            .keyword_inline,
            => try out.put(a, f.slice(token), {}),
            else => {},
        }
    }
    return out;
}

/// Whether the token stands for a local or a declaration, and not for a field.
fn isName(f: File, token: Token) bool {
    return f.tagOf(token) == .identifier and f.tagOf(token - 1) != .period;
}

/// The most lines between one declaration of the first word of `locals` and its last use. The next declaration of the
/// same word is another local.
fn reachOf(f: File, lines: []const usize, locals: []const Token, last: Token) usize {
    const word = f.slice(locals[0]);
    var reach: usize = 0;
    var declared = locals[0];
    var next: usize = 1;
    for (locals[0]..last) |i| {
        const token: Token = @intCast(i);
        if (!isName(f, token) or !mem.eql(u8, f.slice(token), word)) continue;
        while (next < locals.len and locals[next] < token) next += 1;
        if (next < locals.len and locals[next] == token) declared = token;
        reach = @max(reach, lines[token] - lines[declared]);
    }
    return reach;
}

/// Puts the new name in place of the old one. Nothing changes if it cannot be done.
pub fn rename(e: *Edits, file: *const File, x: Function, change: Rename) !void {
    const f = file.*;
    try allowed(x, change);
    if (!std.zig.isValidId(change.new) or std.zig.isPrimitive(change.new)) return error.NotAName;
    if (isTaken(f, x, change.new)) return error.NameTaken;
    for (e.list.items) |edit| {
        const here = edit.start >= f.startOf(x.first) and edit.end <= f.endOf(x.last);
        if (here and mem.eql(u8, edit.text, change.new)) return error.NameTaken;
    }
    for (x.first..x.last) |i| {
        const token: Token = @intCast(i);
        if (!isName(f, token) or !mem.eql(u8, f.slice(token), change.old)) continue;
        try e.replace(f.startOf(token), f.endOf(token), change.new);
    }
    try renameQuoted(e, f.source, f.startOf(x.first), f.endOf(x.last), change);
}

/// Whether the answer is about a name in the question.
pub fn allowed(x: Function, change: Rename) !void {
    if (mem.eql(u8, change.new, change.old)) return error.SameName;
    for (x.unclear) |word| if (mem.eql(u8, word, change.old)) return;
    return error.NotAsked;
}

/// Comments quote a name between backticks.
pub fn renameQuoted(e: *Edits, source: S, from: usize, to: usize, change: Rename) !void {
    const quoted = try std.fmt.allocPrint(e.a, "`{s}`", .{change.old});
    var at = from;
    while (mem.findPos(u8, source[0..to], at, quoted)) |found| : (at = found + quoted.len) {
        const line = source[(mem.findScalarLast(u8, source[0..found], '\n') orelse 0)..found];
        if (mem.find(u8, line, "//") != null) try e.replace(found + 1, found + quoted.len - 1, change.new);
    }
}

/// Within the function, or as a declaration or a parameter of a type around it. Those of other functions do not matter.
fn isTaken(f: File, x: Function, word: S) bool {
    for (x.first..x.last) |i| {
        const token: Token = @intCast(i);
        if (isName(f, token) and mem.eql(u8, f.slice(token), word)) return true;
    }
    for (0..f.count()) |i| {
        const node = File.at(i);
        if (f.tree.nodeTag(node) == .fn_decl and f.firstOf(node) < x.first and f.lastOf(node) > x.last) {
            var buffer: [1]Node = undefined;
            var params = f.tree.fullFnProto(&buffer, node).?.iterate(&f.tree);
            while (params.next()) |param| {
                if (param.name_token) |token| if (mem.eql(u8, f.slice(token), word)) return true;
            }
        }
        const name = if (f.tree.nodeTag(node) == .fn_decl)
            f.tree.nodeMainToken(node) + 1
        else if (f.tree.fullVarDecl(node)) |decl| name: {
            if (f.statements.isSet(i)) continue;
            break :name decl.ast.mut_token + 1;
        } else continue;
        if (mem.eql(u8, f.slice(name), word)) return true;
    }
    return false;
}

fn expectRenames(source: [:0]const u8, changes: []const Rename, after: S) !void {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    var e: Edits = .{ .a = arena.allocator() };
    const f: File = try .parse(e.a, source);
    const x = (try inOrder(e.a, f))[0];
    const function: Function = .{
        .name = "f",
        .line = 1,
        .first = f.firstOf(x),
        .last = f.lastOf(x),
        .unclear = &.{ "o", "v" },
        .weight = 1,
    };
    for (changes) |change| try rename(&e, &f, function, change);
    try testing.expectEqualStrings(after, try e.apply(source));
}

test "a local gets its name at each use, and a field of the same name keeps its own" {
    const source =
        \\fn f(o: *Out) void {
        \\    // Ends `o`.
        \\    if (o.v) |v| g(.{ .o = o, .v = v });
        \\}
        \\const taken = 1;
        \\
    ;
    try expectRenames(source, &.{ .{ .old = "o", .new = "out" }, .{ .old = "v", .new = "width" } },
        \\fn f(out: *Out) void {
        \\    // Ends `out`.
        \\    if (out.v) |width| g(.{ .o = out, .v = width });
        \\}
        \\const taken = 1;
        \\
    );
    for ([_]Rename{
        .{ .old = "o", .new = "g" },
        .{ .old = "o", .new = "taken" },
        .{ .old = "o", .new = "u8" },
        .{ .old = "o", .new = "no name" },
        .{ .old = "x", .new = "y" },
    }) |bad| {
        if (expectRenames(source, &.{bad}, source)) return error.ExpectedRefusal else |_| {}
    }
}

test "the methods of a type that a function makes are asked about one by one" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const lines = comptime lines: {
        var out: S = "";
        for (0..reach_min) |_| out = out ++ "    g();\n";
        break :lines out;
    };
    const method = "fn m(x: X) void {\n" ++ lines ++ "    h(x);\n}\n";
    const f: File = try .parse(a, "fn Made(Q: type) type {\nreturn struct {\n" ++ method ++ "};\n}\n");
    const found = try functions(a, &f);
    try testing.expectEqual(1, found.len);
    try testing.expectEqualStrings("m", found[0].name);
    try testing.expect(isTaken(f, found[0], "Q"));
}

test "only a short name that reaches far is asked about" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const lines = comptime lines: {
        var out: S = "";
        for (0..reach_min) |_| out = out ++ "    g();\n";
        break :lines out;
    };
    const f: File = try .parse(a, "fn f(a: A, x: X, long: Y) void {\n    const i = 1;\n    h(i);\n" ++ lines ++
        "    h(a, x, long);\n    if (g()) |s| h(s);\n" ++ lines ++ "    if (g()) |s| h(s);\n}\n");
    const found = try functions(a, &f);
    try testing.expectEqual(1, found.len);
    try testing.expectEqualDeep(@as([]const S, &.{"x"}), found[0].unclear);
}
