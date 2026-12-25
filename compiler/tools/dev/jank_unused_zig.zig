//! Finds Zig declarations that no program of this compiler reaches: named nowhere, or only by tests.
//!
//! It follows names from the roots, and does not type anything. `file.name` and `Type.name` lead to that declaration.
//! `value.name` can mean any member called `name`, so all of them count as used: a report can miss dead code, and what
//! it names is dead unless the name is put together at compile time. The compiler settles that.
const std = @import("std");
const r = @import("run.zig");
const Ast = std.zig.Ast;
const S = []const u8;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const fs = std.fs;
const mem = std.mem;
const zig = std.zig;

const none = std.math.maxInt(u32);

const Kind = enum { root, function, variable, field, block, @"test" };

const Decl = struct {
    file: u32,
    parent: u32,
    kind: Kind,
    name: S,
    /// Tokens, both included.
    first: u32,
    last: u32,
    exported: bool = false,
    public: bool = false,
    /// Its members can be reached through a value. True for all but the declarations of a file that is only a
    /// namespace.
    open: bool = true,
    children: ArrayList(u32) = .empty,
};

const File = struct { path: S, tree: Ast, owner: []u32, root: u32, opened: bool = false };

/// Where a chain of names leads.
const Place = union(enum) {
    /// A file or a container: the members have names.
    members: u32,
    /// A module that the build names: what follows can be in any file.
    module,
    /// std, builtin.
    foreign,
    value,
};

const Member = struct {
    parent: u32,
    name: S,

    const Context = struct {
        pub fn hash(_: Context, m: Member) u64 {
            return std.hash.Wyhash.hash(m.parent, m.name);
        }

        pub fn eql(_: Context, x: Member, y: Member) bool {
            return x.parent == y.parent and r.eql(x.name, y.name);
        }
    };
};

pub const Found = struct { path: S, line: usize, end: usize, name: S, public: bool, by_tests: bool };

const Set = std.StringHashMapUnmanaged(void);

pub const Graph = struct {
    a: A,
    files: ArrayList(File) = .empty,
    paths: std.StringHashMapUnmanaged(u32) = .empty,
    decls: ArrayList(Decl) = .empty,
    named: std.array_hash_map.String(ArrayList(u32)) = .empty,
    within: std.HashMapUnmanaged(Member, u32, Member.Context, 80) = .empty,
    /// What a declaration is another name for, once asked.
    meanings: std.AutoHashMapUnmanaged(u32, Place) = .empty,
    live: []bool = &.{},
    /// What was live before the tests ran.
    product: []const bool = &.{},
    todo: ArrayList(u32) = .empty,
    /// Names after a value, and after a module.
    loose: Set = .empty,
    wild: Set = .empty,

    /// `path` is relative to compiler/, with `/`.
    pub fn add(g: *Graph, path: S, source: [:0]const u8) !void {
        var tree = try Ast.parse(g.a, source, .{ .recover = false });
        if (tree.errors.len != 0) return error.InvalidZig;
        const file: u32 = @intCast(g.files.items.len);
        const root: u32 = @intCast(g.decls.items.len);
        try g.paths.putNoClobber(g.a, path, file);
        try g.decls.append(g.a, .{
            .file = file,
            .parent = none,
            .kind = .root,
            .name = "",
            .first = 0,
            .last = @intCast(tree.tokens.len - 1),
        });
        try g.members(file, &tree, tree.rootDecls());
        for (0..tree.nodes.len) |i| {
            const node: Ast.Node.Index = @fromBackingInt(@intCast(i));
            var buffer: [2]Ast.Node.Index = undefined;
            const container = tree.fullContainerDecl(&buffer, node) orelse continue;
            if (node != .root) try g.members(file, &tree, container.ast.members);
        }
        const mine = g.decls.items[root + 1 ..];
        mem.sort(Decl, mine, {}, struct {
            fn before(_: void, x: Decl, y: Decl) bool {
                return if (x.first != y.first) x.first < y.first else x.last > y.last;
            }
        }.before);
        const owner = try g.a.alloc(u32, tree.tokens.len);
        @memset(owner, root);
        var opened = false;
        for (mine, root + 1..) |*d, i| {
            d.parent = owner[d.first];
            @memset(owner[d.first .. d.last + 1], @intCast(i));
            try g.decls.items[d.parent].children.append(g.a, @intCast(i));
            if (d.parent == root and d.kind == .field) opened = true;
            if (d.kind != .function and d.kind != .variable) continue;
            try g.within.put(g.a, .{ .parent = d.parent, .name = d.name }, @intCast(i));
            const list = try g.named.getOrPutValue(g.a, d.name, .empty);
            try list.value_ptr.append(g.a, @intCast(i));
        }
        try g.files.append(g.a, .{ .path = path, .tree = tree, .owner = owner, .root = root, .opened = opened });
    }

    fn members(g: *Graph, file: u32, tree: *const Ast, nodes: []const Ast.Node.Index) !void {
        for (nodes) |node| {
            var d: Decl = .{
                .file = file,
                .parent = none,
                .kind = .block,
                .name = "",
                .first = tree.firstToken(node),
                .last = tree.lastToken(node),
            };
            const main = tree.nodeMainToken(node);
            switch (tree.nodeTag(node)) {
                .test_decl => d.kind = .@"test",
                .container_field_init, .container_field_align, .container_field => d.kind = .field,
                .fn_decl, .fn_proto_simple, .fn_proto_multi, .fn_proto_one, .fn_proto => d.kind = .function,
                .global_var_decl, .local_var_decl, .simple_var_decl, .aligned_var_decl => d.kind = .variable,
                else => {},
            }
            if (d.kind == .field) d.name = tree.tokenSlice(main);
            if (d.kind == .function or d.kind == .variable) {
                d.name = bare(tree.tokenSlice(main + 1));
                for (d.first..main) |t| switch (tree.tokenTag(@intCast(t))) {
                    .keyword_export => d.exported = true,
                    .keyword_pub => d.public = true,
                    else => {},
                };
            }
            try g.decls.append(g.a, d);
        }
    }

    fn mark(g: *Graph, first: u32) !void {
        var id = first;
        while (id != none and !g.live[id]) : (id = g.decls.items[id].parent) {
            g.live[id] = true;
            try g.todo.append(g.a, id);
        }
    }

    /// Whether a name after a value can mean this member.
    fn reachable(g: *Graph, id: u32, any: bool) bool {
        const d = g.decls.items[id];
        if (!g.live[d.parent]) return false;
        return any or g.decls.items[d.parent].kind != .root or g.files.items[d.file].opened;
    }

    fn say(g: *Graph, name: S, any: bool) !void {
        const set = if (any) &g.wild else &g.loose;
        if ((try set.getOrPut(g.a, name)).found_existing) return;
        const list = g.named.get(name) orelse return;
        for (list.items) |id| if (g.reachable(id, any)) try g.mark(id);
    }

    fn open(g: *Graph, file: u32) !void {
        if (g.files.items[file].opened) return;
        g.files.items[file].opened = true;
        for (g.decls.items[g.files.items[file].root].children.items) |id|
            if (g.loose.contains(g.decls.items[id].name) and g.reachable(id, false)) try g.mark(id);
    }

    fn child(g: *Graph, id: u32, name: S) ?u32 {
        return g.within.get(.{ .parent = id, .name = name });
    }

    /// The declaration that a name alone means at a place inside `from`.
    fn lookup(g: *Graph, from: u32, name: S) ?u32 {
        var id = from;
        while (id != none) : (id = g.decls.items[id].parent) if (g.child(id, name)) |found| return found;
        return null;
    }

    fn import(g: *Graph, file: u32, literal: S) !Place {
        const name = try zig.string_literal.parseAlloc(g.a, literal);
        for ([_]S{ "std", "builtin", "root" }) |known| if (r.eql(name, known)) return .foreign;
        if (!mem.endsWith(u8, name, ".zig")) return .module;
        const path = try resolve(g.a, fs.path.dirnamePosix(g.files.items[file].path) orelse ".", name);
        return .{ .members = g.files.items[g.paths.get(path) orelse return .foreign].root };
    }

    fn meaning(g: *Graph, id: u32, depth: u32) anyerror!Place {
        if (g.meanings.get(id)) |known| return known;
        const place = try g.follow(id, depth);
        try g.meanings.put(g.a, id, place);
        return place;
    }

    fn follow(g: *Graph, id: u32, depth: u32) anyerror!Place {
        const d = g.decls.items[id];
        if (d.kind != .variable or depth == 16) return .value;
        const tree = &g.files.items[d.file].tree;
        var t = d.first;
        while (t < d.last and tree.tokenTag(t) != .equal) t += 1;
        t += 1;
        if (t >= d.last) return .value;
        if (tree.tokenTag(t) == .keyword_packed or tree.tokenTag(t) == .keyword_extern) t += 1;
        switch (tree.tokenTag(t)) {
            .keyword_struct, .keyword_enum, .keyword_union, .keyword_opaque => return .{ .members = id },
            .builtin => if (r.eql(tree.tokenSlice(t), "@This")) return .{ .members = d.parent },
            else => {},
        }
        const end = chainEnd(tree, t) orelse return .value;
        if (end != d.last and tree.tokenTag(end + 1) != .semicolon) return .value;
        return g.chain(d.file, d.parent, t, end + 1, depth + 1);
    }

    /// The meaning of the names from `start` to before `stop`: `@import("x").a.b` or `a.b.c`.
    fn chain(g: *Graph, file: u32, from: u32, start: u32, stop: u32, depth: u32) anyerror!Place {
        const tree = &g.files.items[file].tree;
        var t = start;
        var place: Place = undefined;
        if (tree.tokenTag(t) == .builtin) {
            place = try g.import(file, tree.tokenSlice(t + 2));
            t += 4;
        } else {
            place = try g.meaning(g.lookup(from, bare(tree.tokenSlice(t))) orelse return .value, depth);
            t += 1;
        }
        while (t < stop) : (t += 2) switch (place) {
            .foreign, .module => return place,
            .value => return .value,
            .members => |id| place = try g.meaning(
                g.child(id, bare(tree.tokenSlice(t + 1))) orelse return .value,
                depth,
            ),
        };
        return place;
    }

    fn scan(g: *Graph, id: u32) !void {
        const d = g.decls.items[id];
        const f = g.files.items[d.file];
        const tree = &f.tree;
        for (d.children.items) |c| {
            const x = g.decls.items[c];
            const name = x.name;
            if (x.kind == .field or x.kind == .block or x.exported or called(name)) try g.mark(c);
            if (g.wild.contains(name) or (g.loose.contains(name) and g.reachable(c, false))) try g.mark(c);
        }
        var t = d.first;
        while (t <= d.last) : (t += 1) {
            const o = f.owner[t];
            if (o != id) {
                if (g.decls.items[o].kind != .root) t = g.decls.items[o].last;
                continue;
            }
            const next = if (t < d.last) tree.tokenTag(t + 1) else .eof;
            switch (tree.tokenTag(t)) {
                .builtin => {
                    if (r.eql(tree.tokenSlice(t), "@This") and d.parent == f.root) try g.open(d.file);
                    if (next != .l_paren or !r.eql(tree.tokenSlice(t), "@import")) continue;
                    switch (try g.import(d.file, tree.tokenSlice(t + 2))) {
                        .members => |root| {
                            try g.mark(root);
                            const after = tree.tokenTag(t + 4);
                            if (after != .period and
                                !(d.kind == .variable and after == .semicolon) and
                                !ignored(tree, t))
                            {
                                try g.open(g.decls.items[root].file);
                            }
                        },
                        else => {},
                    }
                },
                .string_literal => {
                    if (!reflected(tree, t)) continue;
                    const text = try zig.string_literal.parseAlloc(g.a, tree.tokenSlice(t));
                    // A part of a name means every name that has it.
                    if (next == .plus_plus or tree.tokenTag(t - 1) == .plus_plus) {
                        for (g.named.keys()) |name| if (mem.find(u8, name, text) != null) try g.say(name, true);
                    } else try g.say(text, true);
                },
                .identifier => {
                    const name = bare(tree.tokenSlice(t));
                    if (t == 0 or tree.tokenTag(t - 1) != .period) {
                        const found = g.lookup(id, name) orelse continue;
                        if (found == id) continue;
                        try g.mark(found);
                        if (next == .period or ignored(tree, t)) continue;
                        // An alias of a file as a whole hands the file on, unless this only names it once more.
                        if (d.kind == .variable and next == .semicolon) continue;
                        switch (try g.meaning(found, 0)) {
                            .members => |m| if (g.decls.items[m].kind == .root) try g.open(g.decls.items[m].file),
                            else => {},
                        }
                        continue;
                    }
                    const head = chainStart(tree, t) orelse {
                        try g.say(name, false);
                        continue;
                    };
                    switch (try g.chain(d.file, id, head, t - 1, 0)) {
                        .foreign => {},
                        .module => try g.say(name, true),
                        .value => try g.say(name, false),
                        .members => |m| {
                            const found = g.child(m, name) orelse {
                                try g.say(name, false);
                                continue;
                            };
                            try g.mark(found);
                            if (next == .period or (d.kind == .variable and next == .semicolon)) continue;
                            switch (try g.meaning(found, 0)) {
                                .members => |x| if (g.decls.items[x].kind == .root) try g.open(g.decls.items[x].file),
                                else => {},
                            }
                        },
                    }
                },
                else => {},
            }
        }
    }

    pub fn run(g: *Graph) !void {
        while (g.todo.pop()) |id| try g.scan(id);
    }

    /// Outermost declarations that no program reaches, by file and line.
    pub fn unused(g: *Graph, roots: []const S, test_roots: []const S) ![]const Found {
        g.live = try g.a.alloc(bool, g.decls.items.len);
        @memset(g.live, false);
        for (roots) |path| try g.begin(path);
        try g.run();
        g.product = try g.a.dupe(bool, g.live);
        for (test_roots) |path| try g.begin(path);
        for (g.decls.items, 0..) |d, id| if (d.kind == .@"test") try g.mark(@intCast(id));
        try g.run();
        var list: ArrayList(Found) = .empty;
        for (g.decls.items, 0..) |d, id| {
            if (g.product[id] or d.kind != .function and d.kind != .variable or !g.product[d.parent]) continue;
            const f = &g.files.items[d.file];
            // What only the tests beside it call, and nobody else can, is a helper of theirs.
            if (g.live[id] and !d.public and try g.helper(@intCast(id))) continue;
            try list.append(g.a, .{
                .path = f.path,
                .line = line(&f.tree, d.first),
                .end = line(&f.tree, d.last),
                .name = d.name,
                .public = d.public,
                .by_tests = g.live[id],
            });
        }
        return list.items;
    }

    fn begin(g: *Graph, path: S) !void {
        try g.mark(g.files.items[g.paths.get(path) orelse return error.NoSuchRoot].root);
    }

    fn helper(g: *Graph, id: u32) !bool {
        const d = g.decls.items[id];
        const f = &g.files.items[d.file];
        for (g.decls.items[f.root].children.items) |c| {
            const x = g.decls.items[c];
            if (x.kind != .@"test") continue;
            for (x.first..x.last) |t| {
                if (f.tree.tokenTag(@intCast(t)) == .identifier and
                    r.eql(bare(f.tree.tokenSlice(@intCast(t))), d.name))
                {
                    return true;
                }
            }
        }
        return false;
    }
};

fn line(tree: *const Ast, token: u32) usize {
    return 1 + mem.countScalar(u8, tree.source[0..tree.tokenStart(token)], '\n');
}

fn resolve(a: A, dir: S, name: S) !S {
    return fs.path.resolvePosix(a, &.{ dir, name });
}

fn bare(name: S) S {
    return if (mem.startsWith(u8, name, "@\"")) name[2 .. name.len - 1] else name;
}

/// Members that std calls by name, or the system.
fn called(name: S) bool {
    for ([_]S{
        "main",          "panic",        "std_options",        "std_options_debug_io",
        "format",        "formatNumber", "hash",               "eql",
        "jsonStringify", "jsonParse",    "jsonParseFromValue",
    }) |known| {
        if (r.eql(name, known)) return true;
    }
    return false;
}

/// `_ = NAME`: only says that it is used.
fn ignored(tree: *const Ast, t: u32) bool {
    return t >= 2 and tree.tokenTag(t - 1) == .equal and r.eql(tree.tokenSlice(t - 2), "_");
}

/// The last token of `@import("x").a.b` or `a.b.c` that starts here.
fn chainEnd(tree: *const Ast, start: u32) ?u32 {
    var t = start;
    if (tree.tokenTag(t) == .builtin and r.eql(tree.tokenSlice(t), "@import")) {
        t += 3;
    } else if (tree.tokenTag(t) != .identifier) {
        return null;
    }
    while (tree.tokenTag(t + 1) == .period and tree.tokenTag(t + 2) == .identifier) t += 2;
    return t;
}

/// The first token of the chain that `.name` at `t` ends, if it begins with a name and not with a value.
fn chainStart(tree: *const Ast, last: u32) ?u32 {
    var t = last;
    while (t >= 2 and tree.tokenTag(t - 1) == .period) {
        if (tree.tokenTag(t - 2) == .identifier) {
            t -= 2;
            continue;
        }
        if (t >= 5 and
            tree.tokenTag(t - 2) == .r_paren and
            tree.tokenTag(t - 3) == .string_literal and
            r.eql(tree.tokenSlice(t - 5), "@import"))
        {
            return t - 5;
        }
        return null;
    }
    return t;
}

/// Whether this string is the name in `@field(x, "name")` or a question of that kind.
fn reflected(tree: *const Ast, t: u32) bool {
    var i = t;
    while (i > 0 and t - i < 24) {
        i -= 1;
        switch (tree.tokenTag(i)) {
            .semicolon, .l_brace => return false,
            .builtin => for ([_]S{ "@field", "@hasDecl", "@hasField" }) |name|
                if (r.eql(tree.tokenSlice(i), name)) return true,
            else => {},
        }
    }
    return false;
}

pub fn report(d: *r.Dev, dirs: []const S, limit: usize) !void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var g: Graph = .{ .a = a };
    var dir = try std.Io.Dir.cwd().openDir(d.io, d.compiler, .{ .iterate = true });
    defer dir.close(d.io);
    var walk = try dir.walkSelectively(a);
    var paths: ArrayList(S) = .empty;
    while (try walk.next(d.io)) |entry| {
        if (entry.kind == .directory and
            entry.basename[0] != '.' and
            !r.eql(entry.basename, "zig-out") and
            !r.eql(entry.basename, "cases"))
        {
            try walk.enter(d.io, entry);
        }
        if (entry.kind == .file and mem.endsWith(u8, entry.path, ".zig")) {
            try paths.append(a, try a.dupe(u8, entry.path));
        }
    }
    for (r.sorted(paths.items)) |path| {
        g.add(path, try dir.readFileAllocOptions(d.io, path, a, .unlimited, .of(u8), 0)) catch |err| {
            try d.note("jank: {s}: {t}\n", .{ path, err });
            return err;
        };
    }
    var roots: ArrayList(S) = .empty;
    var test_roots: ArrayList(S) = .empty;
    try programs(&g, &roots, &test_roots);
    const found = try g.unused(roots.items, test_roots.items);
    var shown: usize = 0;
    var lines: usize = 0;
    for (g.files.items) |f| {
        if (!g.product[f.root] and inside(dirs, f.path)) try d.say("no program imports {s}\n", .{f.path});
    }
    for (found) |x| {
        if (!inside(dirs, x.path)) continue;
        shown += 1;
        lines += x.end + 1 - x.line;
        if (shown <= limit) {
            try d.say("{s} {s}:{d}-{d} {s}\n", .{
                if (x.by_tests) "only tests use" else "nothing uses",
                x.path,
                x.line,
                x.end,
                x.name,
            });
        }
    }
    try d.say("{d} declarations, {d} lines\n", .{ shown, lines });
}

fn inside(dirs: []const S, path: S) bool {
    if (dirs.len == 0) return true;
    for (dirs) |dir| {
        const path_of = if (mem.startsWith(u8, dir, "compiler/")) dir["compiler/".len..] else dir;
        if (mem.startsWith(u8, path, path_of)) return true;
    }
    return false;
}

/// Every file outside src/, and each file of src/ that one of them names in a string.
/// Those whose name says so are roots of tests.
fn programs(g: *Graph, roots: *ArrayList(S), test_roots: *ArrayList(S)) !void {
    for (g.files.items) |f| {
        const inner = mem.startsWith(u8, f.path, "src/");
        if (!inner) try roots.append(g.a, f.path);
        if (inner) {
            const stem = fs.path.stem(f.path);
            if (mem.endsWith(u8, stem, "_tests") or mem.endsWith(u8, stem, "_test")) try test_roots.append(g.a, f.path);
            continue;
        }
        for (0..f.tree.tokens.len) |t| {
            if (f.tree.tokenTag(@intCast(t)) != .string_literal) continue;
            const text = try zig.string_literal.parseAlloc(g.a, f.tree.tokenSlice(@intCast(t)));
            const at = mem.find(u8, text, "src/") orelse continue;
            if (!g.paths.contains(text[at..])) continue;
            const name = fs.path.stem(text);
            try (if (mem.endsWith(u8, name, "_tests") or mem.endsWith(u8, name, "_test")) test_roots else roots).append(
                g.a,
                text[at..],
            );
        }
    }
}

fn expectUnused(files: []const [2][:0]const u8, expected: []const S) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var g: Graph = .{ .a = arena.allocator() };
    for (files) |f| try g.add(f[0], f[1]);
    var roots: ArrayList(S) = .empty;
    var test_roots: ArrayList(S) = .empty;
    try programs(&g, &roots, &test_roots);
    const found = try g.unused(roots.items, test_roots.items);
    for (0..@max(found.len, expected.len)) |i| {
        if (i == found.len) return std.testing.expectEqualStrings(expected[i], "");
        const text = try g.a.dupe(
            u8,
            try std.fmt.allocPrint(g.a, "{s} {s}:{d}-{d} {s}", .{
                if (found[i].by_tests) "tests" else "nobody",
                found[i].path,
                found[i].line,
                found[i].end,
                found[i].name,
            }),
        );
        try std.testing.expectEqualStrings(if (i < expected.len) expected[i] else "", text);
    }
}

test "a declaration that only tests or its own body name is found, and one that a program reaches is not" {
    try expectUnused(&.{
        .{ "build.zig", "comptime { _ = \"src/main.zig\"; }" },
        .{
            "src/main.zig",
            \\const x = @import("x.zig");
            \\pub fn main() void { x.used(); }
        },
        .{
            "src/x.zig",
            \\pub fn used() void { inner(); }
            \\fn inner() void {}
            \\pub fn tested() void {
            \\    deep();
            \\}
            \\fn deep() void {}
            \\fn itself() void { itself(); }
            \\fn helper() void {}
            \\test { tested(); helper(); }
        },
    }, &.{ "tests src/x.zig:3-5 tested", "tests src/x.zig:6-6 deep", "nobody src/x.zig:7-7 itself" });
}

test "names lead through aliases, and a member of a value or a name in a string can be any of that name" {
    try expectUnused(&.{
        .{ "build.zig", "comptime { _ = \"src/main.zig\"; }" },
        .{
            "src/main.zig",
            \\const T = @import("mod.zig").Alias;
            \\const enc = @import("enc.zig");
            \\pub fn main() void {
            \\    var v: T = .{};
            \\    v.go();
            \\    @field(enc, "add" ++ "Imm")();
            \\}
        },
        .{
            "src/mod.zig",
            \\pub const Alias = Thing;
            \\const Thing = struct {
            \\    n: u8 = 0,
            \\    fn go(_: *Thing) void {}
            \\    fn stop(_: *Thing) void {}
            \\};
            \\pub fn go() void {}
        },
        .{
            "src/enc.zig",
            \\pub fn addImm() void {}
            \\pub fn subReg() void {}
        },
    }, &.{ "nobody src/mod.zig:5-5 stop", "nobody src/mod.zig:7-7 go", "nobody src/enc.zig:2-2 subReg" });
}
