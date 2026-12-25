//! File reachability, including imports in target-specific code. A reachable file can still have unused declarations.
const std = @import("std");
const r = @import("run.zig");
const Dev = r.Dev;
const S = []const u8;
const A = std.mem.Allocator;
const Ast = std.zig.Ast;
const ArrayList = std.ArrayList;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;
const zig = std.zig;

pub const usage =
    \\dev reach [ROOT.zig...]       compiler/src files outside the import closure. Defaults to build roots and test suites.
    \\                              Pass roots relative to compiler/src to narrow the graph, e.g. dev reach main.zig
    \\
;

fn localPath(a: A, parent: S, name: S) !S {
    const path = try fs.path.resolveAlloc(a, &.{ parent, name });
    errdefer a.free(path);
    const first = mem.indexOfScalar(u8, path, fs.path.sep) orelse path.len;
    if (fs.path.isAbsolute(path) or r.eql(path[0..first], "..")) return error.OutsideSourceTree;
    return path;
}

// build.zig constructs suite paths from names. Other entry points are literal src paths,
// including host tools, dynamically loaded libraries and modules of the release program.
fn roots(a: A, build: [:0]const u8, todo: *ArrayList(S)) !void {
    try todo.appendSlice(a, &.{ "all_tests.zig", "bench_tests.zig" });
    var lex = zig.Tokenizer.init(build);
    while (true) {
        const token = lex.next();
        if (token.tag == .eof) break;
        if (token.tag != .string_literal) continue;
        const quoted = build[token.loc.start..token.loc.end];
        if (!mem.startsWith(u8, quoted, "\"src/") or !mem.endsWith(u8, quoted, ".zig\"")) continue;
        if (mem.indexOfScalar(u8, quoted, '{') != null) continue;
        const path = try zig.string_literal.parseAlloc(a, quoted);
        defer a.free(path);
        try todo.append(a, try localPath(a, ".", path["src/".len..]));
    }
}

fn imports(a: A, file: S, source: [:0]const u8, todo: *ArrayList(S)) !void {
    const tmp = heap.page_allocator;
    var tree = try Ast.parse(tmp, source, .{ .recover = false });
    defer tree.deinit(tmp);
    if (tree.errors.len != 0) return error.InvalidZig;
    for (0..tree.nodes.len) |i| {
        const node: Ast.Node.Index = @fromBackingInt(@intCast(i));
        var buffer: [2]Ast.Node.Index = undefined;
        const params = tree.builtinCallParams(&buffer, node) orelse continue;
        if (!r.eql(tree.tokenSlice(tree.nodeMainToken(node)), "@import")) continue;
        if (params.len != 1 or tree.nodeTag(params[0]) != .string_literal) return error.ExpectedLiteralImport;
        const literal = tree.tokenSlice(tree.nodeMainToken(params[0]));
        const name = try zig.string_literal.parseAlloc(a, literal);
        defer a.free(name);
        if (mem.endsWith(u8, name, ".zig")) {
            try todo.append(a, try localPath(a, fs.path.dirname(file) orelse ".", name));
        }
    }
}

pub fn run(d: *Dev, args: []const S) !r.Exit {
    const src = try d.path(&.{ d.compiler, "src" });
    var dir = try std.Io.Dir.cwd().openDir(d.io, src, .{ .iterate = true });
    defer dir.close(d.io);
    var files: ArrayList(S) = .empty;
    var walk = try dir.walk(d.a);
    defer walk.deinit();
    while (try walk.next(d.io)) |entry| {
        if (entry.kind == .file and mem.endsWith(u8, entry.path, ".zig")) {
            try files.append(d.a, try d.a.dupe(u8, entry.path));
        }
    }
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var todo: ArrayList(S) = .empty;
    if (args.len == 0) {
        const build = try dir.readFileAllocOptions(d.io, "../build.zig", d.a, .unlimited, .of(u8), 0);
        try roots(d.a, build, &todo);
    } else for (args) |arg| {
        try todo.append(d.a, try localPath(d.a, ".", arg));
    }
    while (todo.pop()) |file| {
        if ((try seen.getOrPut(d.a, file)).found_existing) continue;
        const text = dir.readFileAllocOptions(d.io, file, heap.page_allocator, .unlimited, .of(u8), 0) catch |err| {
            try d.note("reach: {s}: {t}\n", .{ file, err });
            return .fail;
        };
        defer heap.page_allocator.free(text);
        const start = todo.items.len;
        imports(d.a, file, text, &todo) catch |err| {
            try d.note("reach: {s}: {t}\n", .{ file, err });
            return .fail;
        };
        for (todo.items[start..]) |path| {
            dir.access(d.io, path, .{}) catch |err| {
                try d.note("reach: {s} imports {s}: {t}\n", .{ file, path, err });
                return .fail;
            };
        }
    }
    for (r.sorted(files.items)) |file| if (!seen.contains(file)) try d.say("{s}\n", .{file});
    return .ok;
}

test "reach ignores comments and embedded code but follows multiline and escaped imports" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var todo: ArrayList(S) = .empty;
    try imports(arena.allocator(), "child/root.zig",
        \\// @import("comment.zig")
        \\const std = @import("std");
        \\const s = "@import(\"string.zig\")";
        \\const raw =
        \\    \\@import("raw.zig")
        \\;
        \\const item = @import(
        \\    // import the sibling
        \\    "../sibl\x69ng.zig",
        \\);
    , &todo);
    try testing.expectEqual(1, todo.items.len);
    try testing.expectEqualStrings("sibling.zig", todo.items[0]);
}

test "reach picks up standalone tools and ignores build comments and templates" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var todo: ArrayList(S) = .empty;
    try roots(arena.allocator(),
        \\// b.path("src/stale.zig")
        \\b.path("src/worker.zig");
        \\b.fmt("src/{s}.zig", .{root});
    , &todo);
    try testing.expectEqual(3, todo.items.len);
    try testing.expectEqualStrings("worker.zig", todo.items[2]);
    try testing.expectError(error.OutsideSourceTree, localPath(arena.allocator(), ".", "../outside.zig"));
}
