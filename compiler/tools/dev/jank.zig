//! Advisory. Equal normalized bodies can have different types and invariants.
const std = @import("std");
const r = @import("run.zig");
const rust = @import("jank_rust.zig");
const functions = @import("jank_functions.zig");
const fragments = @import("jank_blocks.zig");
const near = @import("jank_near.zig");
const F = functions.Function;
const S = []const u8;
const ArrayList = std.ArrayList;
const Io = std.Io;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

pub const usage =
    \\dev jank [--all] [--rust] [--production] [--history] [--unused] [DIR...]    First 10 per kind or all. Default: compiler/src and compiler/tools/dev.
    \\                              --rust: Rust only, default packages. Directories: Zig and Rust separately. Skips caches and test_data.
    \\                              --production: omit conventional test, fixture, example, benchmark and generated paths.
    \\                              --unused: Zig declarations that no program reaches, by name: "only tests use" or "nothing uses".
    \\                              And private Rust functions named once in scanned files (before macro expansion).
    \\                              operator?: near copies differing by one operator. Inspect intent before editing.
    \\                              --history: files edited together in >=4 and >=50% of their small commits (last 250).
    \\                              Bodies of 40+ tokens, names normalized. Blocks: 60+ consecutive tokens, sampled by winnowing.
    \\                              Similar: >=70% Jaccard on >=32 distinct five-token windows with local names.
    \\                              Score >=20: decisions weighted by brace depth, flat chains. Peak is the deepest decision.
    \\
;

const Group = struct {
    first: usize,
    count: usize,
    saved: usize,

    fn bigger(_: void, x: Group, y: Group) bool {
        return if (x.saved != y.saved) x.saved > y.saved else x.first < y.first;
    }
};

fn byBody(_: void, x: F, y: F) bool {
    if (x.tokens.len != y.tokens.len) return x.tokens.len > y.tokens.len;
    const order = mem.order(u64, x.tokens, y.tokens);
    if (order != .eq) return order == .lt;
    return byLocation(x, y);
}

fn byLocation(x: F, y: F) bool {
    if (mem.eql(u8, x.path, y.path)) return x.line < y.line;
    return mem.lessThan(u8, x.path, y.path);
}

fn byComplexity(_: void, x: F, y: F) bool {
    if (x.complexity != y.complexity) return x.complexity > y.complexity;
    if (x.branches != y.branches) return x.branches > y.branches;
    if (x.depth != y.depth) return x.depth > y.depth;
    return byLocation(x, y);
}

fn bySimilarity(_: void, x: near.Pair, y: near.Pair) bool {
    if (x.percent != y.percent) return x.percent > y.percent;
    if (x.left != y.left) return x.left < y.left;
    return x.right < y.right;
}

fn groups(a: mem.Allocator, items: []F) ![]Group {
    mem.sort(F, items, {}, byBody);
    var list: ArrayList(Group) = .empty;
    var i: usize = 0;
    while (i < items.len and items[i].tokens.len >= 40) {
        const start = i;
        i += 1;
        while (i < items.len and mem.eql(u64, items[start].tokens, items[i].tokens)) i += 1;
        try list.append(a, .{ .first = start, .count = i - start, .saved = (i - start - 1) * items[start].tokens.len });
    }
    mem.sort(Group, list.items, {}, Group.bigger);
    return list.items;
}

fn location(d: *r.Dev, f: F) !void {
    try d.say(" {s}:{d}-{d} {s}", .{ f.path, f.line, f.end, f.name });
}

// Verify positional agreement after shingle retrieval. A set match alone
// says nothing about control flow or the order in which operands occur.
const Difference = struct { at: usize, left: S, right: S };

fn operator(hash: u64) ?S {
    for ([_]S{
        "==", "!=", "<",  ">",  "<=", ">=", "+",  "-",  "*",  "/",  "%", "and", "or", "&&", "||", "&",
        "|",  "^",  "<<", ">>", "+=", "-=", "+%", "-%", "+|", "-|",
    }) |op|
        if (hash == functions.fixed(op)) return op;
    return null;
}

fn difference(x: []const u64, y: []const u64) ?Difference {
    if (x.len != y.len) return null;
    var result: ?Difference = null;
    for (x, y, 0..) |l, rgt, i| {
        if (l == rgt) continue;
        if (result != null) return null;
        result = .{ .at = i, .left = operator(l) orelse return null, .right = operator(rgt) orelse return null };
    }
    return result;
}

test "operator review requires one aligned change, not a rename, insertion or literal" {
    const h = functions.fixed;
    const x = [_]u64{ 1, h("<"), 2, h("&&"), 1, h("!="), h("0") };
    var y = x;
    try testing.expect(difference(&x, &y) == null);
    y[1] = h("<=");
    try testing.expectEqual(1, difference(&x, &y).?.at);
    y[3] = h("||");
    try testing.expect(difference(&x, &y) == null);
    y = x;
    y[6] = h("1");
    try testing.expect(difference(&x, &y) == null);
    try testing.expect(difference(&x, y[1..]) == null);
}

fn report(d: *r.Dev, fs: []F, limit: usize) !void {
    const reps = try groups(d.a, fs);
    const sequences = try d.a.alloc([]const u64, reps.len);
    var repeated: usize = 0;
    for (reps, 0..) |g, i| {
        sequences[i] = fs[g.first].tokens;
        if (g.count > 1) repeated += 1;
    }
    const blocks = try fragments.blocks(heap.page_allocator, sequences);
    defer heap.page_allocator.free(blocks);
    const pairs = try near.pairs(heap.page_allocator, sequences);
    defer heap.page_allocator.free(pairs);
    mem.sort(near.Pair, pairs, {}, bySimilarity);
    try d.say(
        "{d} functions, {d} repeated groups, {d} similar pairs, {d} shared blocks (one representative per group)\n",
        .{ fs.len, repeated, pairs.len, blocks.len },
    );
    for (reps[0..@min(limit, repeated)]) |g| {
        try d.say("same {d} extra tokens, {d} copies", .{ g.saved, g.count });
        for (fs[g.first..][0..@min(g.count, limit)]) |f| try location(d, f);
        if (g.count > limit) try d.say(" +{d} more", .{g.count - limit});
        try d.say("\n", .{});
    }
    var shown: usize = 0;
    for (pairs) |p| {
        if (shown >= limit) break;
        const x = fs[reps[p.left].first];
        const y = fs[reps[p.right].first];
        const diff = difference(x.tokens, y.tokens) orelse continue;
        try d.say("operator? {s} {s}:{d} {s} vs {s} {s}:{d} {s}\n", .{
            diff.left, x.path, x.lines[diff.at], x.name, diff.right, y.path, y.lines[diff.at], y.name,
        });
        shown += 1;
    }
    for (pairs[0..@min(limit, pairs.len)]) |p| {
        try d.say("similar {d}%", .{p.percent});
        try location(d, fs[reps[p.left].first]);
        try location(d, fs[reps[p.right].first]);
        try d.say("\n", .{});
    }
    for (blocks[0..@min(limit, blocks.len)]) |b| {
        try d.say("block {d} tokens", .{b.len});
        for ([_]usize{ b.left, b.right }, [_]usize{ b.x, b.y }) |id, offset| {
            var f = fs[reps[id].first];
            f.line = f.lines[offset];
            f.end = f.lines[offset + b.len - 1];
            try location(d, f);
        }
        try d.say("\n", .{});
    }
    mem.sort(F, fs, {}, byComplexity);
    for (fs[0..@min(limit, fs.len)]) |f| {
        if (f.complexity < 20) break;
        try d.say("complexity {d}, branches {d}, peak L{d}", .{ f.complexity, f.branches, f.peak_line });
        try location(d, f);
        try d.say("\n", .{});
    }
}

fn scan(d: *r.Dev, paths: []const S, comptime is_rs: bool, limit: usize) !bool {
    var arena = heap.ArenaAllocator.init(heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var fs: ArrayList(F) = .empty;
    var failed: usize = 0;
    var count: usize = 0;
    for (paths) |path| {
        if ((mem.endsWith(u8, path, ".rs") or mem.endsWith(u8, path, ".bl")) != is_rs) continue;
        count += 1;
        const text = try Io.Dir.cwd().readFileAllocOptions(
            d.io,
            try d.path(&.{ d.root, path }),
            heap.page_allocator,
            .unlimited,
            .of(u8),
            0,
        );
        defer heap.page_allocator.free(text);
        const start = fs.items.len;
        const extractor = if (is_rs) rust else functions;
        extractor.extract(a, path, text, &fs) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            fs.shrinkRetainingCapacity(start);
            try d.note("jank: {s}: {t}\n", .{ path, err });
            failed += 1;
            continue;
        };
        for (fs.items[start..]) |*f| f.name = try a.dupe(u8, f.name);
    }
    if (count > 0) {
        try d.say("{s}: {d}/{d} files, ", .{ if (is_rs) "Rust" else "Zig", count - failed, count });
        try report(d, fs.items, limit);
    }
    return failed == 0;
}

fn skip(name: S) bool {
    for ([_]S{ ".git", ".zig-cache", "zig-cache", "zig-out", "node_modules", "test_data" }) |dir|
        if (r.eql(name, dir)) return true;
    return false;
}

// Cargo target paths are configurable. Source modules can also be named target.
fn cached(dir: Io.Dir, io: Io, path: S) !bool {
    const signature = "Signature: 8a477f597d28d172789f06886806bc55";
    var buf: [signature.len]u8 = undefined;
    const prefix = dir.readFile(io, path, &buf) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return r.eql(prefix, signature);
}

test "jank skips marked caches and retains ordinary target modules" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const tag = "CACHEDIR.TAG";
    try t.expect(!skip("target"));
    try t.expect(!try cached(tmp.dir, t.io, tag));
    try tmp.dir.writeFile(t.io, .{ .sub_path = tag, .data = "other" });
    try t.expect(!try cached(tmp.dir, t.io, tag));
    try tmp.dir.writeFile(t.io, .{ .sub_path = tag, .data = "Signature: 8a477f597d28d172789f06886806bc55\n# cargo" });
    try t.expect(try cached(tmp.dir, t.io, tag));
}

// Match whole components: keep names like test_runner and latest.
fn production(path: S) bool {
    var parts = mem.tokenizeAny(u8, path, "/\\");
    while (parts.next()) |part| {
        const name = std.fs.path.stem(part);
        for ([_]S{ "test", "tests", "fixtures", "examples", "benches", "benchmarks", "generated" }) |word| {
            if (r.eql(name, word)) return false;
        }
        for ([_]S{ "_test", "_tests", "_bench", "_generated", ".generated" }) |suffix| {
            if (mem.endsWith(u8, name, suffix)) return false;
        }
    }
    return true;
}

test "production excludes supporting code by path without matching arbitrary substrings" {
    for ([_]S{
        "packages/a/tests/b.rs", "src/generated/nodes.rs",  "src/a_tests.zig", "src\\fixtures\\x.rs",
        "a.generated.rs",        "src/backend_tests/a.zig",
    }) |path|
        try testing.expect(!production(path));
    for ([_]S{ "src/test_runner.zig", "packages/latest/src/lib.rs", "src/target/ops.rs" }) |path|
        try testing.expect(production(path));
}

pub fn run(d: *r.Dev, args: []const S) !r.Exit {
    var limit: usize = 10;
    var history = false;
    var unused = false;
    var rust_only = false;
    var production_only = false;
    var roots: ArrayList(S) = .empty;
    for (args) |arg| {
        if (r.eql(arg, "--all")) {
            limit = std.math.maxInt(usize);
        } else if (r.eql(arg, "--history")) {
            history = true;
        } else if (r.eql(arg, "--unused")) {
            unused = true;
        } else if (r.eql(arg, "--rust")) {
            rust_only = true;
        } else if (r.eql(arg, "--production")) {
            production_only = true;
        } else if (mem.startsWith(u8, arg, "-")) {
            return error.Usage;
        } else try roots.append(d.a, arg);
    }
    if (roots.items.len == 0) {
        try roots.appendSlice(d.a, if (rust_only) &.{"packages"} else &.{ "compiler/src", "compiler/tools/dev" });
    }
    var paths: ArrayList(S) = .empty;
    for (roots.items) |root| {
        var dir = try Io.Dir.cwd().openDir(d.io, try d.path(&.{ d.root, root }), .{ .iterate = true });
        defer dir.close(d.io);
        var walk = try dir.walkSelectively(d.a);
        defer walk.deinit();
        while (try walk.next(d.io)) |entry| {
            if (entry.kind == .directory and !skip(entry.basename)) {
                const tag = try d.path(&.{ entry.basename, "CACHEDIR.TAG" });
                if (!try cached(entry.dir, d.io, tag)) try walk.enter(d.io, entry);
            }
            if (entry.kind != .file) continue;
            if (!mem.endsWith(u8, entry.path, ".rs") and
                !mem.endsWith(u8, entry.path, ".bl") and
                (rust_only or !mem.endsWith(u8, entry.path, ".zig")))
            {
                continue;
            }
            try paths.append(
                d.a,
                if (r.eql(root, ".")) try d.a.dupe(u8, entry.path) else try d.path(&.{ root, entry.path }),
            );
        }
    }
    var n: usize = 0;
    for (r.sorted(paths.items)) |path| {
        if (production_only and !production(path)) continue;
        if (n > 0 and r.eql(paths.items[n - 1], path)) continue;
        paths.items[n] = path;
        n += 1;
    }
    const files = paths.items[0..n];
    if (n == 0) {
        try d.note("jank: no matching sources\n", .{});
        return .fail;
    }
    if (history) try @import("jank_history.zig").report(d, files, limit);
    const zig_ok = try scan(d, files, false, limit);
    const rust_ok = try scan(d, files, true, limit);
    if (unused and rust_ok) try @import("jank_unused.zig").report(d, files, limit);
    if (unused and !rust_only) try @import("jank_unused_zig.zig").report(d, roots.items, limit);
    return if (zig_ok and rust_ok) .ok else .fail;
}

test "rank repeated bodies by extra tokens, independent of walk order" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const body: [80]u64 = @splat(42);
    const f = F{ .name = "f", .path = "a", .line = 1, .end = 9, .depth = 0, .branches = 0, .tokens = &body };
    var other = f;
    other.path = "b";
    var short = f;
    short.tokens = body[0..39];
    var items = [_]F{ other, short, f };
    const result = try groups(arena.allocator(), &items);
    try testing.expectEqual(1, result.len);
    try testing.expectEqual(80, result[0].saved);
    try testing.expectEqualStrings("a", items[0].path);
}

test {
    _ = @import("jank_unused.zig");
    _ = @import("jank_unused_zig.zig");
    _ = rust;
    _ = @import("jank_history.zig");
    _ = near;
    _ = fragments;
}
