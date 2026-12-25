//! blaze-ladder --unite DIR --together=FILE writes FILE, which a score, --scripts and --ready then take.
//! For each package that a root of DIR/top5000.tsv uses, the features that all roots together ask of it. With them each
//! package has one build, as in one Cargo workspace, but the roots keep their own choice of versions: no one choice
//! serves all.
const std = @import("std");
const graph = @import("../rust/package/mod.zig");
const names = @import("names.zig");
const pool = @import("../fast/work_pool.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const path = std.fs.path;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;

pub const Together = struct { features: graph.Together, id: [32]u8 };

const head = "features of all roots\n";

/// A line for each package: its name and version, then the features.
pub fn load(a: A, io: Io, file: S) !Together {
    return parse(a, try Io.Dir.cwd().readFileAlloc(io, file, a, .limited(64 << 20)));
}

fn parse(a: A, text: S) !Together {
    if (!mem.startsWith(u8, text, head)) return error.InvalidTogether;
    var out: Together = .{ .features = .empty, .id = undefined };
    std.crypto.hash.Blake3.hash(text, &out.id, .{});
    var lines = mem.tokenizeScalar(u8, text[head.len..], '\n');
    while (lines.next()) |line| {
        var words = mem.tokenizeScalar(u8, line, ' ');
        const slot = try out.features.getOrPut(a, words.next() orelse return error.InvalidTogether);
        if (slot.found_existing) return error.InvalidTogether;
        var list: ArrayList(S) = .empty;
        while (words.next()) |word| try list.append(a, word);
        slot.value_ptr.* = list.items;
    }
    return out;
}

const Set = std.StringArrayHashMapUnmanaged(void);

const Lane = struct {
    keep: heap.ArenaAllocator,
    scratch: heap.ArenaAllocator,
    registry: graph.Cache,
    /// What its roots asked for beyond the features that all have.
    more: std.StringArrayHashMapUnmanaged(Set) = .empty,
    failed: ?anyerror = null,

    fn root(l: *Lane, r: *Root, options: graph.Options) !void {
        _ = l.scratch.reset(.{ .retain_with_limit = 64 << 20 });
        const a = l.scratch.allocator();
        const keep = l.keep.allocator();
        r.fault = null;
        const units = graph.plan(a, &l.registry, r.dir, options) catch |err| {
            if (err == error.OutOfMemory) return err;
            r.fault = err;
            return;
        };
        var packages: Set = .empty;
        for (units) |u| {
            const name = try fmt.allocPrint(a, "{s}-{s}", .{ u.package.name, u.package.version });
            try packages.put(a, name, {});
            const had = l.registry.together.?.get(name) orelse &.{};
            for (u.features) |feature| {
                for (had) |old| {
                    if (mem.eql(u8, old, feature)) break;
                } else {
                    const set = try l.more.getOrPut(keep, name);
                    if (!set.found_existing) {
                        set.key_ptr.* = try keep.dupe(u8, name);
                        set.value_ptr.* = .empty;
                    }
                    if (!set.value_ptr.contains(feature)) try set.value_ptr.put(keep, try keep.dupe(u8, feature), {});
                }
            }
        }
        const list = try keep.alloc(S, packages.count());
        for (list, packages.keys()) |*to, name| to.* = try keep.dupe(u8, name);
        r.packages = list;
    }
};

const Root = struct { dir: S, packages: []const S = &.{}, fault: ?anyerror = null };

const Wave = struct {
    lanes: []Lane,
    roots: []Root,
    todo: []const usize,
    options: graph.Options,

    fn one(w: *const Wave, i: usize, worker: *pool.WorkerCtx) void {
        const l = &w.lanes[worker.worker_id];
        if (l.failed == null) l.root(&w.roots[w.todo[i]], w.options) catch |err| {
            l.failed = err;
        };
    }
};

fn before(_: void, x: S, y: S) bool {
    return mem.lessThan(u8, x, y);
}

/// A feature of one package can bring others and turn on more of theirs, so the graphs are made again until none asks
/// for more. That ends, as features are only added.
fn unite(gpa: A, a: A, io: Io, index: S, src: S, roots: []Root, target: S, jobs: u32, w: *Io.Writer) !graph.Together {
    var all: graph.Together = .empty;
    const lease = try pool.acquirePool(io, jobs);
    defer lease.release();
    const lanes = try a.alloc(Lane, lease.pool.threadCount());
    for (lanes) |*l| {
        l.* = .{ .keep = .init(gpa), .scratch = .init(gpa), .registry = undefined };
        l.registry = .{
            .until = graph.corpus_date,
            .a = l.keep.allocator(),
            .io = io,
            .src_dir = src,
            .index_dir = index,
            .together = &all,
        };
    }
    defer for (lanes) |*l| {
        l.scratch.deinit();
        l.keep.deinit();
    };
    var todo: ArrayList(usize) = .empty;
    for (0..roots.len) |i| try todo.append(a, i);
    var turn: usize = 1;
    while (todo.items.len != 0) : (turn += 1) {
        for (lanes) |*l| l.more = .empty;
        const wave: Wave = .{
            .lanes = lanes,
            .roots = roots,
            .todo = todo.items,
            .options = .{ .use_lock = false, .host = graph.machine, .target = target },
        };
        lease.pool.parallelForSteal(todo.items.len, &wave, Wave.one);
        var changed: Set = .empty;
        for (lanes) |*l| {
            if (l.failed) |err| return err;
            for (l.more.keys(), l.more.values()) |name, more| {
                try changed.put(a, name, {});
                var set: Set = .empty;
                const slot = try all.getOrPut(a, try a.dupe(u8, name));
                if (slot.found_existing) for (slot.value_ptr.*) |f| try set.put(a, f, {});
                for (more.keys()) |f| if (!set.contains(f)) try set.put(a, try a.dupe(u8, f), {});
                mem.sortUnstable(S, set.keys(), {}, before);
                slot.value_ptr.* = set.keys();
            }
        }
        try w.print("round {d}: {d} graphs, {d} packages with more features\n", .{
            turn,
            todo.items.len,
            changed.count(),
        });
        try w.flush();
        todo.clearRetainingCapacity();
        for (roots, 0..) |r, i| {
            for (r.packages) |name| {
                if (changed.contains(name)) {
                    try todo.append(a, i);
                    break;
                }
            }
        }
    }
    return all;
}

pub fn run(gpa: A, io: Io, corpus: S, file: S, target: S, jobs: u32, w: *Io.Writer) !u8 {
    var arena = heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const dir = try Io.Dir.cwd().realPathFileAlloc(io, corpus, a);
    var packages: ArrayList(names.Package) = .empty;
    if (!try names.ranked(a, io, dir, std.math.maxInt(usize), &packages) or packages.items.len == 0) {
        return error.ExpectedOneCorpus;
    }
    const roots = try a.alloc(Root, packages.items.len);
    for (roots, packages.items) |*r, p| r.* = .{ .dir = p.root };
    const all = try unite(
        gpa,
        a,
        io,
        try path.join(a, &.{ dir, "index" }),
        packages.items[0].base,
        roots,
        target,
        jobs,
        w,
    );
    var keys: ArrayList(S) = .empty;
    var it = all.keyIterator();
    while (it.next()) |key| try keys.append(a, key.*);
    mem.sortUnstable(S, keys.items, {}, before);
    var out = Io.Writer.Allocating.init(a);
    try out.writer.writeAll(head);
    for (keys.items) |key| {
        try out.writer.writeAll(key);
        for (all.get(key).?) |feature| try out.writer.print(" {s}", .{feature});
        try out.writer.writeByte('\n');
    }
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = file, .data = out.written() });
    var unplanned: usize = 0;
    for (roots) |r| {
        if (r.fault) |err| {
            unplanned += 1;
            try w.print("no graph {s}: {t}\n", .{ path.basename(r.dir), err });
        }
    }
    try w.print("{d} packages with features for {d} roots, {d} roots without a graph; written to {s}\n", .{
        keys.items.len,
        roots.len,
        unplanned,
        file,
    });
    return 0;
}

test "rust.session features that all roots ask of a package reach what they turn on, and the file keeps them" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    // `one` turns on `low` in `mid`, and `two` the feature that then asks more of it: neither root alone has `low/deep`.
    const cases = [_][3]S{
        .{
            "one",
            "[dependencies]\nmid = { version = \"1\", features = [\"low\"] }",
            "{\"name\":\"mid\",\"req\":\"^1\",\"features\":[\"low\"],\"optional\":false,\"default_features\":true,\"target\":null,\"kind\":\"normal\"}",
        },
        .{
            "two",
            "[dependencies]\nmid = { version = \"1\", features = [\"more\"] }",
            "{\"name\":\"mid\",\"req\":\"^1\",\"features\":[\"more\"],\"optional\":false,\"default_features\":true,\"target\":null,\"kind\":\"normal\"}",
        },
        .{
            "mid",
            "[dependencies]\nlow = { version = \"1\", optional = true }\n[features]\nmore = [\"low?/deep\"]",
            "{\"name\":\"low\",\"req\":\"^1\",\"features\":[],\"optional\":true,\"default_features\":true,\"target\":null,\"kind\":\"normal\"}",
        },
        .{ "low", "[features]\ndeep = []", "" },
    };
    try tmp.dir.createDirPath(t.io, "index");
    var tsv = Io.Writer.Allocating.init(a);
    for (cases, 0..) |c, i| {
        try tmp.dir.createDirPath(t.io, try fmt.allocPrint(a, "src/{s}-1.0.0/src", .{c[0]}));
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fmt.allocPrint(a, "src/{s}-1.0.0/src/lib.rs", .{c[0]}),
            .data = "",
        });
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fmt.allocPrint(a, "src/{s}-1.0.0/Cargo.toml", .{c[0]}),
            .data = try fmt.allocPrint(a, "[package]\nname = \"{s}\"\nversion = \"1.0.0\"\n{s}\n", .{ c[0], c[1] }),
        });
        const features = if (i == 2) "\"more\":[\"low?/deep\"]" else if (i == 3) "\"deep\":[]" else "";
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fmt.allocPrint(a, "index/{s}", .{c[0]}),
            .data = try fmt.allocPrint(
                a,
                "{{\"name\":\"{s}\",\"vers\":\"1.0.0\",\"deps\":[{s}],\"features\":{{{s}}},\"yanked\":false,\"pubtime\":\"2025-01-01T00:00:00Z\"}}\n",
                .{ c[0], c[2], features },
            ),
        });
        if (i < 2) try tsv.writer.print("{s}\t1\t1\t1.0.0\n", .{c[0]});
    }
    try tmp.dir.writeFile(t.io, .{ .sub_path = "top5000.tsv", .data = tsv.written() });
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const file = try path.join(a, &.{ home, "features" });
    var said = Io.Writer.Allocating.init(a);
    try t.expectEqual(0, try run(t.allocator, t.io, home, file, @import("mod.zig").here, 1, &said.writer));
    try t.expectEqualStrings(
        head ++ "low-1.0.0 deep\nmid-1.0.0 low more\n",
        try tmp.dir.readFileAlloc(t.io, "features", a, .unlimited),
    );
    const all = try load(a, t.io, file);
    try t.expectEqual(2, all.features.count());
    try t.expectEqualStrings("deep", all.features.get("low-1.0.0").?[0]);
    var cache: graph.Cache = .{
        .until = null,
        .a = a,
        .io = t.io,
        .src_dir = try path.join(a, &.{ home, "src" }),
        .index_dir = try path.join(a, &.{ home, "index" }),
        .together = &all.features,
    };
    const units = try graph.plan(a, &cache, try path.join(a, &.{ home, "src", "one-1.0.0" }), .{
        .use_lock = false,
        .host = graph.machine,
        .target = graph.machine,
    });
    try t.expectEqual(1, units[0].features.len);
    try t.expectEqualStrings("low", units[0].package.name);
}
