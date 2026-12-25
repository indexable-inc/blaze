//! Observes cache decisions without reopening any file. A tree is evidence
//! about a whole grant, not a claim that the script opened any one file.
const std = @import("std");
const paths = @import("../paths.zig");
const Unit = @import("../package/units.zig").Unit;
const file_hash = @import("../../store/file_hash.zig");
const ArrayList = std.ArrayList;
const mem = std.mem;
const Digest = [32]u8;
const S = []const u8;
const A = std.mem.Allocator;

pub const Observation = struct {
    path: S,
    kind: enum { tree, file, directory, missing, not_directory },
    digest: Digest,
};

const Watch = struct { values: []const Observation, reused: bool };
const Run = struct {
    executed: bool,
    module: Digest,
    config: Digest,
    seed: ?Digest,
    trees: []const Observation,
};

const Subject = struct { path: S, kind: @FieldType(Observation, "kind"), answer: S };
const Consumer = struct { name: S, kind: S, host: bool, triple: S };
const Script = struct {
    package: S,
    version: S,
    path: S,
    role: S = "host",
    consumers: []const Consumer,
    module: ?S = null,
    configuration: ?S = null,
    result: enum { executed, reused, unavailable } = .unavailable,
    evidence: enum { cache_inputs, partial, unavailable } = .unavailable,
    subjects: []const Subject = &.{},
};

fn relative(a: A, root: S, path: S) !?S {
    if (mem.eql(u8, root, path)) return ".";
    const suffix = paths.below(root, path) orelse return null;
    if (std.fs.path.isAbsolute(suffix) or !std.unicode.utf8ValidateSlice(suffix)) return null;
    var parts = mem.splitAny(u8, suffix, "/\\");
    while (parts.next()) |part| if (mem.eql(u8, part, "..")) return null;
    return try paths.slashed(a, suffix);
}

fn hex(a: A, bytes: Digest) !S {
    return a.dupe(u8, &std.fmt.bytesToHex(bytes, .lower));
}

pub const Report = struct {
    a: A,
    out: *std.Io.Writer,
    options: S = "",
    current: ArrayList(Observation) = .empty,
    runs: std.AutoHashMapUnmanaged(usize, Run) = .empty,
    watches: std.AutoHashMapUnmanaged(Digest, Watch) = .empty,
    scripts: ArrayList(Script) = .empty,
    build: ?S = null,
    omitted: usize = 0,

    // Script workers, rerun records and the plan can release their storage before finish.
    pub fn tree(r: *Report, path: S, digest: Digest) !void {
        try r.current.append(r.a, .{ .path = try r.a.dupe(u8, path), .kind = .tree, .digest = digest });
    }

    pub fn ran(r: *Report, index: usize, module: Digest, config: Digest, seed: ?Digest, executed: bool) !void {
        try r.runs.put(r.a, index, .{
            .module = module,
            .config = config,
            .seed = seed,
            .executed = executed,
            .trees = try r.current.toOwnedSlice(r.a),
        });
    }

    pub fn watch(r: *Report, seed: Digest, values: []const Observation, reused: bool) !void {
        const owned = try r.a.dupe(Observation, values);
        for (owned) |*subject| subject.path = try r.a.dupe(u8, subject.path);
        try r.watches.put(r.a, seed, .{ .values = owned, .reused = reused });
    }

    /// The same workspace that determines the source names. Include the host
    /// closure as well as the target roots, even on a settled program hit.
    pub fn plan(r: *Report, root: S, units: []const Unit, needed: []const bool, keys: []const [16]u8) !void {
        const a = r.a;
        const host = try @import("cache.zig").Cache.required(a, units, needed);
        var h = std.crypto.hash.Blake3.init(.{});
        file_hash.add(&h, r.options);
        for (keys, needed) |*key, yes| if (yes) file_hash.add(&h, key);
        var consumers: std.AutoHashMapUnmanaged(usize, ArrayList(Consumer)) = .empty;
        for (units, needed, host) |unit, target, used| {
            if (!target and !used) continue;
            const script = unit.build_script orelse continue;
            const slot = try consumers.getOrPut(a, script);
            if (!slot.found_existing) slot.value_ptr.* = .empty;
            try slot.value_ptr.append(a, .{
                .name = try a.dupe(u8, unit.target.name),
                .kind = @tagName(unit.target.kind),
                .host = unit.host,
                .triple = try a.dupe(u8, unit.triple),
            });
        }
        for (units, host, 0..) |unit, used, i| {
            if (!used or unit.target.kind != .build) continue;
            const path = try relative(a, root, unit.root) orelse {
                r.omitted += 1;
                continue;
            };
            var item = Script{
                .package = try a.dupe(u8, unit.package.name),
                .version = try a.dupe(u8, unit.package.version),
                .path = path,
                .consumers = if (consumers.get(i)) |list| list.items else &.{},
            };
            file_hash.add(&h, path);
            if (r.runs.get(i)) |run| {
                file_hash.add(&h, &run.config);
                item.module = try hex(a, run.module);
                item.configuration = try hex(a, run.config);
                item.result = if (run.executed) .executed else .reused;
                item.evidence = if (run.trees.len == 0) .partial else .cache_inputs;
                const watch_set = if (run.seed) |seed| r.watches.get(seed) else null;
                // On narrow reuse the package's saved digest is historical.
                // Its validated watches, not that old tree, are the evidence.
                const narrow = if (watch_set) |set| set.reused else false;
                const trees = if (narrow and run.trees.len != 0) run.trees[1..] else run.trees;
                var subjects: ArrayList(Subject) = .empty;
                for ([_][]const Observation{ trees, if (watch_set) |set| set.values else &.{} }) |observations| {
                    for (observations) |observation| {
                        const local = try relative(a, root, observation.path) orelse {
                            item.evidence = .partial;
                            continue;
                        };
                        try subjects.append(a, .{
                            .path = local,
                            .kind = observation.kind,
                            .answer = try hex(a, observation.digest),
                        });
                    }
                }
                item.subjects = subjects.items;
                if (item.subjects.len == 0) item.evidence = .unavailable;
            }
            try r.scripts.append(a, item);
        }
        r.build = try hex(a, file_hash.finish(&h));
    }

    pub fn finish(r: *Report, status: u8) !void {
        try std.json.Stringify.value(.{
            .schema = "blaze.script-inputs/1",
            .build = r.build,
            .scripts = r.scripts.items,
            .omitted_scripts = r.omitted,
            .complete = r.build != null and status == 0,
        }, .{}, r.out);
        try r.out.writeByte('\n');
        try r.out.flush();
    }
};

test "rust.host 5015 script inputs on a run, a hit and a missing transcript" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const script = Unit{
        .package = .{ .dir = "/workspace/pkg", .name = "pkg", .version = "1.0.0" },
        .target = .{ .kind = .build, .name = "build", .path = "build.rs" },
        .crate_name = "build",
        .root = "/workspace/pkg/build.rs",
        .edition = .rust2021,
        .features = &.{},
        .cfgs = &.{},
        .env = &.{.{ .name = "KEY", .value = "secret" }},
        .run_env = &.{},
        .dependencies = &.{},
        .build_script = null,
        .host = true,
        .harness = false,
    };
    var app = script;
    app.host = false;
    app.build_script = 0;
    app.target = .{ .name = "app", .kind = .bin, .path = "main.rs" };
    const seed: Digest = @splat(1);
    var first: ?S = null;
    for ([_]enum { executed, reused, unavailable }{ .executed, .reused, .unavailable }) |result| {
        var out: std.Io.Writer.Allocating = .init(a);
        var r: Report = .{ .a = a, .out = &out.writer };
        if (result != .unavailable) {
            try r.tree("/workspace/pkg", @splat(3));
            const grant = try a.dupe(u8, "/workspace/data");
            try r.tree(grant, @splat(4));
            @memset(grant, 'x');
            try r.tree("/workspace-other/private", @splat(5));
            try r.ran(0, @splat(2), @splat(6), seed, result == .executed);
            try r.watch(
                seed,
                &.{.{ .path = "/workspace/pkg/absent", .kind = .missing, .digest = @splat(7) }},
                result == .reused,
            );
        }
        try r.plan("/workspace", &.{ script, app }, &.{ false, true }, &.{ @splat(0), @splat(1) });
        try r.finish(if (result == .unavailable) 2 else 0);
        for ([_]S{ "/workspace", "private", "secret" }) |private| {
            try t.expect(mem.find(u8, out.written(), private) == null);
        }
        const json = (try std.json.parseFromSliceLeaky(std.json.Value, a, out.written(), .{})).object;
        try t.expectEqual(result != .unavailable, json.get("complete").?.bool);
        const row = json.get("scripts").?.array.items[0].object;
        try t.expectEqualStrings("pkg/build.rs", row.get("path").?.string);
        try t.expectEqualStrings("app", row.get("consumers").?.array.items[0].object.get("name").?.string);
        try t.expectEqualStrings(@tagName(result), row.get("result").?.string);
        if (result == .unavailable) {
            try t.expectEqualStrings("unavailable", row.get("evidence").?.string);
            continue;
        }
        if (first) |id| {
            try t.expectEqualStrings(id, json.get("build").?.string);
        } else {
            first = json.get("build").?.string;
        }
        try t.expectEqualStrings("partial", row.get("evidence").?.string);
        const subjects = row.get("subjects").?.array.items;
        try t.expectEqual(@as(usize, if (result == .reused) 2 else 3), subjects.len);
        try t.expectEqualStrings("data", subjects[subjects.len - 2].object.get("path").?.string);
        try t.expectEqualStrings("missing", subjects[subjects.len - 1].object.get("kind").?.string);
    }

    // A validated watch can outlive the record it came from, even without
    // a package tree. Keep the observation but report the missing evidence.
    var out: std.Io.Writer.Allocating = .init(a);
    var r: Report = .{ .a = a, .out = &out.writer };
    const path = try a.dupe(u8, "/workspace/pkg/watched");
    var observed = [_]Observation{.{ .path = path, .kind = .missing, .digest = @splat(7) }};
    try r.ran(0, @splat(2), @splat(6), seed, false);
    try r.watch(seed, &observed, true);
    @memset(path, 'x');
    observed[0].kind = .file;
    const name = try a.dupe(u8, "consumer");
    app.target.name = name;
    try r.plan("/workspace", &.{ script, app }, &.{ false, true }, &.{ @splat(0), @splat(1) });
    @memset(name, 'x');
    try r.finish(0);
    const json = (try std.json.parseFromSliceLeaky(std.json.Value, a, out.written(), .{})).object;
    const row = json.get("scripts").?.array.items[0].object;
    try t.expectEqualStrings("consumer", row.get("consumers").?.array.items[0].object.get("name").?.string);
    try t.expectEqualStrings("partial", row.get("evidence").?.string);
    const subject = row.get("subjects").?.array.items[0].object;
    try t.expectEqualStrings("pkg/watched", subject.get("path").?.string);
    try t.expectEqualStrings("missing", subject.get("kind").?.string);
}
