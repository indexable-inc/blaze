//! From a Blaze project or Cargo workspace to its crates.
const std = @import("std");
const general = @import("../fast/general.zig").general;
const graph = @import("../rust/package/mod.zig");
const session = @import("../rust/session.zig");
const files = @import("files.zig");
const Library = @import("library.zig").Library;
const Replay = @import("replay.zig").Replay;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const check = @import("../rust/check.zig");
const names = @import("../rust/names/crate.zig");
const now = @import("../accel/platform.zig").now;
const Meter = @import("../fast/meter.zig").Meter;
const Shared = @import("shared.zig").Shared;
const Faces = @import("faces.zig").Faces;
const A = std.mem.Allocator;
const S = []const u8;
const path = std.fs.path;
const paths = @import("../rust/paths.zig");

pub const Unit = graph.Unit;
const os_fast = @import("../fast/os_fast.zig");
const ArrayList = std.ArrayList;
const Io = std.Io;
const fmt = std.fmt;
const mem = std.mem;
const assert = std.debug.assert;
const heap = std.heap;

pub const Options = struct {
    dir: S,
    rust_version: ?[3]u16 = null,
    /// For what is needed only while a crate is built. It takes back what is freed.
    backing: A,
    /// One program without a manifest: a file in `dir`.
    file: ?S = null,
    /// Where sources may lie. Without any, in the packages of the plan and in `dir`.
    roots: []const S = &.{},
    /// The primary crate of each member, every target, or all libraries and binaries for item lookup.
    goal: enum { main, targets, items },
    /// Limit an item query before opening any unrelated crate.
    member: ?S = null,
    /// Limit a target build or test run to the named targets before loading sibling targets.
    bins: []const S = &.{},
    /// Set to the first name in `bins` that matched no target when `Ready.of` returns `error.MissingTarget`.
    missing_bin: ?*?S = null,
    graph: graph.Options = .own,
    pool: ?*WorkPool = null,
    /// Crates that other programs built, for one thread. The package is valid until it is released.
    held: ?*Shared.Held = null,
    /// Takes the packages below `published` from an image on the library, or leaves them to it. Needs a pool.
    kept: ?struct { library: *Library, published: S } = null,
    /// Where a package for another system gets the macros that this one runs.
    faces: ?*Faces = null,
    /// Takes the other packages from the last check. Needs `kept`.
    program: ?*@import("program_image.zig").Program = null,
    /// Asks for `error.Unchanged` in place of a package with these inputs.
    unless: u64 = 0,
};

/// Where the outputs of build scripts and the programs of macros come from.
pub const Scripts = union(enum) { stored: *Replay, made: *@import("scripts.zig").Command };

/// A package whose crates are known and not yet read.
pub const Ready = struct {
    plan: session.Plan,
    /// See `Package`.
    roots: []const usize,
    /// Where the sources of all may lie.
    sources: []const S,
    /// By unit, what its own sources may name. Empty where the caller gave the directories.
    reaches: []const files.Reach,
    graph_ns: u64,
    graph_instructions: u64,
    inputs: u64,
    keys: []const session.Key,

    pub fn of(a: A, cache: *graph.Cache, scripts: ?Scripts, o: Options) !Ready {
        const start = now();
        const meter = Meter.start(.thread);
        const units = if (o.file) |name|
            try a.dupe(Unit, &.{try alone(a, o.dir, name, o.graph)})
        else
            try graph.plan(a, cache, o.dir, o.graph);
        if (units.len == 0) {
            if (o.goal == .targets and o.bins.len != 0) {
                if (o.missing_bin) |slot| slot.* = o.bins[0];
                return error.MissingTarget;
            }
            return error.NoTargets;
        }
        assert(o.bins.len == 0 or o.goal == .targets);
        const requested = switch (o.goal) {
            .main => if (o.file != null)
                try session.mainUnits(a, units, o.dir)
            else
                try mainOf(a, units, try graph.chosenDirs(a, cache, o.dir)),
            .items => if (o.file != null)
                try session.mainUnits(a, units, o.dir)
            else
                try itemRoots(a, units, try graph.chosenDirs(a, cache, o.dir), o.member),
            .targets => try targetRoots(a, units, o.graph.testing, o.bins, o.missing_bin),
        };
        var plan = try session.Plan.init(a, units, requested);
        // Ready.half also needs roots on the host for the macros that selected targets use.
        const main = if (o.goal == .targets and (o.graph.testing or o.bins.len != 0)) blk: {
            var needed: ArrayList(usize) = .empty;
            for (plan.needed, 0..) |yes, i| if (yes) try needed.append(a, i);
            break :blk needed.items;
        } else requested;
        // Cargo runs rustc in the workspace's directory, so its own files have paths from there.
        plan.printed = .{ .dir = if (o.file == null) try graph.workspaceDir(a, cache, o.dir) else o.dir, .as = "" };
        // A crate without its script's output is built, and `missingOutput` says so.
        plan.scoring = true;
        const planned = @max(1, now() - start);
        const instructions = meter.spent();
        var roots: ArrayList(S) = .empty;
        try roots.appendSlice(a, o.roots);
        const reaches: []const files.Reach = if (o.roots.len == 0) try files.reaches(a, cache.io, units) else &.{};
        if (scripts) |from| switch (from) {
            .stored => |r| {
                _ = try r.outputs(a, &plan);
                try roots.append(a, r.store.home);
            },
            .made => |c| {
                try c.outputs(a, &plan);
                try roots.appendSlice(a, try c.roots(a));
            },
        };
        plan.rust_version = o.rust_version;
        const keys = try plan.keys(a);
        var whole = std.hash.Wyhash.init(0);
        for (main) |i| whole.update(&keys[i]);
        return .{
            .plan = plan,
            .roots = main,
            .sources = roots.items,
            .reaches = reaches,
            .graph_ns = planned,
            .graph_instructions = instructions,
            .inputs = whole.final(),
            .keys = keys,
        };
    }

    pub fn reader(ready: Ready, io: Io) files.Reader {
        return .{ .io = io, .roots = ready.sources, .units = ready.reaches };
    }

    /// The part for one system: see `session.Plan.half`.
    pub fn half(ready: Ready, a: A, triple: S, faces: @FieldType(session.Plan, "faces")) !Ready {
        var out = ready;
        out.plan = try ready.plan.half(a, triple, faces);
        var roots: ArrayList(usize) = .empty;
        for (ready.roots) |i| if (mem.eql(u8, ready.plan.units[i].triple, triple)) try roots.append(a, i);
        // A macro crate asked about as if for another system.
        if (roots.items.len == 0) return error.UnitOfAnotherSystem;
        out.roots = roots.items;
        return out;
    }

    /// `lib` is null only in tests that have no library. `witness` hears of every file that is read.
    pub fn open(ready: Ready, a: A, lib: ?*const Library, io: Io, o: Options, witness: ?*files.Witness) !Package {
        var plan = ready.plan;
        var front = if (lib) |l| try l.program(a, o.backing) else try session.Session.init(a, &.{});
        if (lib == null) front.lane = .init(o.backing);
        errdefer front.lane.deinit();
        var from = ready.reader(io);
        from.witness = witness;
        if (o.kept) |kept| {
            kept.library.dependencies = try .put(
                a,
                general,
                kept.library,
                &plan,
                ready.keys,
                &front,
                kept.published,
                from,
                o.pool.?,
            );
        }
        // Only what a check reads is edited after it.
        plan.again = o.program != null;
        // A verdict can need the exact source for line and column queries even without a settled record.
        plan.shown = if (o.kept != null or plan.again or witness != null) .kept else .read;
        const mapped = if (o.program) |p|
            try p.put(a, o.backing, o.kept.?.library, &plan, &front, from, o.pool.?.threadCount())
        else
            false;
        if (mapped) {} else if (o.held) |held| {
            try held.shared.build(&plan, ready.keys, &front, from, held);
        } else {
            _ = try files.build(&plan, &front, from, o.pool);
        }
        return .{
            .plan = plan,
            .front = front,
            .roots = ready.roots,
            .graph_ns = ready.graph_ns,
            .graph_instructions = ready.graph_instructions,
            .inputs = ready.inputs,
            .keys = ready.keys,
        };
    }
};

pub const Package = struct {
    plan: session.Plan,
    front: session.Session,
    /// `session.mainUnits` with `Options.goal` `.main`, otherwise every target.
    roots: []const usize,
    graph_ns: u64,
    graph_instructions: u64,
    /// Equal when its crate and all that it depends on are built from the same.
    inputs: u64,
    /// By unit of the plan.
    keys: []const session.Key,

    /// `lib` is null only in tests that have no library.
    pub fn open(a: A, lib: ?*const Library, cache: *graph.Cache, scripts: ?Scripts, o: Options) !Package {
        var ready: Ready = try .of(a, cache, scripts, o);
        if (o.unless != 0 and ready.inputs == o.unless) return error.Unchanged;
        if (ready.plan.mixed(o.graph.target)) {
            ready = try ready.half(
                a,
                o.graph.target,
                try (o.faces orelse return error.UnitOfAnotherSystem).of(a, &ready, o),
            );
        }
        return ready.open(a, lib, cache.io, o, null);
    }

    /// Gives back what `Options.backing` holds. The crates stay.
    pub fn release(p: *Package) void {
        p.front.lane.release();
    }

    /// The system libraries that are not here, for `roots`.
    pub fn without(p: *const Package, a: A) ![]const names.Lack {
        const built = try a.alloc(*const names.Crate, p.roots.len);
        for (built, p.roots) |*to, i| to.* = p.plan.built[i].?;
        return names.without(a, built);
    }

    /// The same as `crates`, without whether each is whole.
    pub fn made(p: *const Package, a: A) ![]const *const names.Crate {
        var out: ArrayList(*const names.Crate) = .empty;
        for (p.plan.built) |c| if (c) |crate| try out.append(a, crate);
        return out.items;
    }

    /// Every crate of the plan, in build order.
    pub fn crates(p: *const Package, a: A) ![]const check.Root {
        var out: ArrayList(check.Root) = .empty;
        for (p.plan.built, 0..) |c, i| {
            if (c) |crate| {
                const why = if (p.plan.units[i].build_script) |script|
                    (if (script < p.plan.why.len) p.plan.why[script] else "")
                else
                    "";
                try out.append(a, .{ .crate = crate, .whole = !p.plan.missingOutput(i), .why = why });
            }
        }
        return out.items;
    }
};

/// Whether `unit` is a non-harness binary that one of `selected` integration test harnesses may start.
pub fn startsBin(units: []const Unit, selected: []const usize, unit: Unit) bool {
    if (unit.harness or unit.target.kind != .bin) return false;
    for (selected) |idx| {
        if (units[idx].target.kind == .@"test" and mem.eql(u8, units[idx].package.dir, unit.package.dir)) return true;
    }
    return false;
}

/// A library harness defines the library's items itself. Only a dependency edge
/// should bring in its ordinary copy. Integration tests also start binaries.
fn targetRoots(a: A, units: []const Unit, testing: bool, bins: []const S, missing_bin: ?*?S) ![]const usize {
    assert(units.len != 0);
    const roots = try a.alloc(usize, units.len);
    if (bins.len != 0) {
        const hit = try a.alloc(bool, bins.len);
        @memset(hit, false);
        var n: usize = 0;
        for (units, 0..) |u, i| {
            if (u.harness != testing) continue;
            if (!testing and u.target.kind != .bin) continue;
            var wanted = false;
            for (bins, 0..) |name, bi| {
                if (mem.eql(u8, u.target.name, name)) {
                    hit[bi] = true;
                    wanted = true;
                }
            }
            if (!wanted) continue;
            roots[n] = i;
            n += 1;
        }
        for (hit, bins) |found, name| {
            if (!found) {
                if (missing_bin) |slot| slot.* = name;
                return error.MissingTarget;
            }
        }
        const matched = n;
        for (units, 0..) |u, i| {
            if (startsBin(units, roots[0..matched], u)) {
                roots[n] = i;
                n += 1;
            }
        }
        assert(n != 0);
        assert(n <= units.len);
        return roots[0..n];
    }
    if (testing) {
        var n: usize = 0;
        for (units, 0..) |u, i| {
            if (u.harness or u.target.kind == .bin) {
                roots[n] = i;
                n += 1;
            }
        }
        if (n != 0) return roots[0..n];
    }
    // Keep checking packages with no tests before reporting that fact.
    for (roots, 0..) |*to, i| to.* = i;
    return roots;
}

test "rust.check test roots include only the libraries needed by harnesses and integration binaries" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data = "" });
    const manifest = "[package]\nname='leaf'\nversion='1.0.0'\nedition='2021'\n";
    var o: Options = .{ .dir = dir, .backing = t.allocator, .goal = .targets };
    o.graph.testing = true;
    for ([_]bool{ false, true }) |tests| {
        const data = if (tests) manifest else manifest ++ "[lib]\ntest=false\n";
        try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = data });
        var cache: graph.Cache = .{ .a = a, .io = t.io, .index_dir = "", .src_dir = "", .until = null };
        const leaf = try Ready.of(a, &cache, null, o);
        try t.expectEqual(1, leaf.roots.len);
        try t.expectEqual(tests, leaf.plan.units[leaf.roots[0]].harness);
        for (leaf.plan.units, leaf.plan.needed) |u, needed| try t.expectEqual(u.harness == tests, needed);
    }

    try tmp.dir.createDirPath(t.io, "tests");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "tests/start.rs", .data = "" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/main.rs", .data = "fn main() {}" });
    try tmp.dir.createDirPath(t.io, "derive/src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "derive/src/lib.rs", .data = "" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "derive/Cargo.toml",
        .data = "[package]\nname='derive'\nversion='1.0.0'\n[lib]\nproc-macro=true\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = manifest ++ "[dev-dependencies]\nderive={path='derive'}\n",
    });
    o.graph.host = "x86_64-unknown-linux-gnu";
    o.graph.target = "aarch64-apple-darwin";
    var cache: graph.Cache = .{ .a = a, .io = t.io, .index_dir = "", .src_dir = "", .until = null };
    const all = try Ready.of(a, &cache, null, o);
    const host = try all.half(a, o.graph.host, &.{});
    try t.expectEqual(1, host.roots.len);
    try t.expect(host.plan.units[host.roots[0]].target.kind == .proc_macro);
    var library = false;
    var binary = false;
    for (all.roots) |i| {
        const u = all.plan.units[i];
        if (u.harness) continue;
        library = library or u.target.kind == .lib;
        binary = binary or u.target.kind == .bin;
    }
    try t.expect(library and binary);
}

test "rust.check bin target filter selects only the named target and its dependencies" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "src/bin");
    try tmp.dir.createDirPath(t.io, "tests");
    try tmp.dir.createDirPath(t.io, "derive/src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data = "" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/bin/broken.rs", .data = "fn main() {}" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/bin/good.rs", .data = "fn main() {}" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/bin/extra.rs", .data = "fn main() {}" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "tests/integ.rs", .data = "" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "derive/src/lib.rs", .data = "" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "derive/Cargo.toml",
        .data = "[package]\nname='derive'\nversion='1.0.0'\n[lib]\nproc-macro=true\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\nderive={path='derive'}\n",
    });
    var cache: graph.Cache = .{ .a = a, .io = t.io, .index_dir = "", .src_dir = "", .until = null };
    var missing: ?S = null;
    var o: Options = .{
        .dir = dir,
        .backing = t.allocator,
        .goal = .targets,
        .bins = &.{"good"},
        .missing_bin = &missing,
    };
    o.graph.host = "x86_64-unknown-linux-gnu";
    o.graph.target = "aarch64-apple-darwin";

    // Build mode: only `good`, the package library, and its host proc-macro are needed.
    const one = try Ready.of(a, &cache, null, o);
    for (one.plan.units, one.plan.needed) |u, needed| {
        const expected = (u.target.kind == .bin and mem.eql(u8, u.target.name, "good")) or
            u.target.kind == .lib or u.target.kind == .proc_macro;
        try t.expectEqual(expected, needed);
    }
    const host = try one.half(a, o.graph.host, &.{});
    try t.expectEqual(1, host.roots.len);
    try t.expect(host.plan.units[host.roots[0]].target.kind == .proc_macro);

    // Multiple `--bin` names select only those binaries + dependencies, in canonical order regardless of input order.
    o.bins = &.{ "good", "extra" };
    const two = try Ready.of(a, &cache, null, o);
    for (two.plan.units, two.plan.needed) |u, needed| {
        const expected = (u.target.kind == .bin and
            (mem.eql(u8, u.target.name, "good") or mem.eql(u8, u.target.name, "extra"))) or
            u.target.kind == .lib or u.target.kind == .proc_macro;
        try t.expectEqual(expected, needed);
    }
    o.bins = &.{ "extra", "good", "extra" };
    const two_rev = try Ready.of(a, &cache, null, o);
    try t.expectEqualSlices(usize, two.roots, two_rev.roots);
    try t.expectEqual(two.inputs, two_rev.inputs);

    // Unknown target returns MissingTarget before any compilation, including when mixed with a valid target.
    o.bins = &.{"missing"};
    try t.expectError(error.MissingTarget, Ready.of(a, &cache, null, o));
    try t.expectEqualStrings("missing", missing.?);
    missing = null;
    o.bins = &.{ "good", "typo" };
    try t.expectError(error.MissingTarget, Ready.of(a, &cache, null, o));
    try t.expectEqualStrings("typo", missing.?);

    // Test mode on binary harnesses skips sibling binaries and integration tests.
    o.graph.testing = true;
    o.bins = &.{"good"};
    const bin_test = try Ready.of(a, &cache, null, o);
    for (bin_test.plan.units, bin_test.plan.needed) |u, needed| {
        const expected = (u.harness and u.target.kind == .bin and mem.eql(u8, u.target.name, "good")) or
            (!u.harness and (u.target.kind == .lib or u.target.kind == .proc_macro));
        try t.expectEqual(expected, needed);
    }

    // Test mode on multiple targets including an integration test keeps selected harnesses and package binaries for
    // CARGO_BIN_EXE_*.
    o.bins = &.{ "good", "integ" };
    const mixed_test = try Ready.of(a, &cache, null, o);
    for (mixed_test.plan.units, mixed_test.plan.needed) |u, needed| {
        const expected = (u.harness and u.target.kind == .bin and mem.eql(u8, u.target.name, "good")) or
            (u.harness and u.target.kind == .@"test" and mem.eql(u8, u.target.name, "integ")) or
            (!u.harness and (u.target.kind == .bin or u.target.kind == .lib or u.target.kind == .proc_macro));
        try t.expectEqual(expected, needed);
    }

    // Test mode on an integration test also keeps non-harness binaries of its package for CARGO_BIN_EXE_*.
    o.bins = &.{"integ"};
    const integ_test = try Ready.of(a, &cache, null, o);
    for (integ_test.plan.units, integ_test.plan.needed) |u, needed| {
        const expected = (u.harness and u.target.kind == .@"test" and mem.eql(u8, u.target.name, "integ")) or
            (!u.harness and (u.target.kind == .bin or u.target.kind == .lib or u.target.kind == .proc_macro));
        try t.expectEqual(expected, needed);
    }

    // In a workspace, an integration test in member `one` does not pull in member `two`'s binaries.
    try tmp.dir.createDirPath(t.io, "ws/one/src/bin");
    try tmp.dir.createDirPath(t.io, "ws/one/tests");
    try tmp.dir.createDirPath(t.io, "ws/two/src/bin");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "ws/Cargo.toml", .data = "[workspace]\nmembers=['one','two']\n" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "ws/one/Cargo.toml",
        .data = "[package]\nname='one'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "ws/two/Cargo.toml",
        .data = "[package]\nname='two'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "ws/one/src/bin/a_bin.rs", .data = "fn main() {}" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "ws/one/tests/integ.rs", .data = "" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "ws/two/src/bin/b_bin.rs", .data = "fn main() {}" });
    const ws_dir = try tmp.dir.realPathFileAlloc(t.io, "ws", a);
    var ws_o: Options = .{
        .dir = ws_dir,
        .backing = t.allocator,
        .goal = .targets,
        .bins = &.{"integ"},
    };
    ws_o.graph.testing = true;
    const ws_ready = try Ready.of(a, &cache, null, ws_o);
    for (ws_ready.plan.units, ws_ready.plan.needed) |u, needed| {
        const expected = mem.eql(u8, u.package.name, "one") and
            ((u.harness and u.target.kind == .@"test") or (!u.harness and u.target.kind == .bin));
        try t.expectEqual(expected, needed);
    }

    // Empty graph (all binaries gated off by features) still reports MissingTarget when `--bin` is given.
    try tmp.dir.createDirPath(t.io, "empty/src/bin");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "empty/Cargo.toml",
        .data = "[package]\nname='empty'\nversion='1.0.0'\nedition='2021'\n[features]\nextra=[]\n[[bin]]\nname='gated'\npath='src/bin/gated.rs'\nrequired-features=['extra']\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "empty/src/bin/gated.rs", .data = "fn main() {}" });
    const empty_dir = try tmp.dir.realPathFileAlloc(t.io, "empty", a);
    missing = null;
    try t.expectError(
        error.MissingTarget,
        Ready.of(a, &cache, null, .{
            .dir = empty_dir,
            .backing = t.allocator,
            .goal = .targets,
            .bins = &.{"gated"},
            .missing_bin = &missing,
        }),
    );
    try t.expectEqualStrings("gated", missing.?);
}

/// A binary can have its own definitions even in a package with a library.
fn itemRoots(a: A, units: []const Unit, dirs: []const S, member: ?S) ![]const usize {
    var roots: ArrayList(usize) = .empty;
    for (units, 0..) |u, i| {
        if (u.harness) continue;
        if (member) |name| if (!mem.eql(u8, name, u.package.name)) continue;
        switch (u.target.kind) {
            .build, .@"test" => continue,
            .lib, .bin, .proc_macro => {},
        }
        for (dirs) |dir| {
            if (mem.eql(u8, u.package.dir, dir)) {
                try roots.append(a, i);
                break;
            }
        }
    }
    if (roots.items.len == 0) return error.NoItemTarget;
    return roots.items;
}

/// `session.mainUnits` of each package. One that has only tests or examples gives none.
fn mainOf(a: A, units: []const Unit, dirs: []const S) ![]const usize {
    var out: ArrayList(usize) = .empty;
    for (dirs) |dir| {
        try out.appendSlice(
            a,
            session.mainUnits(a, units, dir) catch |err| if (err == error.NoTargets) continue else return err,
        );
    }
    return if (out.items.len == 0) error.NoTargets else out.items;
}

/// A program of one file that uses only the library: Blaze, or the newest Rust when it ends in `.rs`.
fn alone(a: A, dir: S, file: S, o: graph.Options) !Unit {
    const name = path.stem(file);
    const crate_name = try a.dupe(u8, name);
    mem.replaceScalar(u8, crate_name, '-', '_');
    for (crate_name, 0..) |c, i| {
        if (c != '_' and !(if (i == 0) std.ascii.isAlphabetic(c) else std.ascii.isAlphanumeric(c))) {
            return error.FileNameIsNoCrateName;
        }
    }
    var flags: ArrayList(S) = .empty;
    for (try @import("../rust/package/cfg.zig").flags(o.target, .target)) |flag| {
        if (o.profile.has(flag)) try flags.append(a, flag);
    }
    if (o.testing) try flags.append(a, "test");
    assert(flags.items.len != 0);
    var features: []const S = &.{};
    if (o.features.len != 0) {
        const sorted = try a.dupe(S, o.features);
        mem.sort(S, sorted, {}, struct {
            fn less(_: void, lhs: S, rhs: S) bool {
                return mem.order(u8, lhs, rhs) == .lt;
            }
        }.less);
        var unique: ArrayList(S) = .empty;
        for (sorted) |feat| {
            if (unique.items.len == 0 or !mem.eql(u8, unique.items[unique.items.len - 1], feat)) {
                try unique.append(a, feat);
            }
        }
        features = unique.items;
    }
    return .{
        .package = .{ .dir = dir, .name = name, .version = "0.0.0" },
        .primary = true,
        .target = .{ .kind = .bin, .name = name, .path = file },
        .crate_name = crate_name,
        .root = try path.join(a, &.{ dir, file }),
        .edition = if (paths.isBlazeFile(file)) .blaze2027 else .rust2024,
        .features = features,
        .cfgs = flags.items,
        .env = &.{},
        .run_env = &.{},
        .dependencies = &.{},
        .build_script = null,
        .host = false,
        .harness = o.testing,
        .triple = o.target,
    };
}

test "rust.package alone filters cfgs by profile and appends test" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "prog.rs", .data = "fn main() {}\n" });
    const has = struct {
        fn flag(list: []const S, want: S) bool {
            for (list) |item| if (mem.eql(u8, item, want)) return true;
            return false;
        }
    }.flag;
    const cases = [_]struct {
        profile: @FieldType(graph.Options, "profile"),
        testing: bool,
        overflow: bool,
        debug: bool,
        ub: bool,
    }{
        .{ .profile = .dev, .testing = false, .overflow = true, .debug = true, .ub = true },
        .{ .profile = .optimized, .testing = false, .overflow = true, .debug = false, .ub = false },
        .{ .profile = .release, .testing = false, .overflow = false, .debug = false, .ub = false },
        .{ .profile = .dev, .testing = true, .overflow = true, .debug = true, .ub = true },
        .{ .profile = .optimized, .testing = true, .overflow = true, .debug = false, .ub = false },
        .{ .profile = .release, .testing = true, .overflow = false, .debug = false, .ub = false },
    };
    for (cases) |c| {
        const unit = try alone(a, dir, "prog.rs", .{
            .host = "x86_64-unknown-linux-gnu",
            .target = "x86_64-unknown-linux-gnu",
            .profile = c.profile,
            .testing = c.testing,
        });
        try t.expectEqual(c.overflow, has(unit.cfgs, "overflow_checks"));
        try t.expectEqual(c.debug, has(unit.cfgs, "debug_assertions"));
        try t.expectEqual(c.ub, has(unit.cfgs, "ub_checks"));
        try t.expectEqual(c.testing, has(unit.cfgs, "test"));
        try t.expect(has(unit.cfgs, "unix"));
    }
    var cache: graph.Cache = .{ .a = a, .io = t.io, .index_dir = "", .src_dir = "", .until = null };
    var opt_dev: Options = .{ .dir = dir, .file = "prog.rs", .backing = t.allocator, .goal = .targets };
    opt_dev.graph.profile = .dev;
    var opt_speed = opt_dev;
    opt_speed.graph.profile = .optimized;
    const ready_dev = try Ready.of(a, &cache, null, opt_dev);
    const ready_speed = try Ready.of(a, &cache, null, opt_speed);
    try t.expect(!mem.eql(u8, &ready_dev.keys[0], &ready_speed.keys[0]));
}

/// Called once the Cargo workspace root is known, before reading the first index row.
pub fn configureRegistry(cache: *graph.Cache, root: S) !void {
    const a = cache.a;
    const config = try path.join(a, &.{ root, ".cargo", "config.toml" });
    const bytes = Io.Dir.cwd().readFileAlloc(cache.io, config, a, .limited(1 << 20)) catch |err| switch (err) {
        error.FileNotFound => return,
        else => return err,
    };
    const Mirror = @import("../rust/package/mirror.zig");
    const mirror = try Mirror.parse(a, bytes, cache.online != null, os_fast.envVar, &cache.note) orelse return;
    var digest: [32]u8 = undefined;
    std.crypto.hash.Blake3.hash(mirror.base, &digest, .{});
    const base = try path.join(a, &.{ try files.corpus(a), "mirrors", &fmt.bytesToHex(digest, .lower) });
    cache.index_dir = try path.join(a, &.{ base, "index" });
    cache.src_dir = try path.join(a, &.{ base, "src" });
    cache.mirror = mirror;
}

fn registryFailure(cache: *const graph.Cache, err: anyerror, w: *Io.Writer) anyerror {
    if (cache.note.len != 0) w.print("{s}", .{cache.note}) catch return error.WriteFailed;
    if (err == error.RegistryUnauthorized or err == error.RegistryForbidden) {
        const name = if (cache.mirror) |m| m.name else "crates.io";
        w.print("{s} for registry {s}\n", .{ if (err == error.RegistryUnauthorized) "401" else "403", name }) catch
            return error.WriteFailed;
    }
    return err;
}

test "rust.package sparse mirror reports only status and registry name on denial" {
    const t = std.testing;
    const cache: graph.Cache = .{
        .a = t.allocator,
        .io = t.io,
        .until = null,
        .src_dir = "",
        .index_dir = "",
        .mirror = .{ .name = "test-mirror", .base = "https://mirror.invalid/", .token = "synthetic" },
    };
    var buf: [128]u8 = undefined;
    var writer = Io.Writer.fixed(&buf);
    try t.expect(registryFailure(&cache, error.RegistryUnauthorized, &writer) == error.RegistryUnauthorized);
    try t.expectEqualStrings("401 for registry test-mirror\n", writer.buffered());
}

/// Fetches what the plan of `dir` needs and is not here, each source checked against its checksum in the index.
/// Call it only after a plan failed, so that a command with all of its sources stays offline.
pub fn fetchMissing(a: A, io: Io, dir: S, o: graph.Options, w: *Io.Writer) !void {
    const corpus = @import("../rust/package/corpus.zig");
    var env = try os_fast.environment(a);
    try env.put("GIT_TERMINAL_PROMPT", "0");
    try env.put("LC_ALL", "C");
    var said = false;
    while (true) {
        var cache = try registry(a, io, null);
        cache.configure_registry = configureRegistry;
        cache.online = general;
        cache.download = .{ .allocator = general, .log = w, .env = &env };
        const missing = graph.missingSources(a, &cache, dir, o) catch |err| return registryFailure(&cache, err, w);
        if (missing.len == 0) return;
        if (cache.note.len != 0 and !said) try w.print("{s}", .{cache.note});
        said = true;
        cache.note = "";
        try Io.Dir.cwd().createDirPath(io, cache.src_dir);
        corpus.install(
            a,
            io,
            path.dirname(cache.src_dir) orelse return error.MissingRegistrySource,
            cache.src_dir,
            &cache,
            missing,
            w,
        ) catch |err| return registryFailure(&cache, err, w);
    }
}

/// Published sources that were fetched before. Nothing here reaches the network. See `graph.Cache.until`.
pub fn registry(a: A, io: Io, until: ?S) !graph.Cache {
    const home = try files.corpus(a);
    return .{
        .until = until,
        .a = a,
        .io = io,
        .home = os_fast.home(),
        .src_dir = try path.join(a, &.{ home, "src" }),
        .index_dir = try path.join(a, &.{ home, "index" }),
    };
}

/// See `graph.from_cargo`. `dirs` are the root and packages below it that its workspace leaves out.
pub fn fromCargo(a: A, io: Io, dirs: []const S, compare: bool, w: *Io.Writer) !u8 {
    if (!compare) {
        try graph.from_cargo.convert(a, io, dirs[0], dirs[1..], w);
        return 0;
    }
    var cache = try registry(a, io, null);
    errdefer if (cache.clash.len != 0) w.print("{s}\n", .{cache.clash}) catch {};
    return graph.from_cargo.compare(a, &cache, dirs[0], w);
}

pub fn lock(a: A, io: Io, dir: S, w: *Io.Writer) !void {
    var cache = try registry(a, io, null);
    defer if (cache.note.len != 0) w.print("{s}\n", .{cache.note}) catch {};
    errdefer if (cache.clash.len != 0) w.print("{s}\n", .{cache.clash}) catch {};
    graph.updateLock(a, &cache, dir) catch |err| {
        if (err != error.MissingIndex and err != error.MissingRegistrySource and err != error.VersionConflict) {
            return err;
        }
        cache = try registry(a, io, null);
        var env = try os_fast.environment(a);
        try env.put("GIT_TERMINAL_PROMPT", "0");
        try env.put("LC_ALL", "C");
        cache.download = .{ .allocator = general, .log = w, .env = &env };
        try graph.updateLock(a, &cache, dir);
    };
}

test "rust.check a source names files of its own workspace alone, and only a member's does" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const links = @import("builtin").os.tag != .windows;
    const package = "[package]\nname='{s}'\nversion='1.0.0'\nedition='2021'\n";
    // Published, though it lies in the workspace, left out of the workspace, and one from elsewhere that says it is a
    // member.
    const guests = [_]S{ "ws/src/guest-1.0.0", "ws/apart", "away" };
    for ([_]S{
        "ws/app/src", "ws/assets/.cache",       "ws/.git",      "ws/deep/er",
        "ws-other",   "ws/src/guest-1.0.0/src", "ws/apart/src", "away/src",
    }) |dir| {
        try tmp.dir.createDirPath(t.io, dir);
    }
    for ([_][2]S{
        .{ "ws/Cargo.toml", "[workspace]\nmembers=['app']\nexclude=['apart']\n" },
        .{
            "ws/app/Cargo.toml",
            try fmt.allocPrint(
                a,
                package ++
                    "[dependencies]\nguest={{path='../src/guest-1.0.0'}}\napart={{path='../apart'}}\naway={{path='../../away'}}\n",
                .{"app"},
            ),
        },
        .{ "ws/src/guest-1.0.0/Cargo.toml", try fmt.allocPrint(a, package, .{"guest"}) },
        .{ "ws/apart/Cargo.toml", try fmt.allocPrint(a, package, .{"apart"}) },
        .{ "away/Cargo.toml", try fmt.allocPrint(a, package ++ "workspace='../ws'\n", .{"away"}) },
        .{ "ws/assets/a.txt", "text" },
        .{ "ws/assets/part.rs", "pub mod inner; pub fn part() {}" },
        .{ "ws/assets/inner.rs", "" },
        .{ "ws/assets/item.rs", "pub fn item() {}" },
        .{ "ws/assets/.env", "TOKEN=1" },
        .{ "ws/assets/.cache/a.txt", "" },
        .{ "ws/.git/config", "" },
        .{ "ws/.env", "TOKEN=1" },
        .{ "ws/app/.own", "" },
        .{ "ws-other/a.txt", "" },
        .{ "away/secret.txt", "" },
    }) |file| try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    if (links) for ([_]struct { S, S, bool }{
        .{ "../../assets/item.rs", "ws/app/src/linked.rs", false },
        .{ "../../assets/.env", "ws/app/src/hides.txt", false },
        .{ "../../../away/secret.txt", "ws/app/src/leaves.txt", false },
        .{ "../../away", "ws/assets/out", true },
        // With `..` behind it, the path as text stays in the workspace, and the system ends beside `away`.
        .{ "../../away/src", "ws/assets/turn", true },
        .{ "../../assets", "ws/src/guest-1.0.0/assets", true },
    }) |link| try tmp.dir.symLink(t.io, link[0], link[1], .{ .is_directory = link[2] });
    const macros =
        "#[rustc_builtin_macro] macro_rules! include_str { () => {} } #[rustc_builtin_macro] macro_rules! include_bytes { () => {} } #[rustc_builtin_macro] macro_rules! include { () => {} }\n";
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var cache: graph.Cache = .{
        .until = null,
        .a = a,
        .io = t.io,
        .src_dir = try path.join(a, &.{ root, "ws", "src" }),
        .index_dir = root,
    };
    const outside = "outside the workspace";
    const own = "outside this package";
    // The package, its source, why it is refused, and whether it needs links.
    const Case = struct { S, S, ?S, bool };
    for ([_]Case{
        .{
            "ws/app",
            "fn f() { include_str!(\"../../assets/a.txt\"); include_bytes!(\"../../assets/a.txt\"); }",
            null,
            false,
        },
        .{ "ws/app", "include!(\"../../assets/item.rs\"); fn f() { item() }", null, false },
        .{ "ws/app", "#[path = \"../../assets/part.rs\"] mod part; fn f() { part::part() }", null, false },
        .{ "ws/app", "mod linked; fn f() { linked::item() }", null, true },
        .{ "ws/app", "fn f() { include_str!(\"../.own\"); }", null, false },
        .{ "ws/app", "fn f() { include_str!(\"../../src/guest-1.0.0/Cargo.toml\"); }", null, false },
        .{ "ws/app", "fn f() { include_str!(\"../../../away/secret.txt\"); }", outside, false },
        .{ "ws/app", "#[path = \"../../../away/src/lib.rs\"] mod away;", outside, false },
        .{ "ws/app", "include!(\"../../../away/src/lib.rs\");", outside, false },
        // The name of the workspace is only the start of this one.
        .{ "ws/app", "fn f() { include_str!(\"../../../ws-other/a.txt\"); }", outside, false },
        .{ "ws/app", "fn f() { include_str!(\"../../assets/out/secret.txt\"); }", outside, true },
        .{ "ws/app", "fn f() { include_str!(\"../../assets/turn/../secret.txt\"); }", outside, true },
        .{ "ws/app", "fn f() { include_str!(\"leaves.txt\"); }", outside, true },
        .{ "ws/app", "fn f() { include_str!(\"../../.env\"); }", "hidden", false },
        .{ "ws/app", "fn f() { include_str!(\"../../.git/config\"); }", "hidden", false },
        .{ "ws/app", "fn f() { include_str!(\"../../assets/.env\"); }", "hidden", false },
        .{ "ws/app", "fn f() { include_str!(\"../../assets/.cache/a.txt\"); }", "hidden", false },
        .{ "ws/app", "fn f() { include_str!(\"hides.txt\"); }", "hidden", true },
        .{ guests[0], "fn f() { include_str!(\"../../../assets/a.txt\"); }", own, false },
        .{ guests[0], "fn f() { include_str!(\"../../../app/Cargo.toml\"); }", own, false },
        .{ guests[0], "fn f() { include_str!(\"../assets/a.txt\"); }", own, true },
        .{ guests[0], "#[path = \"../../../assets/item.rs\"] mod item;", own, false },
        .{ guests[0], "fn f() { include_str!(\"../Cargo.toml\"); }", null, false },
        .{ guests[1], "fn f() { include_str!(\"../../assets/a.txt\"); }", own, false },
        .{ guests[2], "fn f() { include_str!(\"../../ws/assets/a.txt\"); }", own, false },
    }) |case| {
        if (case[3] and !links) continue;
        errdefer std.debug.print("{s}: {s}\n", .{ case[0], case[1] });
        for (guests ++ .{"ws/app"}) |dir| {
            try tmp.dir.writeFile(t.io, .{
                .sub_path = try mem.concat(a, u8, &.{ dir, "/src/lib.rs" }),
                .data = if (mem.eql(u8, dir, case[0])) try mem.concat(a, u8, &.{ macros, case[1] }) else "",
            });
        }
        const o: Options = .{
            .dir = try path.join(a, &.{ root, "ws", "app" }),
            .backing = t.allocator,
            .goal = .targets,
        };
        var p = try (try Ready.of(a, &cache, null, o)).open(a, null, t.io, o, null);
        defer p.release();
        var refused: usize = 0;
        for (p.plan.built) |built| {
            for (if (built) |c| c.faults() else &.{}) |f| {
                errdefer std.debug.print("{t}: {s}\n", .{ f.code, f.text });
                try t.expect(f.code != .missing_file);
                if (f.code != .refused_file) continue;
                refused += 1;
                try t.expect(mem.find(u8, f.text, case[2] orelse return error.Refused) != null);
            }
        }
        try t.expectEqual(@as(usize, @intFromBool(case[2] != null)), refused);
    }
}
