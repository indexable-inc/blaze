//! Module identity follows unit edges, never a registry name or repository layout.
//! Every supplied digest covers an immutable snapshot, including generated files.
const std = @import("std");
const Unit = @import("../package/units.zig").Unit;
const Env = @import("../package/model.zig").Env;
const Package = @import("../package/model.zig").Package;
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const fs = std.fs;
const mem = std.mem;
const Digest = [32]u8;
const Hash = std.crypto.hash.Blake3;
const add = @import("cache.zig").add;
const finish = @import("cache.zig").finish;

/// Names the way in which module keys are made. What compiled a program names its file (images.zig), so no compiler
/// belongs here: an update of one would give every script and macro crate a new id. These bytes keep the ids that
/// exist. Other bytes compile and run everything again.
const scheme: Digest = blk: {
    var bytes: Digest = undefined;
    _ = std.fmt.hexToBytes(&bytes, "2928cc12084437dad23aa08339b46d0daa2dde0bd3dff891b7139cc867515728") catch
        unreachable;
    break :blk bytes;
};

pub const Inputs = struct {
    sources: Digest,
    // Ordered directives, generated tree and all probe answers.
    script_result: ?Digest = null,
};

pub fn module(unit: Unit, inputs: Inputs, earlier: []const Digest) !Digest {
    var h = Hash.init(.{});
    add(&h, "host-module-v1");
    add(&h, &scheme);
    add(&h, &inputs.sources);
    for ([_]S{
        unit.package.dir, unit.package.name,          unit.package.version, unit.root,
        unit.crate_name,  @tagName(unit.target.kind), unit.edition.name(),
    }) |v| {
        add(&h, v);
    }
    if (unit.package.limit.bits != 0) {
        const bits = unit.package.limit.bits;
        h.update(&.{ 'l', @truncate(bits), @intCast(bits >> 8) });
    }
    // The levels of lints can stand in the manifest of the workspace, which is not among the sources, and
    // `host/cache.zig` keeps a refusal by this id. A package from outside has none, and the id that it always had: see
    // `scheme`.
    if (unit.package.lints != .capped) h.update(&.{ 'a', unit.package.lints.code() });
    h.update(&.{ @intFromBool(unit.host), @intFromBool(unit.harness) });
    for (unit.cfgs) |v| {
        h.update("c");
        add(&h, v);
    }
    for (unit.features) |v| {
        h.update("f");
        add(&h, v);
    }
    for (unit.env) |v| {
        h.update("e");
        add(&h, v.name);
        add(&h, v.value);
    }
    for (unit.dependencies) |dep| {
        if (dep.unit >= earlier.len) return error.InvalidBuildOrder;
        h.update("d");
        add(&h, dep.extern_name);
        add(&h, &earlier[dep.unit]);
    }
    if (unit.build_script) |index| {
        if (index >= earlier.len) return error.InvalidBuildOrder;
        const result = inputs.script_result orelse return error.MissingBuildScriptOutput;
        h.update("s");
        add(&h, &earlier[index]);
        add(&h, &result);
    } else if (inputs.script_result != null) return error.UnexpectedBuildScriptOutput;
    return finish(&h);
}

/// Names a run of a script, for the queue, the records and the output directory alike: by its program, by all that it
/// is `told`, and by what each script gave whose metadata it reads. Whoever plans it before those ran names them by
/// their own runs. Then two roots that need one script over different metadata have two runs.
pub fn run(program: Digest, told: []const Env, before: []const Before) Digest {
    var h = Hash.init(.{});
    add(&h, "script-run");
    add(&h, &program);
    add(&h, mem.asBytes(&@as(u64, told.len)));
    for (told) |v| {
        add(&h, v.name);
        add(&h, v.value);
    }
    for (before) |one| {
        add(&h, &one.given);
        add(&h, if (one.package) |*package| package else "");
    }
    return finish(&h);
}

/// A script whose metadata another one reads.
pub const Before = struct {
    given: Digest,
    /// `published` of its package, whose files the other one may read.
    package: ?Digest,
};

/// Null for a package that did not come from the registry. No script gets the files of such a one.
pub fn published(package: Package) ?Digest {
    const checksum = package.checksum orelse return null;
    var h = Hash.init(.{});
    for ([_]S{ package.name, package.version, &checksum }) |part| add(&h, part);
    return finish(&h);
}

/// What a script may read while it runs beside its own package: what the package declares (`package/build_reads.zig`).
pub fn reads(unit: Unit) []const S {
    return if (unit.target.kind == .build) unit.package.build_reads else &.{};
}

/// What a program that the build runs is compiled from, beside what lies in the unit's own package. All of it is in the
/// key.
pub fn beside(a: A, io: Io, unit: Unit) ![]const S {
    return mem.concat(a, S, &.{ reads(unit), try @import("foreseen.zig").files(a, io, unit) });
}

pub const Planner = struct {
    roots: std.StringHashMapUnmanaged(Digest) = .empty,
    /// Macro crates and what depends on one, by unit. A crate can call the macros that its dependency gives on.
    reaches: std.AutoHashMapUnmanaged(usize, void) = .empty,
    io: Io,
    a: A,
    /// The cache may already hold the tree digests of earlier packages.
    cache: ?*@import("cache.zig").Cache = null,

    /// Whether the unit's text can hold what a macro gave. `next` does not say what that was: `Cache.collect` adds it.
    pub fn expands(self: *const Planner, unit: Unit) bool {
        for (unit.dependencies) |dep| if (self.reaches.contains(dep.unit)) return true;
        return false;
    }

    pub fn next(self: *Planner, unit: Unit, earlier: []const Digest, script_result: ?Digest) !Digest {
        const path = unit.package.dir;
        if (!fs.path.isAbsolute(path) or path.len < 2) return error.MissingHostPackageDirectory;
        const extra = try beside(self.a, self.io, unit);
        const macros = self.expands(unit);
        const reruns = if (self.cache) |cache|
            (if (cache.reruns) |r| (if (r.owns(unit, extra.len, macros)) r else null) else null)
        else
            null;
        const base_seed = try module(unit, .{ .sources = @splat(0), .script_result = script_result }, earlier);
        const seed = if (reruns) |r| r.watchSeed(base_seed, earlier.len) else base_seed;
        const own = if (reruns) |r| try r.tree(self.a, path, seed) else null;
        const tree = own orelse try self.whole(path);
        var sources = tree;
        if (extra.len != 0) {
            var h = Hash.init(.{});
            add(&h, &sources);
            for (extra) |dir| {
                add(&h, dir);
                add(
                    &h,
                    &if (self.cache) |cache|
                        try cache.hashed(self.a, dir, .tree)
                    else
                        try @import("cache.zig").ofGrant(self.a, self.io, dir, null),
                );
            }
            sources = finish(&h);
        }
        if (unit.target.kind == .proc_macro or macros) try self.reaches.put(self.a, earlier.len, {});
        const key = try module(unit, .{ .sources = sources, .script_result = script_result }, earlier);
        if (reruns) |r| {
            try r.seen.put(r.a, earlier.len, .{ .seed = seed, .tree = tree });
            try r.trees.put(r.a, key, tree);
        }
        return key;
    }

    fn whole(self: *Planner, path: S) !Digest {
        const root = try self.roots.getOrPut(self.a, path);
        if (!root.found_existing) {
            root.value_ptr.* = if (self.cache) |cache|
                try cache.hashed(self.a, path, .tree)
            else
                try @import("cache.zig").snapshot(self.a, self.io, path, .package, null);
        }
        return root.value_ptr.*;
    }
};

pub fn plan(a: A, io: Io, units: []const Unit, results: []const ?Digest) ![]const Digest {
    if (results.len != units.len) return error.InvalidHostResultCount;
    var planner = Planner{ .a = a, .io = io };
    const keys = try a.alloc(Digest, units.len);
    for (units, 0..) |unit, index| {
        const result = if (unit.build_script) |id| blk: {
            if (id >= index or units[id].target.kind != .build) return error.InvalidBuildOrder;
            break :blk results[id] orelse return error.MissingBuildScriptOutput;
        } else null;
        keys[index] = try planner.next(unit, keys[0..index], result);
    }
    return keys;
}

fn digest(text: S) Digest {
    var h = Hash.init(.{});
    add(&h, text);
    return finish(&h);
}

test "rust.host 3377 3399 4500 nested host modules follow source and script edits" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const cases = [_]struct {
        dir: S,
        src: S,
        edited: S,
        kind: @FieldType(@import("../package/model.zig").Target, "kind"),
        script: bool,
    }{
        .{
            .dir = "/checkout/nested/macros",
            .src = "pub fn emit() {}",
            .edited = "pub fn other() {}",
            .kind = .proc_macro,
            .script = false,
        },
        .{
            .dir = "/workspace/helper",
            .src = "pub fn value()->u8 {1}",
            .edited = "pub fn value()->u8 {2}",
            .kind = .lib,
            .script = false,
        },
        .{
            .dir = "/checkout/derive",
            .src = "fn main(){println!(\"cargo::rustc-cfg=one\")}",
            .edited = "fn main(){println!(\"cargo::rustc-cfg=two\")}",
            .kind = .build,
            .script = true,
        },
    };
    for (cases) |case| {
        try dir.dir.createDirPath(t.io, case.dir[1..]);
        const path = try dir.dir.realPathFileAlloc(t.io, case.dir[1..], a);
        const file = try fs.path.join(a, &.{ path, "entry.rs" });
        const helper = Unit{
            .package = .{ .dir = path, .name = "nested", .version = "1.0.0" },
            .target = .{ .kind = case.kind, .name = "nested", .path = "entry.rs" },
            .root = file,
            .crate_name = "nested",
            .edition = .rust2021,
            .features = &.{},
            .cfgs = &.{},
            .env = &.{},
            .run_env = &.{},
            .dependencies = &.{},
            .build_script = null,
            .host = true,
            .harness = false,
        };
        var owner = helper;
        try dir.dir.createDirPath(t.io, "owner");
        owner.package.dir = try dir.dir.realPathFileAlloc(t.io, "owner", a);
        owner.root = try fs.path.join(a, &.{ owner.package.dir, "owner.rs" });
        try dir.dir.writeFile(t.io, .{ .sub_path = "owner/owner.rs", .data = "pub struct Generated;" });
        owner.target.kind = if (case.script) .proc_macro else .build;
        if (case.script) owner.build_script = 0 else owner.dependencies = &.{.{ .extern_name = "helper", .unit = 0 }};
        var before: ?Digest = null;
        for ([_]S{ case.src, case.edited }, 0..) |source, i| {
            try Io.Dir.cwd().writeFile(t.io, .{ .sub_path = file, .data = source });
            const pair = [_]Unit{ helper, owner };
            const results = [_]?Digest{ if (case.script) digest(source) else null, null };
            const keys = try plan(a, t.io, &pair, &results);
            if (i == 0) before = keys[1] else try t.expect(!mem.eql(u8, &before.?, &keys[1]));
            if (case.script) try t.expectError(error.MissingBuildScriptOutput, plan(a, t.io, &pair, &.{ null, null }));
        }
    }
}

test "rust.host what a manifest says of a lint gives a build script another id" {
    const lints = [_]@import("../package/model.zig").Lints{ .unsaid, .{ .ruled = .initFill(.allowed) } };
    var ids: [lints.len]Digest = undefined;
    for (lints, &ids, 0..) |given, *id, i| {
        const script = Unit{
            .package = .{ .dir = "a", .name = "a", .version = "1.0.0", .lints = given },
            .target = .{ .kind = .build, .name = "a", .path = "build.rs" },
            .root = "a/build.rs",
            .crate_name = "a",
            .edition = .rust2021,
            .features = &.{},
            .cfgs = &.{},
            .env = &.{},
            .run_env = &.{},
            .dependencies = &.{},
            .build_script = null,
            .host = true,
            .harness = false,
        };
        id.* = try module(script, .{ .sources = @splat(0) }, &.{});
        for (ids[0..i]) |other| try std.testing.expect(!mem.eql(u8, &other, id));
    }
}

test "rust.host a build script reads what its package declares of the workspace, by name" {
    const t = std.testing;
    const graph = @import("../package/mod.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_]S{ "ws/docs", "ws/crates/a", "ws/apart", "ws/.git", "away", "ws/own" }) |dir| {
        try tmp.dir.createDirPath(t.io, dir);
    }
    for ([_][2]S{
        .{ "ws/docs/note.txt", "1" },
        .{ "ws/NOTICE", "" },
        .{ "ws/.env", "TOKEN=1" },
        .{ "away/secret", "" },
        .{ "ws/crates/a/build.rs", "fn main() {}" },
        .{ "ws/crates/a/main.rs", "fn main() {}" },
        .{ "ws/apart/build.rs", "fn main() {}" },
        .{ "ws/apart/lib.rs", "" },
        .{ "away/build.rs", "fn main() {}" },
        .{ "away/lib.rs", "" },
        .{ "ws/Cargo.toml", "[workspace]\nmembers = ['crates/*']\nexclude = ['apart']\n" },
        // Neither is of the workspace, and the second one says that it is.
        .{
            "ws/apart/Cargo.toml",
            "[package]\nname = 'apart'\nversion = '1.0.0'\n[lib]\npath = 'lib.rs'\n[package.metadata.blaze]\nbuild-reads = ['docs']\n",
        },
        .{
            "away/Cargo.toml",
            "[package]\nname = 'away'\nversion = '1.0.0'\nworkspace = '../ws'\n[lib]\npath = 'lib.rs'\n[package.metadata.blaze]\nbuild-reads = ['docs']\n",
        },
    }) |file| try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    if (@import("builtin").os.tag != .windows) try tmp.dir.symLink(t.io, "../away", "ws/out", .{});
    const root = try tmp.dir.realPathFileAlloc(t.io, "ws", a);
    const Reads = struct {
        fn of(b: A, dir: Io.Dir, home: S, list: S, why: *S) ![]const graph.Unit {
            try dir.writeFile(t.io, .{
                .sub_path = "ws/crates/a/Cargo.toml",
                .data = try std.fmt.allocPrint(
                    b,
                    "[package]\nname = 'a'\nversion = '1.0.0'\n[[bin]]\nname = 'a'\npath = 'main.rs'\n[dependencies]\napart = {{ path = '../../apart' }}\naway = {{ path = '../../../away' }}\n[package.metadata.blaze]\nbuild-reads = {s}\n",
                    .{list},
                ),
            });
            var c: graph.Cache = .{ .a = b, .io = t.io, .until = null, .index_dir = "", .src_dir = "" };
            defer why.* = c.clash;
            return graph.plan(b, &c, try fs.path.join(b, &.{ home, "crates", "a" }), .own);
        }
    };
    var why: S = "";
    var keys: [2][32]u8 = undefined;
    for (&keys, [_]S{ "1", "2" }) |*key, text| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "ws/docs/note.txt", .data = text });
        var scripts: usize = 0;
        for (try Reads.of(a, tmp.dir, root, "['docs', 'NOTICE']", &why)) |unit| {
            if (unit.target.kind != .build) continue;
            scripts += 1;
            const given = reads(unit);
            if (!mem.eql(u8, unit.package.name, "a")) {
                try t.expectEqual(0, given.len);
                continue;
            }
            try t.expectEqual(2, given.len);
            for (given, [_]S{ "docs", "NOTICE" }) |path, name| {
                try t.expectEqualStrings(try fs.path.join(a, &.{ root, name }), path);
            }
            var planner: Planner = .{ .a = a, .io = t.io };
            key.* = try planner.next(unit, &.{}, null);
        }
        try t.expectEqual(3, scripts);
    }
    // An edit runs the script again.
    try t.expect(!mem.eql(u8, &keys[0], &keys[1]));
    for ([_][2]S{
        .{ "['.']", "whole workspace" },
        .{ "['']", "whole workspace" },
        .{ "['../../docs']", "leads upwards" },
        .{ "['docs/../../away']", "leads upwards" },
        .{ "['docs/']", "no plain name" },
        .{ "['/etc/passwd']", "no name in the workspace" },
        .{ "['.env']", "hidden" },
        .{ "['.git']", "hidden" },
        .{ "['docs', 'absent']", "not in the workspace" },
        .{ "['docs/note.txt/deeper']", "not in the workspace" },
        .{ "['out']", "a link in it" },
        .{ "['out/secret']", "a link in it" },
    }) |case| {
        if (@import("builtin").os.tag == .windows and mem.startsWith(u8, case[0], "['out")) continue;
        try t.expectError(error.InvalidBuildReads, Reads.of(a, tmp.dir, root, case[0], &why));
        errdefer std.debug.print("{s}: {s}\n", .{ case[0], why });
        try t.expect(mem.find(u8, why, case[1]) != null);
    }
    for ([_]S{ "'docs'", "[1]" }) |list| {
        try t.expectError(error.InvalidBuildReads, Reads.of(a, tmp.dir, root, list, &why));
    }
}
