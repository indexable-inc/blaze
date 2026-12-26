//! What a script of a package that is being edited depends on, as Cargo has it: with `rerun-if-changed`, only the files
//! that it names. An edit of another file then keeps the script's key, and nothing is compiled or run again.
//! A script without a local watch or environment directive depends on its whole package.
//! Other granted packages are always hashed separately. Published packages never change.
//! DIR/<seed> holds the digest of the package that the script saw, and then the digest and path of each file.
const std = @import("std");
const cache = @import("cache.zig");
const inputs = @import("script_inputs.zig");
const Known = @import("known.zig").Known;
const paths = @import("../paths.zig");
const publication = @import("../../store/publication.zig");
const Unit = @import("../package/units.zig").Unit;
const Directive = @import("directives.zig").Directive;
const Dir = std.Io.Dir;
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const fmt = std.fmt;
const fs = std.fs;
const mem = std.mem;
const Digest = [32]u8;

pub const Reruns = struct {
    script_inputs: ?*inputs.Report = null,
    a: A,
    io: Io,
    dir: Dir,
    /// Packages below these never change.
    published: []const S,
    known: ?*Known = null,
    /// Per-unit scope digest for target build scripts under a non-default build goal (such as `--opt speed` or
    /// `--opt size`). Null entries (and null `scopes`) keep the default unscoped watch seed for `.build` and
    /// host-only scripts.
    scopes: ?[]const ?Digest = null,
    /// By unit of the plan at hand.
    seen: std.AutoHashMapUnmanaged(usize, Seen) = .empty,
    /// By script: the package's digest that its key has.
    trees: std.AutoHashMapUnmanaged(Digest, Digest) = .empty,

    /// `seed` is the script's key without its package's files.
    const Seen = struct { seed: Digest, tree: Digest };

    /// Macros can read any file and name none.
    pub fn owns(r: *const Reruns, unit: Unit, siblings: usize, macros: bool) bool {
        if (unit.target.kind != .build or siblings != 0 or macros) return false;
        for (r.published) |dir| if (paths.below(dir, unit.package.dir) != null) return false;
        return true;
    }

    /// Scopes `seed` to `r.scopes[index]` when `index` is a target build script under a non-default build
    /// configuration. Default `.build` runs and host-only scripts keep `seed` unchanged.
    pub fn watchSeed(r: *const Reruns, seed: Digest, index: usize) Digest {
        const digest = (if (r.scopes) |list| (if (index < list.len) list[index] else null) else null) orelse
            return seed;
        var h = std.crypto.hash.Blake3.init(.{});
        cache.add(&h, "rerun-scope");
        cache.add(&h, &digest);
        cache.add(&h, &seed);
        return cache.finish(&h);
    }

    /// The digest that the package had when the script ran, if nothing changed that the script depends on.
    pub fn tree(r: *const Reruns, a: A, root: S, seed: Digest) !?Digest {
        const text = try publication.read(r.io, r.dir, &fmt.bytesToHex(seed, .lower), a, .@"1") orelse return null;
        var lines = mem.splitScalar(u8, text, '\n');
        const was = try parse(lines.first());
        var observed: std.ArrayList(inputs.Observation) = .empty;
        while (lines.next()) |line| {
            if (line.len == 0) continue;
            if (line.len < 66 or line[64] != ' ') return error.CorruptHostStore;
            const subject = try r.state(a, root, line[65..]) orelse return null;
            if (!mem.eql(u8, &try parse(line[0..64]), &subject.digest)) return null;
            if (r.script_inputs) |report| try observed.append(report.a, subject);
        }
        if (r.script_inputs) |report| try report.watch(seed, observed.items, true);
        return was;
    }

    fn parse(hex: S) !Digest {
        var out: Digest = undefined;
        if (hex.len != 64) return error.CorruptHostStore;
        _ = fmt.hexToBytes(&out, hex) catch return error.CorruptHostStore;
        return out;
    }

    fn absent(file: S, blocked: bool) inputs.Observation {
        var h = std.crypto.hash.Blake3.init(.{});
        cache.add(&h, if (blocked) @errorName(error.NotDir) else @errorName(error.FileNotFound));
        return .{ .path = file, .kind = if (blocked) .not_directory else .missing, .digest = cache.finish(&h) };
    }

    // A watch names an input, never a grant. Reopen every component from its
    // parent on both capture and replay. A link requires the whole package key.
    fn state(r: *const Reruns, a: A, root: S, file: S) !?inputs.Observation {
        const local = if (mem.eql(u8, root, file)) "." else paths.below(root, file) orelse return null;
        if (local.len > fs.max_path_bytes or mem.findScalar(u8, local, 0) != null) return null;
        var dir = try Dir.cwd().openDir(r.io, root, .{ .follow_symlinks = false });
        defer dir.close(r.io);
        var parts = mem.splitScalar(u8, local, fs.path.sep);
        while (parts.next()) |name| {
            if (name.len == 0 or mem.eql(u8, name, "..")) return null;
            if (@import("builtin").os.tag == .windows and mem.findAny(u8, name, "/:") != null) return null;
            const stat = dir.statFile(r.io, name, .{ .follow_symlinks = false }) catch |err| switch (err) {
                error.FileNotFound => return absent(file, false),
                error.NotDir => return absent(file, true),
                else => return err,
            };
            if (stat.kind == .sym_link) return null;
            if (parts.peek() != null) {
                if (stat.kind != .directory) return absent(file, true);
                const child = try dir.openDir(r.io, name, .{ .follow_symlinks = false });
                dir.close(r.io);
                dir = child;
                continue;
            }
            var h = std.crypto.hash.Blake3.init(.{});
            cache.add(&h, @tagName(stat.kind));
            const contents = switch (stat.kind) {
                .directory => try cache.snapshotAt(a, r.io, dir, name, .package, r.known),
                .file => try Known.file(r.known, r.io, dir, name),
                else => return error.UnsupportedHostFile,
            };
            cache.add(&h, &contents);
            return .{
                .path = file,
                .kind = if (stat.kind == .directory) .directory else .file,
                .digest = cache.finish(&h),
            };
        }
        return null;
    }

    /// Unit `index` ran or was found. `compiled` are the files of its program.
    pub fn keep(r: *const Reruns, a: A, index: usize, unit: Unit, compiled: []const S, said: []const Directive) !void {
        const seen = r.seen.get(index) orelse return;
        var files: std.StringArrayHashMapUnmanaged(void) = .empty;
        var named = false;
        for (said) |d| switch (d) {
            .rerun_env => named = true,
            .rerun_path => |file| {
                const whole = try fs.path.resolveAlloc(a, &.{ unit.package.dir, file });
                // An unrecorded path must not opt the package into narrower reuse.
                if (!mem.eql(u8, whole, unit.package.dir) and paths.below(unit.package.dir, whole) == null) continue;
                try files.put(a, whole, {});
                named = true;
            },
            .cfg, .check_cfg, .env, .link_arg, .link_lib, .link_search, .err, .warning, .metadata => {},
        };
        if (!named) return;
        try files.put(a, try fs.path.join(a, &.{ unit.package.dir, "Cargo.toml" }), {});
        for (compiled) |file| try files.put(a, file, {});
        var text = Io.Writer.Allocating.init(a);
        text.writer.print("{x}\n", .{&seen.tree}) catch return error.OutOfMemory;
        var observed: std.ArrayList(inputs.Observation) = .empty;
        for (files.keys()) |file| {
            if (mem.findScalar(u8, file, '\n') != null) return;
            const subject = try r.state(a, unit.package.dir, file) orelse return;
            text.writer.print("{x} {s}\n", .{ &subject.digest, file }) catch return error.OutOfMemory;
            if (r.script_inputs) |report| try observed.append(report.a, subject);
        }
        // Another tree was edited meanwhile, or is the one that this names already.
        if (!mem.eql(u8, &seen.tree, &try cache.snapshot(a, r.io, unit.package.dir, .package, r.known))) return;
        var file = try r.dir.createFileAtomic(r.io, &fmt.bytesToHex(seen.seed, .lower), .{ .replace = true });
        defer file.deinit(r.io);
        try file.file.writeStreamingAll(r.io, text.written());
        try file.replace(r.io);
        if (r.script_inputs) |report| try report.watch(seen.seed, observed.items, false);
    }
};

test "rust.host an edited package keeps a script's key until a file changes that the script named" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "app", "kept" }) |name| try tmp.dir.createDirPath(t.io, name);
    const Put = struct {
        fn put(dir: Dir, name: S, text: S) !void {
            try dir.writeFile(t.io, .{ .sub_path = name, .data = text });
        }
    };
    for ([_]S{ "app/Cargo.toml", "app/build.rs", "app/helper.rs", "app/named", "app/lib.rs" }) |name| {
        try Put.put(tmp.dir, name, "1");
    }
    const app = try fs.path.join(a, &.{ base, "app" });
    const helper = try fs.path.join(a, &.{ app, "helper.rs" });
    const root = try fs.path.join(a, &.{ app, "build.rs" });
    const unit = Unit{
        .package = .{ .dir = app, .name = "app", .version = "1.0.0" },
        .target = .{ .kind = .build, .name = "build", .path = "build.rs" },
        .root = root,
        .crate_name = "build",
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
    const kept = try tmp.dir.openDir(t.io, "kept", .{});
    defer kept.close(t.io);
    const Key = struct {
        fn of(b: A, r: *Reruns, u: Unit) !Digest {
            r.seen = .empty;
            var c: cache.Cache = .{ .arena = b, .runner = .{ .io = t.io, .worker = "" }, .reruns = r };
            var planner: @import("modules.zig").Planner = .{ .a = b, .io = t.io, .cache = &c };
            return planner.next(u, &.{}, null);
        }
    };
    var r: Reruns = .{ .a = a, .io = t.io, .dir = kept, .published = &.{} };
    const outside = Directive{ .rerun_path = try fs.path.join(a, &.{ base, "outside" }) };
    const said = [_]Directive{
        .{ .rerun_path = "named" },
        .{ .rerun_path = "absent" },
        .{ .rerun_path = "parent/nested/input" },
        outside,
    };
    const first = try Key.of(a, &r, unit);
    // One that names nothing depends on all.
    try r.keep(a, 0, unit, &.{ root, helper }, &.{.{ .cfg = "x" }});
    try Put.put(tmp.dir, "app/lib.rs", "2");
    const no_watch = try Key.of(a, &r, unit);
    try t.expect(!mem.eql(u8, &first, &no_watch));
    try r.keep(a, 0, unit, &.{ root, helper }, &.{outside});
    try Put.put(tmp.dir, "app/lib.rs", "changed");
    const second = try Key.of(a, &r, unit);
    try t.expect(!mem.eql(u8, &no_watch, &second));
    var buffer = Io.Writer.Allocating.init(a);
    var report: inputs.Report = .{ .a = a, .out = &buffer.writer };
    r.script_inputs = &report;
    const seed = r.seen.get(0).?.seed;
    try r.keep(a, 0, unit, &.{ root, helper }, &said);
    const fresh = report.watches.get(seed).?;
    try t.expect(!fresh.reused);
    try t.expectEqual(.missing, fresh.values[1].kind);
    try Put.put(tmp.dir, "app/lib.rs", "3");
    try t.expectEqual(second, try Key.of(a, &r, unit));
    const reused = report.watches.get(seed).?;
    try t.expect(reused.reused);
    try t.expectEqualDeep(fresh.values, reused.values);
    // The tree is not the one that the script saw, so it says nothing new about it.
    try r.keep(a, 0, unit, &.{root}, &said);
    // A missing parent and an existing non-directory parent give different errors on POSIX.
    if (@import("builtin").os.tag != .windows) {
        try Put.put(tmp.dir, "app/parent", "");
        try t.expect(!mem.eql(u8, &second, &try Key.of(a, &r, unit)));
        try tmp.dir.deleteFile(t.io, "app/parent");
    }
    for ([_]S{ "app/helper.rs", "app/build.rs", "app/Cargo.toml", "app/named", "app/absent" }) |name| {
        try Put.put(tmp.dir, name, "2");
        try t.expect(!mem.eql(u8, &second, &try Key.of(a, &r, unit)));
        if (mem.eql(u8, name, "app/absent")) continue;
        try Put.put(tmp.dir, name, "1");
        try t.expectEqual(second, try Key.of(a, &r, unit));
    }
    try Put.put(tmp.dir, "app/absent", "");
    const empty = try Key.of(a, &r, unit);
    try r.keep(a, 0, unit, &.{ root, helper }, &said);
    try tmp.dir.deleteFile(t.io, "app/absent");
    try tmp.dir.createDirPath(t.io, "app/absent");
    try t.expect(!mem.eql(u8, &empty, &try Key.of(a, &r, unit)));
    r.published = &.{base};
    try t.expect(!r.owns(unit, 0, false));
}

test "rust.host a watch cannot follow a replaced parent outside its package" {
    const t = std.testing;
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "app/docs");
    try tmp.dir.createDirPath(t.io, "external");
    for ([_]S{ "app/docs/note", "external/note" }) |path| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = path, .data = "same" });
    }
    const root = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    const file = try tmp.dir.realPathFileAlloc(t.io, "app/docs/note", a);
    const external = try tmp.dir.realPathFileAlloc(t.io, "external", a);
    const r = Reruns{ .a = a, .io = t.io, .dir = tmp.dir, .published = &.{} };
    const seed: Digest = @splat(1);
    const tree: Digest = @splat(2);
    const docs = try tmp.dir.realPathFileAlloc(t.io, "app/docs", a);
    const before = (try r.state(a, root, docs)).?;
    try t.expectEqual(.directory, before.kind);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/docs/added", .data = "" });
    const after = (try r.state(a, root, docs)).?;
    try t.expect(!mem.eql(u8, &before.digest, &after.digest));
    const was = (try r.state(a, root, file)).?;
    const record = try fmt.allocPrint(a, "{x}\n{x} {s}\n", .{ &tree, &was.digest, file });
    try tmp.dir.writeFile(t.io, .{ .sub_path = &fmt.bytesToHex(seed, .lower), .data = record });
    try t.expectEqual(tree, (try r.tree(a, root, seed)).?);
    try tmp.dir.rename("app/docs", tmp.dir, "app/saved", t.io);
    try tmp.dir.symLink(t.io, external, "app/docs", .{ .is_directory = true });
    try t.expectEqual(null, try r.tree(a, root, seed));
    try t.expectEqual(null, try r.state(a, root, file));
    try t.expectEqual(null, try r.state(a, root, docs));
    try t.expectEqual(null, try r.state(a, root, external));
}

test "rust.host alternating build goals and cfg overrides isolate rerun-if-changed watches" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "app", "kept" }) |name| try tmp.dir.createDirPath(t.io, name);
    for ([_]S{
        "app/Cargo.toml", "app/build.rs", "app/fast.c", "app/debug.c", "app/checked.c", "app/unchecked.c", "app/lib.rs",
    }) |name| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = "1" });
    }
    const app = try fs.path.join(a, &.{ base, "app" });
    const root = try fs.path.join(a, &.{ app, "build.rs" });
    const unit = Unit{
        .package = .{ .dir = app, .name = "app", .version = "1.0.0" },
        .target = .{ .kind = .build, .name = "build", .path = "build.rs" },
        .root = root,
        .crate_name = "build",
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
    const kept = try tmp.dir.openDir(t.io, "kept", .{});
    defer kept.close(t.io);
    const planKey = struct {
        fn f(b: A, dir: Dir, scopes: ?[]const ?Digest, u: Unit, watch: ?S) !Digest {
            var r: Reruns = .{
                .a = b,
                .io = t.io,
                .dir = dir,
                .published = &.{},
                .scopes = scopes,
            };
            var c: cache.Cache = .{ .arena = b, .runner = .{ .io = t.io, .worker = "" }, .reruns = &r };
            var planner: @import("modules.zig").Planner = .{ .a = b, .io = t.io, .cache = &c };
            const key = try planner.next(u, &.{}, null);
            if (watch) |path| try r.keep(b, 0, u, &.{u.root}, &.{.{ .rerun_path = path }});
            return key;
        }
    }.f;

    const images = @import("images.zig");
    const m = @import("../package/model.zig");
    const targets = [_]m.Target{
        .{ .kind = .build, .name = "build", .path = "build.rs" },
        .{ .kind = .lib, .name = "lib", .path = "lib.rs" },
    };
    const checked_nodes = [_]m.Node{.{
        .pkg = .{ .name = "dep", .version = "1.0.0", .dir = app, .targets = &targets },
        .root = true,
        .host = false,
        .features = &.{},
        .edges = &.{},
    }};
    var unchecked_nodes = checked_nodes;
    unchecked_nodes[0].checks = .none;
    const opts: m.Options = .{
        .host = "x86_64-unknown-linux-gnu",
        .target = "x86_64-unknown-linux-gnu",
        .profile = .optimized,
    };
    const checked_units = try @import("../package/units.zig").emit(a, &checked_nodes, opts);
    const unchecked_units = try @import("../package/units.zig").emit(a, &unchecked_nodes, opts);
    const checked_scopes = try images.targetScriptScopes(
        a,
        checked_units,
        try images.targetReachable(a, checked_units, null),
        .{ .goal = .speed, .profile = .optimized },
    );
    const unchecked_scopes = try images.targetScriptScopes(
        a,
        unchecked_units,
        try images.targetReachable(a, unchecked_units, null),
        .{ .goal = .speed, .profile = .optimized },
    );
    try t.expect(!mem.eql(u8, &checked_scopes[0].?, &unchecked_scopes[0].?));

    // 1. Alternating `--opt speed` and `--opt build` with distinct watches.
    const speed_initial = try planKey(a, kept, checked_scopes, unit, "fast.c");
    const build_initial = try planKey(a, kept, null, unit, "debug.c");
    try t.expectEqual(speed_initial, build_initial);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/fast.c", .data = "2" });
    try t.expect(!mem.eql(u8, &speed_initial, &try planKey(a, kept, checked_scopes, unit, null)));
    try t.expectEqual(build_initial, try planKey(a, kept, null, unit, null));

    // 2. Host-only scripts (`scopes[0] == null`) keep the default unscoped seed.
    const host_only = [_]?Digest{null};
    try t.expectEqual(build_initial, try planKey(a, kept, &host_only, unit, null));

    // 3. Alternating workspace-level package check overrides under `--opt speed` keep isolated watches:
    //    editing `checked.c` while the override is disabled must invalidate when the override is restored.
    const checked_key = try planKey(a, kept, checked_scopes, unit, "checked.c");
    _ = try planKey(a, kept, unchecked_scopes, unit, "unchecked.c");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/checked.c", .data = "2" });
    try t.expect(!mem.eql(u8, &checked_key, &try planKey(a, kept, checked_scopes, unit, null)));
    // Meanwhile, the unchecked override's own watch (`unchecked.c`) is still intact.
    try t.expectEqual(checked_key, try planKey(a, kept, unchecked_scopes, unit, null));

    // 4. Alternating check overrides on a `links` dependency also isolate the parent script's watch scope:
    //    when the dependency toggles `checks`, the parent's `DEP_*` metadata can change its watch list.
    const parent_nodes = [_]m.Node{
        .{
            .pkg = .{
                .name = "parent",
                .version = "1.0.0",
                .dir = app,
                .targets = &targets,
                .deps = &.{.{ .name = "dep", .package = "dep" }},
            },
            .root = true,
            .host = false,
            .features = &.{},
            .edges = &.{.{ .dep = 0, .node = 1 }},
        },
        .{
            .pkg = .{
                .name = "dep",
                .version = "1.0.0",
                .dir = try fs.path.join(a, &.{ base, "dep" }),
                .links = "native",
                .targets = &targets,
            },
            .root = false,
            .host = false,
            .features = &.{},
            .edges = &.{},
        },
    };
    var parent_dep_unchecked = parent_nodes;
    parent_dep_unchecked[1].checks = .none;
    const p_checked_units = try @import("../package/units.zig").emit(a, &parent_nodes, opts);
    const p_unchecked_units = try @import("../package/units.zig").emit(a, &parent_dep_unchecked, opts);
    const p_checked_scopes = try images.targetScriptScopes(
        a,
        p_checked_units,
        try images.targetReachable(a, p_checked_units, null),
        .{ .goal = .speed, .profile = .optimized },
    );
    const p_unchecked_scopes = try images.targetScriptScopes(
        a,
        p_unchecked_units,
        try images.targetReachable(a, p_unchecked_units, null),
        .{ .goal = .speed, .profile = .optimized },
    );
    const parent_script = for (p_checked_units, 0..) |u, i| {
        if (u.target.kind == .build and mem.eql(u8, u.package.name, "parent")) break i;
    } else unreachable;
    try t.expect(!mem.eql(u8, &p_checked_scopes[parent_script].?, &p_unchecked_scopes[parent_script].?));
    const p_checked_only = [_]?Digest{p_checked_scopes[parent_script]};
    const p_unchecked_only = [_]?Digest{p_unchecked_scopes[parent_script]};
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/checked.c", .data = "1" });
    const parent_checked_key = try planKey(a, kept, &p_checked_only, unit, "checked.c");
    _ = try planKey(a, kept, &p_unchecked_only, unit, "unchecked.c");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/checked.c", .data = "3" });
    try t.expect(!mem.eql(u8, &parent_checked_key, &try planKey(a, kept, &p_checked_only, unit, null)));
    try t.expectEqual(parent_checked_key, try planKey(a, kept, &p_unchecked_only, unit, null));

    // 5. A host-only parent whose `links` dependency is shared with the target also receives a distinct watch scope
    //    under `--opt speed`, while keeping its default runtime and legacy `.build` seed.
    const app_targets = [_]m.Target{
        .{ .kind = .build, .name = "build", .path = "build.rs" },
        .{ .kind = .lib, .name = "app", .path = "lib.rs" },
    };
    const host_parent_targets = [_]m.Target{
        .{ .kind = .build, .name = "build", .path = "build.rs" },
        .{ .kind = .lib, .name = "host_parent", .path = "lib.rs" },
    };
    const shared_targets = [_]m.Target{
        .{ .kind = .build, .name = "build", .path = "build.rs" },
        .{ .kind = .lib, .name = "shared_sys", .path = "lib.rs" },
    };
    const mixed_nodes = [_]m.Node{
        .{
            .pkg = .{
                .name = "app",
                .version = "1.0.0",
                .dir = try fs.path.join(a, &.{ base, "root-app" }),
                .targets = &app_targets,
                .deps = &.{
                    .{ .name = "shared_sys", .package = "shared-sys" },
                    .{ .name = "host_parent", .package = "host-parent", .kind = .build },
                },
            },
            .root = true,
            .host = false,
            .features = &.{},
            .edges = &.{ .{ .dep = 0, .node = 1 }, .{ .dep = 1, .node = 2 } },
        },
        .{
            .pkg = .{
                .name = "shared-sys",
                .version = "1.0.0",
                .dir = try fs.path.join(a, &.{ base, "shared-sys" }),
                .links = "shared_c",
                .targets = &shared_targets,
            },
            .root = false,
            .host = false,
            .features = &.{},
            .edges = &.{},
        },
        .{
            .pkg = .{
                .name = "host-parent",
                .version = "1.0.0",
                .dir = app,
                .targets = &host_parent_targets,
                .deps = &.{.{ .name = "shared_sys", .package = "shared-sys" }},
            },
            .root = false,
            .host = true,
            .features = &.{},
            .edges = &.{.{ .dep = 0, .node = 3 }},
        },
        .{
            .pkg = .{
                .name = "shared-sys",
                .version = "1.0.0",
                .dir = try fs.path.join(a, &.{ base, "shared-sys" }),
                .links = "shared_c",
                .targets = &shared_targets,
            },
            .root = false,
            .host = true,
            .features = &.{},
            .edges = &.{},
        },
    };
    const dev_opts: m.Options = .{
        .host = "x86_64-unknown-linux-gnu",
        .target = "x86_64-unknown-linux-gnu",
        .profile = .dev,
    };
    const mixed_units = try @import("../package/units.zig").emit(a, &mixed_nodes, dev_opts);
    const mixed_reached = try images.targetReachable(a, mixed_units, null);
    const mixed_speed_scopes = try images.targetScriptScopes(
        a,
        mixed_units,
        mixed_reached,
        .{ .goal = .speed, .profile = .dev },
    );
    const host_parent_script = for (mixed_units, 0..) |u, i| {
        if (u.target.kind == .build and mem.eql(u8, u.package.name, "host-parent")) break i;
    } else unreachable;
    try t.expect(mixed_speed_scopes[host_parent_script] != null);
    const mixed_build_scopes = try images.targetScriptScopes(a, mixed_units, mixed_reached, .{});
    try t.expect(mixed_build_scopes[host_parent_script] == null);
    try tmp.dir.createDirPath(t.io, "kept-mixed");
    const kept_mixed = try tmp.dir.openDir(t.io, "kept-mixed", .{});
    defer kept_mixed.close(t.io);
    const hp_speed_only = [_]?Digest{mixed_speed_scopes[host_parent_script]};
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/fast.c", .data = "1" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/debug.c", .data = "1" });
    const hp_speed_key = try planKey(a, kept_mixed, &hp_speed_only, unit, "fast.c");
    const hp_build_key = try planKey(a, kept_mixed, null, unit, "debug.c");
    try t.expectEqual(hp_speed_key, hp_build_key);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/fast.c", .data = "4" });
    try t.expect(!mem.eql(u8, &hp_speed_key, &try planKey(a, kept_mixed, &hp_speed_only, unit, null)));
    try t.expectEqual(hp_build_key, try planKey(a, kept_mixed, null, unit, null));
}
