//! Dev dependencies can depend back on the library. Emit harnesses last.
const std = @import("std");
const m = @import("model.zig");
const cfg = @import("cfg.zig");
const S = m.S;
const A = std.mem.Allocator;
const environment = @import("environment.zig");
const ArrayList = std.ArrayList;
const mem = std.mem;
const testing = std.testing;
const Env = ArrayList(m.Env);

pub const Dependency = struct { extern_name: S, unit: usize };
pub const Unit = struct {
    package: m.Package,
    /// Selected by the caller, as for CARGO_PRIMARY_PACKAGE.
    primary: bool = false,
    target: m.Target,
    crate_name: S,
    root: S,
    edition: m.Edition,
    features: []const S,
    cfgs: []const S,
    env: []const m.Env,
    /// Executor supplies output paths, compiler, jobs and DEP_* values.
    run_env: []const m.Env,
    dependencies: []const Dependency,
    build_script: ?usize,
    host: bool,
    harness: bool,
    /// The system that it is built for. A session has the crates of one: see `front.Plan.half`.
    triple: S = "",
    metadata_sources: []const environment.Source = &.{},
};

const State = struct {
    mark: enum { unseen, active, done } = .unseen,
    next: usize = 0,
    lib: ?usize = null,
    script: ?usize = null,
};

pub fn emit(a: A, nodes: []const m.Node, opts: m.Options) ![]const Unit {
    return emitDiagnosed(a, nodes, opts, null);
}

pub fn emitDiagnosed(a: A, nodes: []const m.Node, opts: m.Options, why: ?*S) ![]const Unit {
    const state = try a.alloc(State, nodes.len);
    @memset(state, .{});
    var plan: Plan = .{ .a = a, .opts = opts, .state = state, .why = why };
    try plan.units.ensureTotalCapacity(a, nodes.len);
    var stack: ArrayList(usize) = .empty;
    for (state, 0..) |s, start| {
        if (s.mark == .done) continue;
        try stack.append(a, start);
        while (stack.getLastOrNull()) |i| {
            const current = &state[i];
            const n = nodes[i];
            current.mark = .active;
            if (current.next < n.edges.len) {
                const e = n.edges[current.next];
                current.next += 1;
                if (e.dep >= n.pkg.deps.len or e.node >= nodes.len) return error.InvalidPackageEdge;
                if (n.pkg.deps[e.dep].kind == .dev) continue;
                switch (state[e.node].mark) {
                    .done => continue,
                    .active => {
                        if (why) |message| {
                            const start_at = mem.findScalar(usize, stack.items, e.node) orelse
                                return error.InvalidPackageEdge;
                            var names: ArrayList(S) = .empty;
                            for (stack.items[start_at..]) |id| try names.append(a, nodes[id].pkg.name);
                            try names.append(a, nodes[e.node].pkg.name);
                            message.* = try mem.join(a, " -> ", names.items);
                        }
                        return error.PackageCycle;
                    },
                    .unseen => try stack.append(a, e.node),
                }
                continue;
            }
            for (n.pkg.targets) |t| {
                if (t.kind == .build) {
                    if (current.script != null) return error.MultipleBuildScripts;
                    current.script = try plan.add(n, t, null, null, false);
                }
            }
            for (n.pkg.targets) |t| switch (t.kind) {
                .lib, .proc_macro => {
                    if (current.lib != null) return error.MultipleLibraries;
                    current.lib = try plan.add(n, t, current.script, null, false);
                },
                .bin, .build, .@"test" => {},
            };
            if (current.lib == null and !n.root) {
                if (why) |to| {
                    to.* = try std.fmt.allocPrint(a, "{s} {s} has no library", .{ n.pkg.name, n.pkg.version });
                }
                return error.MissingLibraryTarget;
            }
            current.mark = .done;
            _ = stack.pop();
        }
    }
    for (nodes, state) |n, s| {
        if (!n.root) continue;
        var starts = false;
        for (n.pkg.targets) |t| {
            switch (t.kind) {
                .build => continue,
                .lib, .proc_macro => if (!opts.testing or t.tests != .harness) continue,
                .bin, .@"test" => if ((opts.testing and t.tests != .harness) or !try enabled(n, t)) continue,
            }
            starts = starts or t.kind == .@"test";
            _ = try plan.add(n, t, s.script, if (t.kind == .bin or t.kind == .@"test") s.lib else null, opts.testing);
        }
        // Tests in files of their own start the package's programs.
        if (opts.testing and starts) {
            for (n.pkg.targets) |t| {
                if (t.kind == .bin and try enabled(n, t)) {
                    _ = try plan.add(n, t, s.script, s.lib, false);
                }
            }
        }
    }
    return plan.units.items;
}

/// Whether the package has the features that the target asks for.
fn enabled(n: m.Node, t: m.Target) !bool {
    for (t.required) |feature| {
        if (mem.findScalar(u8, feature, '/') != null) return error.DependencyRequiredFeature;
        for (n.features) |f| {
            if (mem.eql(u8, f, feature)) break;
        } else return false;
    }
    return true;
}

/// Where a build writes the program `name` of the package in `dir`.
pub fn program(a: A, dir: S, name: S, triple: S) !S {
    const file = if (mem.find(u8, triple, "-windows-") == null) name else try mem.concat(a, u8, &.{ name, ".exe" });
    return std.fs.path.join(a, &.{ dir, "target", "blaze", file });
}

/// A test in a file of its own reads this as it is compiled, so the folder has one place, unlike the others that a test
/// gets. It is there and empty when such a program starts, and gone when it has ended: `project/test_folders.zig`.
pub const target_temp = "CARGO_TARGET_TMPDIR";
/// Below the package's folder.
pub const target_temp_in = [_]S{ "target", "blaze", "tmp" };

/// With a program's name after it: what tells a test where that program is, as it is compiled and as it runs.
pub const program_env = "CARGO_BIN_EXE_";

pub fn normalized(a: A, name: S) !S {
    if (mem.findScalar(u8, name, '-') == null) return name;
    return mem.replaceOwned(u8, a, name, "-", "_");
}

const Externs = struct {
    list: ArrayList(Dependency) = .empty,
    names: std.StringHashMapUnmanaged(usize) = .empty,

    fn put(self: *Externs, a: A, name: S, unit: usize) !void {
        const slot = try self.names.getOrPut(a, name);
        if (slot.found_existing) {
            if (slot.value_ptr.* != unit) return error.AmbiguousExtern;
            return;
        }
        slot.value_ptr.* = unit;
        try self.list.append(a, .{ .extern_name = name, .unit = unit });
    }
};

const Plan = struct {
    a: A,
    opts: m.Options,
    state: []const State,
    why: ?*S,
    units: ArrayList(Unit) = .empty,
    /// By root file: the libraries and scripts that `add` made.
    made: std.StringHashMapUnmanaged(ArrayList(usize)) = .empty,

    /// The unit for `t`. A package that scripts or macros use and the program too has two nodes. Where both compile the
    /// same they are one crate, as for cargo: a second one costs a second check, and its key names no crate alone.
    fn add(self: *Plan, n: m.Node, t: m.Target, script: ?usize, own_lib: ?usize, harness: bool) !usize {
        const a = self.a;
        const build = t.kind == .build;
        const host = n.host or build or t.kind == .proc_macro;
        const triple = if (host) self.opts.host else self.opts.target;
        const name = try normalized(a, t.name);
        var deps: Externs = .{};
        var metadata: ArrayList(environment.Source) = .empty;
        for (n.edges) |edge| {
            const d = n.pkg.deps[edge.dep];
            // Metadata crosses one normal edge. Build dependencies only compile the script.
            if (build and d.kind == .normal) {
                const child = self.state[edge.node];
                const lib = child.lib orelse return error.MissingLibraryTarget;
                if (self.units.items[lib].package.links) |links| {
                    try metadata.append(a, .{
                        .links = links,
                        .script = child.script orelse return error.MissingLinksScript,
                    });
                }
            }
            if ((d.kind == .build) != build or (d.kind == .dev and !harness)) continue;
            const index = self.state[edge.node].lib orelse return error.MissingLibraryTarget;
            const aliased = !d.renamed and
                self.units.items[index].package.alias != null and
                mem.eql(u8, self.units.items[index].package.alias.?, d.package);
            const external = if (d.renamed or aliased)
                try normalized(a, d.name)
            else
                self.units.items[index].crate_name;
            deps.put(a, external, index) catch |err| {
                if (err == error.AmbiguousExtern) {
                    if (self.why) |to| {
                        const text = "{s} {s} has two crates of the name {s}";
                        to.* = try std.fmt.allocPrint(a, text, .{ n.pkg.name, n.pkg.version, external });
                    }
                }
                return err;
            };
        }
        if (own_lib) |lib| {
            try deps.put(a, self.units.items[lib].crate_name, lib);
            if (n.pkg.alias) |alias| try deps.put(a, try normalized(a, alias), lib);
        }
        var env: Env = .empty;
        try env.appendSlice(a, n.pkg.env);
        try env.append(a, .{ .name = "CARGO_CRATE_NAME", .value = name });
        if (t.kind == .bin) try env.append(a, .{ .name = "CARGO_BIN_NAME", .value = t.name });
        if (t.kind == .@"test") {
            for (n.pkg.targets) |p| {
                if (p.kind == .bin and try enabled(n, p)) {
                    try env.append(a, .{
                        .name = try mem.concat(a, u8, &.{ program_env, p.name }),
                        .value = try program(a, n.pkg.dir, p.name, triple),
                    });
                }
            }
        }
        if (t.kind == .@"test") {
            try env.append(a, .{
                .name = target_temp,
                .value = try std.fs.path.join(a, &(.{n.pkg.dir} ++ target_temp_in ++ .{t.name})),
            });
        }
        if (n.root) try env.append(a, .{ .name = "CARGO_PRIMARY_PACKAGE", .value = "1" });
        var flags: ArrayList(S) = .empty;
        for (try cfg.flags(triple, if (host) .host else .target)) |flag| {
            if (host or (self.opts.profile.has(flag) and n.checks.has(flag))) try flags.append(a, flag);
        }
        if (t.kind == .proc_macro) try flags.append(a, "proc_macro");
        if (harness) try flags.append(a, "test");
        for (n.features) |feature| try flags.append(a, try std.fmt.allocPrint(a, "feature=\"{s}\"", .{feature}));
        const unit: Unit = .{
            .package = n.pkg,
            .primary = n.root,
            .target = t,
            .crate_name = name,
            .root = try std.fs.path.resolveAlloc(a, &.{ n.pkg.dir, t.path }),
            .edition = t.edition orelse n.pkg.edition,
            .features = n.features,
            .cfgs = flags.items,
            .env = env.items,
            .run_env = if (build) try environment.planned(a, n, self.opts) else &.{},
            .dependencies = deps.list.items,
            .metadata_sources = metadata.items,
            .build_script = script,
            .host = host,
            .harness = harness,
            .triple = triple,
        };
        const id = self.units.items.len;
        if (t.kind != .bin and !harness) {
            const slot = try self.made.getOrPut(a, unit.root);
            if (!slot.found_existing) slot.value_ptr.* = .empty;
            for (slot.value_ptr.items) |i| {
                if (alike(self.units.items[i], unit)) {
                    // `host/modules.zig` names what macros and scripts are compiled from as units for the host.
                    self.units.items[i].host = self.units.items[i].host or host;
                    return i;
                }
            }
            try slot.value_ptr.append(a, id);
        }
        try self.units.append(a, unit);
        return id;
    }
};

/// Everything but `host`. What that decides is in the cfgs and in what a script is told.
fn alike(x: Unit, y: Unit) bool {
    inline for (comptime std.meta.fieldNames(Unit)) |name| {
        if (comptime mem.eql(u8, name, "host")) continue;
        if (comptime mem.eql(u8, name, "package")) {
            if (!mem.eql(u8, x.package.dir, y.package.dir)) return false;
        } else if (!equal(@FieldType(Unit, name), @field(x, name), @field(y, name))) return false;
    }
    return true;
}

fn equal(comptime T: type, x: T, y: T) bool {
    switch (@typeInfo(T)) {
        .pointer => |p| {
            if (p.child == u8) return mem.eql(u8, x, y);
            if (x.len != y.len) return false;
            for (x, y) |a, b| if (!equal(p.child, a, b)) return false;
        },
        .@"struct" => inline for (comptime std.meta.fieldNames(T)) |name| {
            if (!equal(@FieldType(T, name), @field(x, name), @field(y, name))) return false;
        },
        .optional => |o| return if (x) |a| if (y) |b| equal(o.child, a, b) else false else y == null,
        else => return x == y,
    }
    return true;
}

pub fn debug(units: []const Unit, w: *std.Io.Writer) !void {
    for (units, 0..) |u, i| {
        try w.print("{d} {s}@{s} {s} {s} {s} {s} edition={s}", .{
            i,                                u.package.name,          u.package.version,
            if (u.host) "host" else "target", @tagName(u.target.kind), u.crate_name,
            u.root,                           u.edition.name(),
        });
        if (u.harness) try w.writeAll(" --test");
        if (u.build_script) |build| try w.print(" build={d}", .{build});
        for (u.features) |feature| try w.print(" +{s}", .{feature});
        for (u.dependencies) |dep| try w.print(" {s}={d}", .{ dep.extern_name, dep.unit });
        try w.writeByte('\n');
    }
}

test "rust.package units order scripts, libraries, binaries and dev cycles" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var nodes = [_]m.Node{
        .{
            .pkg = .{
                .name = "app",
                .version = "1.0.0",
                .dir = "app",
                .deps = &.{
                    .{ .name = "build-tool", .package = "tool", .renamed = true, .kind = .build },
                    .{ .name = "tool", .package = "tool", .kind = .dev },
                },
                .targets = &.{
                    .{ .kind = .bin, .name = "run-app", .path = "src/main.rs" },
                    .{ .kind = .bin, .name = "other", .path = "other.rs", .required = &.{"absent"} },
                    .{ .kind = .lib, .name = "inner", .path = "src/lib.rs" },
                    .{ .kind = .build, .name = "build-script-build", .path = "build.rs" },
                },
            },
            .root = true,
            .host = false,
            .features = &.{"a-b"},
            .edges = &.{
                .{ .dep = 0, .node = 1 },
                .{ .dep = 1, .node = 1 },
            },
        },
        .{
            .pkg = .{
                .name = "tool",
                .version = "1.0.0",
                .dir = "tool",
                .targets = &.{.{ .kind = .lib, .name = "tool_impl", .path = "src/lib.rs" }},
            },
            .root = false,
            .host = true,
            .features = &.{},
            .edges = &.{},
        },
    };
    const expect = testing.expect;
    const result = try emit(a, &nodes, .own);
    try expect(result.len == 4 and result[1].host and result[2].build_script == 1);
    try testing.expectEqualStrings("build_tool", result[1].dependencies[0].extern_name);
    try expect(result[2].dependencies.len == 0 and result[3].dependencies[0].unit == 2);
    for (result[1].run_env) |v| {
        if (mem.eql(u8, v.name, "CARGO_FEATURE_A_B")) break;
    } else return error.MissingBuildFeature;
    const tests = try emit(a, &nodes, .{ .host = m.machine, .target = m.machine, .testing = true });
    try expect(tests.len == 5 and tests[4].harness);
    try testing.expectEqualStrings("tool_impl", tests[4].dependencies[0].extern_name);
    // A test in a file of its own also needs the programs that it can start, and is told where they are.
    const targets = nodes[0].pkg.targets;
    nodes[0].pkg.targets = try mem.concat(
        a,
        m.Target,
        &.{ targets, &.{.{ .kind = .@"test", .name = "cli", .path = "tests/cli.rs" }} },
    );
    const starting = try emit(a, &nodes, .{ .host = m.machine, .target = m.machine, .testing = true });
    nodes[0].pkg.targets = targets;
    try expect(starting.len == 7 and
        starting[5].target.kind == .@"test" and
        starting[6].target.kind == .bin and
        !starting[6].harness);
    var told: usize = 0;
    for (starting[5].env) |v| {
        if (mem.startsWith(u8, v.name, program_env)) {
            try testing.expectEqualStrings(program_env ++ "run-app", v.name);
            try testing.expectEqualStrings(try program(a, "app", "run-app", m.machine), v.value);
            told += 1;
        }
    }
    try expect(told == 1);
    nodes[0].pkg.deps = &.{
        nodes[0].pkg.deps[0],
        .{ .name = "tool", .package = "tool", .renamed = true, .kind = .dev },
    };
    try testing.expectEqualStrings(
        "tool",
        (try emit(a, &nodes, .{
            .host = m.machine,
            .target = m.machine,
            .testing = true,
        }))[4].dependencies[0].extern_name,
    );
    nodes[1].pkg.deps = &.{.{ .name = "app", .package = "app" }};
    nodes[1].edges = &.{.{ .dep = 0, .node = 0 }};
    try testing.expectError(error.PackageCycle, emit(a, &nodes, .own));
    nodes[0].edges = nodes[0].edges[1..];
    _ = try emit(a, &nodes, .{ .host = m.machine, .target = m.machine, .testing = true });
    var buf: [2048]u8 = undefined;
    var writer: std.Io.Writer = .fixed(&buf);
    try debug(result, &writer);
    try expect(mem.find(u8, writer.buffered(), "build_tool=0") != null);
}

test "rust.package scripts compile for host and query target" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const opts = m.Options{ .host = "aarch64-apple-darwin", .target = "x86_64-unknown-linux-gnu" };
    const nodes = [_]m.Node{.{
        .pkg = .{
            .name = "cross",
            .version = "1.0.0",
            .dir = "cross",
            .links = "native",
            .targets = &.{
                .{ .kind = .build, .name = "build-script-build", .path = "build.rs" },
                .{ .kind = .bin, .name = "cross", .path = "src/main.rs", .edition = .rust2021 },
            },
        },
        .root = true,
        .host = false,
        .features = &.{},
        .edges = &.{},
    }};
    const result = try emit(arena.allocator(), &nodes, opts);
    try testing.expect(result.len == 2 and result[0].host and !result[1].host);
    try testing.expectEqual(m.Edition.rust2021, result[1].edition);
    for (result[0].cfgs) |flag| {
        if (mem.eql(u8, flag, "target_arch=\"aarch64\"")) break;
    } else return error.MissingHostCfg;
    for ([_][2]S{
        .{ "TARGET", opts.target },
        .{ "HOST", opts.host },
        .{ "CARGO_MANIFEST_LINKS", "native" },
        .{ "CARGO_CFG_TARGET_ARCH", "x86_64" },
    }) |pair| {
        for (result[0].run_env) |v| {
            if (mem.eql(u8, v.name, pair[0])) {
                try testing.expectEqualStrings(pair[1], v.value);
                break;
            }
        } else return error.MissingScriptVariable;
    }
    // Neither the program of a script nor what it is told depends on the profile of the code that it is for.
    var released = opts;
    released.profile = .release;
    var unchecked = nodes;
    unchecked[0].checks = .none;
    for ([_][]const Unit{
        try emit(arena.allocator(), &nodes, released),
        try emit(arena.allocator(), &unchecked, opts),
    }) |other| {
        try testing.expectEqualDeep(result[0], other[0]);
        try testing.expectEqual(result[1].cfgs.len - 3, other[1].cfgs.len);
    }
}

test "rust.package a package for the host and the program is one crate where both compile the same" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const lib: m.Target = .{ .kind = .lib, .name = "both", .path = "src/lib.rs" };
    const both: m.Package = .{
        .name = "both",
        .version = "1.0.0",
        .dir = "both",
        .targets = &.{ lib, .{ .kind = .build, .name = "build-script-build", .path = "build.rs" } },
    };
    const app: m.Package = .{
        .name = "app",
        .version = "1.0.0",
        .dir = "app",
        .deps = &.{ .{ .name = "both", .package = "both" }, .{ .name = "both", .package = "both", .kind = .build } },
        .targets = &.{
            .{ .kind = .lib, .name = "app", .path = "src/lib.rs" },
            .{ .kind = .build, .name = "build-script-build", .path = "build.rs" },
        },
    };
    for ([_][]const S{ &.{}, &.{"more"} }, [_]bool{ true, false }) |features, same| {
        // Scripts unwind, and a program for this machine may not.
        const one = same and try cfg.panic(m.machine, .target) == .unwind;
        const nodes = [_]m.Node{
            .{
                .pkg = app,
                .root = true,
                .host = false,
                .features = &.{},
                .edges = &.{ .{ .dep = 0, .node = 1 }, .{ .dep = 1, .node = 2 } },
            },
            .{ .pkg = both, .root = false, .host = false, .features = &.{}, .edges = &.{} },
            .{ .pkg = both, .root = false, .host = true, .features = features, .edges = &.{} },
        };
        const units = try emit(a, &nodes, .own);
        try testing.expectEqual(@as(usize, if (one) 4 else 6), units.len);
        const app_lib = units[units.len - 1];
        const own = app_lib.dependencies[0].unit;
        // The name of a compiled script or macro stays the same when the program uses its crates too.
        try testing.expectEqual(one, units[own].host);
        try testing.expectEqual(one, units[app_lib.build_script.?].dependencies[0].unit == own);
    }
}
