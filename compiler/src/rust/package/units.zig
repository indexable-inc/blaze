//! Dev dependencies can depend back on the library. Emit harnesses last.
const std = @import("std");
const m = @import("model.zig");
const cfg = @import("cfg.zig");
const S = m.S;
const A = std.mem.Allocator;
const environment = @import("../host/environment.zig");
const Env = std.ArrayList(m.Env);

pub const Dependency = struct { extern_name: S, unit: usize };
pub const Unit = struct {
    package: m.Package,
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
    metadata_sources: []const environment.Source = &.{},

    pub fn scriptEnvironment(self: Unit, a: A, runtime: environment.Runtime, metadata_by_unit: []const ?[]const m.Env) ![]const m.Env {
        if (self.target.kind != .build) return error.ExpectedBuildScript;
        return environment.complete(a, self.run_env, runtime, self.metadata_sources, metadata_by_unit);
    }
};

const State = struct {
    mark: enum { unseen, active, done } = .unseen,
    next: usize = 0,
    lib: ?usize = null,
    script: ?usize = null,
};

pub fn emit(a: A, nodes: []const m.Node, opts: m.Options) ![]const Unit {
    const state = try a.alloc(State, nodes.len);
    @memset(state, .{});
    var plan: Plan = .{ .a = a, .opts = opts, .state = state };
    try plan.units.ensureTotalCapacity(a, nodes.len);
    var stack: std.ArrayList(usize) = .empty;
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
                    .active => return error.PackageCycle,
                    .unseen => try stack.append(a, e.node),
                }
                continue;
            }
            for (n.pkg.targets) |t| if (t.kind == .build) {
                if (current.script != null) return error.MultipleBuildScripts;
                current.script = try plan.add(n, t, null, null, false);
            };
            for (n.pkg.targets) |t| switch (t.kind) {
                .lib, .proc_macro => {
                    if (current.lib != null) return error.MultipleLibraries;
                    current.lib = try plan.add(n, t, current.script, null, false);
                },
                .bin, .build => {},
            };
            if (current.lib == null and !n.root) return error.MissingLibraryTarget;
            current.mark = .done;
            _ = stack.pop();
        }
    }
    for (nodes, state) |n, s| {
        if (!n.root) continue;
        var active: std.StringHashMapUnmanaged(void) = .empty;
        targets: for (n.pkg.targets) |t| {
            switch (t.kind) {
                .build => continue,
                .lib, .proc_macro => if (!opts.testing) continue,
                .bin => if (t.required.len != 0) {
                    if (active.count() == 0) {
                        for (n.features) |feature| try active.put(a, feature, {});
                    }
                    for (t.required) |feature| {
                        if (std.mem.findScalar(u8, feature, '/') != null) return error.DependencyRequiredFeature;
                        if (!active.contains(feature)) continue :targets;
                    }
                },
            }
            _ = try plan.add(n, t, s.script, if (t.kind == .bin) s.lib else null, opts.testing);
        }
    }
    return plan.units.items;
}

fn normalized(a: A, name: S) !S {
    if (std.mem.findScalar(u8, name, '-') == null) return name;
    return std.mem.replaceOwned(u8, a, name, "-", "_");
}

const Externs = struct {
    list: std.ArrayList(Dependency) = .empty,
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
    units: std.ArrayList(Unit) = .empty,

    fn add(self: *Plan, n: m.Node, t: m.Target, script: ?usize, own_lib: ?usize, harness: bool) !usize {
        const a = self.a;
        const build = t.kind == .build;
        const host = n.host or build or t.kind == .proc_macro;
        const triple = if (host) self.opts.host else self.opts.target;
        const name = try normalized(a, t.name);
        var deps: Externs = .{};
        var metadata: std.ArrayList(environment.Source) = .empty;
        for (n.edges) |edge| {
            const d = n.pkg.deps[edge.dep];
            // Metadata crosses one normal edge. Build dependencies only compile the script.
            if (build and d.kind == .normal) {
                const child = self.state[edge.node];
                const lib = child.lib orelse return error.MissingLibraryTarget;
                if (self.units.items[lib].package.links) |links| {
                    try metadata.append(a, .{ .links = links, .script = child.script orelse return error.MissingLinksScript });
                }
            }
            if ((d.kind == .build) != build or (d.kind == .dev and !harness)) continue;
            const index = self.state[edge.node].lib orelse return error.MissingLibraryTarget;
            const external = if (std.mem.eql(u8, d.name, d.package)) self.units.items[index].crate_name else try normalized(a, d.name);
            try deps.put(a, external, index);
        }
        if (own_lib) |lib| try deps.put(a, self.units.items[lib].crate_name, lib);
        var env: Env = .empty;
        try env.appendSlice(a, n.pkg.env);
        try env.append(a, .{ .name = "CARGO_CRATE_NAME", .value = name });
        if (t.kind == .bin) try env.append(a, .{ .name = "CARGO_BIN_NAME", .value = t.name });
        if (n.root) try env.append(a, .{ .name = "CARGO_PRIMARY_PACKAGE", .value = "1" });
        var flags: std.ArrayList(S) = .empty;
        try flags.appendSlice(a, try cfg.flags(triple));
        if (t.kind == .proc_macro) try flags.append(a, "proc_macro");
        if (harness) try flags.append(a, "test");
        for (n.features) |feature| try flags.append(a, try std.fmt.allocPrint(a, "feature=\"{s}\"", .{feature}));
        const id = self.units.items.len;
        try self.units.append(a, .{
            .package = n.pkg,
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
        });
        return id;
    }
};

pub fn debug(units: []const Unit, w: *std.Io.Writer) !void {
    for (units, 0..) |u, i| {
        try w.print("{d} {s}@{s} {s} {s} {s} {s} edition={s}", .{ i, u.package.name, u.package.version, if (u.host) "host" else "target", @tagName(u.target.kind), u.crate_name, u.root, u.edition.name() });
        if (u.harness) try w.writeAll(" --test");
        if (u.build_script) |build| try w.print(" build={d}", .{build});
        for (u.features) |feature| try w.print(" +{s}", .{feature});
        for (u.dependencies) |dep| try w.print(" {s}={d}", .{ dep.extern_name, dep.unit });
        try w.writeByte('\n');
    }
}

test "rust.package units order scripts, libraries, binaries and dev cycles" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var nodes = [_]m.Node{
        .{
            .pkg = .{
                .name = "app",
                .version = "1.0.0",
                .dir = "app",
                .deps = &.{
                    .{ .name = "build-tool", .package = "tool", .kind = .build },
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
    const expect = std.testing.expect;
    const result = try emit(a, &nodes, .{});
    try expect(result.len == 4 and result[1].host and result[2].build_script == 1);
    try std.testing.expectEqualStrings("build_tool", result[1].dependencies[0].extern_name);
    try expect(result[2].dependencies.len == 0 and result[3].dependencies[0].unit == 2);
    for (result[1].run_env) |v| {
        if (std.mem.eql(u8, v.name, "CARGO_FEATURE_A_B")) break;
    } else return error.MissingBuildFeature;
    const tests = try emit(a, &nodes, .{ .testing = true });
    try expect(tests.len == 5 and tests[4].harness);
    try std.testing.expectEqualStrings("tool_impl", tests[4].dependencies[0].extern_name);
    nodes[1].pkg.deps = &.{.{ .name = "app", .package = "app" }};
    nodes[1].edges = &.{.{ .dep = 0, .node = 0 }};
    try std.testing.expectError(error.PackageCycle, emit(a, &nodes, .{}));
    nodes[0].edges = nodes[0].edges[1..];
    _ = try emit(a, &nodes, .{ .testing = true });
    var buf: [2048]u8 = undefined;
    var writer: std.Io.Writer = .fixed(&buf);
    try debug(result, &writer);
    try expect(std.mem.find(u8, writer.buffered(), "build_tool=0") != null);
}

test "rust.package scripts compile for host and query target" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const opts = m.Options{ .target = "x86_64-unknown-linux-gnu" };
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
    try std.testing.expect(result.len == 2 and result[0].host and !result[1].host);
    try std.testing.expectEqual(m.Edition.rust2021, result[1].edition);
    for (result[0].cfgs) |flag| {
        if (std.mem.eql(u8, flag, "target_arch=\"aarch64\"")) break;
    } else return error.MissingHostCfg;
    for ([_][2]S{
        .{ "TARGET", opts.target },
        .{ "HOST", opts.host },
        .{ "CARGO_MANIFEST_LINKS", "native" },
        .{ "CARGO_CFG_TARGET_ARCH", "x86_64" },
    }) |pair| {
        for (result[0].run_env) |v| {
            if (std.mem.eql(u8, v.name, pair[0])) {
                try std.testing.expectEqualStrings(pair[1], v.value);
                break;
            }
        } else return error.MissingScriptVariable;
    }
}

test "rust.host script environment carries direct links across a target edge" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const targets = [_]m.Target{
        .{ .kind = .build, .name = "build", .path = "build.rs" },
        .{ .kind = .lib, .name = "lib", .path = "src/lib.rs" },
    };
    const nodes = [_]m.Node{
        .{
            .pkg = .{
                .name = "app",
                .version = "1.0.0",
                .dir = "app",
                .targets = &targets,
                .deps = &.{.{ .name = "dep", .package = "dep" }},
            },
            .root = true,
            .host = false,
            .features = &.{ "a-b", "d" },
            .edges = &.{.{ .dep = 0, .node = 1 }},
        },
        .{
            .pkg = .{ .name = "dep", .version = "1.0.0", .dir = "dep", .links = "x-y", .targets = &targets },
            .root = false,
            .host = false,
            .features = &.{},
            .edges = &.{},
        },
    };
    const units = try emit(a, &nodes, .{});
    const dir = if (@import("builtin").os.tag == .windows) "C:\\bin" else "/bin";
    var runtime = environment.Runtime{
        .out_dir = dir,
        .cargo = dir,
        .rustc_probe = dir,
        .rustdoc = dir,
        .jobs = 4,
        .debug_info = false,
        .opt_level = .s,
        .profile = .release,
        .rustflags = &.{ "-C", "opt-level=s" },
    };
    const script = units[2];
    try std.testing.expectEqual(0, script.dependencies.len);
    try std.testing.expectError(error.ExpectedBuildScript, units[3].scriptEnvironment(a, runtime, &.{}));
    try std.testing.expectError(error.MissingEffectiveCfg, script.scriptEnvironment(a, runtime, &.{}));
    runtime.effective_cfg = &.{.{ .name = "target_feature", .value = "a,b" }};
    try std.testing.expectError(error.MissingDependencyMetadata, script.scriptEnvironment(a, runtime, &.{null}));
    const completed = try script.scriptEnvironment(a, runtime, &.{&.{.{ .name = "lib-path", .value = "foo" }}});
    for ([_][2]S{
        .{ "CARGO_CFG_FEATURE", "a-b,d" },
        .{ "CARGO_FEATURE_A_B", "1" },
        .{ "CARGO_CFG_TARGET_FEATURE", "a,b" },
        .{ "CARGO_ENCODED_RUSTFLAGS", "-C\x1fopt-level=s" },
        .{ "NUM_JOBS", "4" },
        .{ "PROFILE", "release" },
        .{ "DEBUG", "false" },
        .{ "OPT_LEVEL", "s" },
        .{ "DEP_X_Y_LIB_PATH", "foo" },
        .{ "RUSTC", dir },
    }) |pair| {
        for (completed) |v| {
            if (std.mem.eql(u8, v.name, pair[0])) {
                try std.testing.expectEqualStrings(pair[1], v.value);
                break;
            }
        } else return error.MissingScriptVariable;
    }
    try std.testing.expectError(error.InvalidScriptValue, script.scriptEnvironment(a, runtime, &.{&.{.{ .name = "data", .value = "bad\x00" }}}));
}
