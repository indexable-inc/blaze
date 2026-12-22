//! Dev dependencies can depend back on the library. Emit harnesses last.
const std = @import("std");
const m = @import("model.zig");
const cfg = @import("cfg.zig");
const S = m.S;
const A = std.mem.Allocator;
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
        for (n.edges) |edge| {
            const d = n.pkg.deps[edge.dep];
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
            .run_env = if (build) try scriptEnv(a, n, self.opts) else &.{},
            .dependencies = deps.list.items,
            .build_script = script,
            .host = host,
            .harness = harness,
        });
        return id;
    }
};

fn variable(a: A, comptime prefix: S, name: S) !S {
    const key = try std.fmt.allocPrint(a, prefix ++ "{s}", .{name});
    for (key[prefix.len..]) |*c| c.* = if (c.* == '-') '_' else std.ascii.toUpper(c.*);
    return key;
}

fn scriptEnv(a: A, n: m.Node, opts: m.Options) ![]const m.Env {
    const target = if (n.host) opts.host else opts.target;
    var out: Env = .empty;
    try out.appendSlice(a, n.pkg.env);
    try out.append(a, .{ .name = "HOST", .value = opts.host });
    try out.append(a, .{ .name = "TARGET", .value = target });
    if (n.pkg.links) |links| try out.append(a, .{ .name = "CARGO_MANIFEST_LINKS", .value = links });
    for (n.features) |feature| try out.append(a, .{ .name = try variable(a, "CARGO_FEATURE_", feature), .value = "1" });
    var values: std.StringArrayHashMapUnmanaged(std.ArrayList(u8)) = .empty;
    for (try cfg.flags(target)) |flag| {
        const end = std.mem.findScalar(u8, flag, '=') orelse flag.len;
        const key = flag[0..end];
        if (std.mem.eql(u8, key, "debug_assertions") or std.mem.eql(u8, key, "test")) continue;
        const slot = try values.getOrPut(a, key);
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        if (end < flag.len) {
            if (slot.value_ptr.items.len > 0) try slot.value_ptr.append(a, ',');
            try slot.value_ptr.appendSlice(a, std.mem.trim(u8, flag[end + 1 ..], "\""));
        }
    }
    for (values.keys(), values.values()) |key, value| try out.append(a, .{ .name = try variable(a, "CARGO_CFG_", key), .value = value.items });
    return out.items;
}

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
