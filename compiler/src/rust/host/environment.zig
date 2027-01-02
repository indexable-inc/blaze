//! The graph knows package and target facts. The executor owns tools, paths and completed scripts.
const std = @import("std");
const m = @import("../package/model.zig");
const units = @import("../package/units.zig");
const Source = @import("../package/environment.zig").Source;
const variable = @import("../package/environment.zig").variable;
const S = m.S;
const A = std.mem.Allocator;
const mem = std.mem;
const testing = std.testing;

pub const Runtime = struct {
    out_dir: S,
    cargo: S,
    rustc_probe: S,
    rustdoc: S,
    jobs: u32,
    debug_info: bool,
    opt_level: enum { @"0", @"1", @"2", @"3", s, z },
    profile: enum { debug, release },
    rustflags: []const S,
    /// For a custom profile or flags, use the compiler's effective cfg values.
    effective_cfg: ?[]const m.Env = null,
    makeflags: ?S = null,
    wrapper: ?S = null,
    workspace_wrapper: ?S = null,
    linker: ?S = null,
    /// Where a script finds programs by name: only our own shims.
    path: ?S = null,
};

const Variables = struct {
    a: A,
    table: std.StringArrayHashMapUnmanaged(S) = .empty,

    fn put(self: *Variables, name: S, value: S) !void {
        if (name.len == 0 or mem.findScalar(u8, name, '=') != null or mem.findScalar(u8, name, 0) != null) {
            return error.InvalidScriptVariable;
        }
        if (mem.findScalar(u8, value, 0) != null) return error.InvalidScriptValue;
        try self.table.put(self.a, name, value);
    }

    fn tool(self: *Variables, name: S, path: S) !void {
        if (!std.fs.path.isAbsolute(path)) return error.ExpectedAbsoluteToolPath;
        try self.put(name, path);
    }
};

/// The one place that a script can write to is OUT_DIR. Who runs the script makes this and removes it after.
pub fn temporary(a: A, out_dir: S) !S {
    return std.fs.path.join(a, &.{ out_dir, ".blaze-tmp" });
}

/// metadata_by_unit[script] is null until the script completes, even if it emits no keys.
pub fn complete(
    a: A,
    base: []const m.Env,
    r: Runtime,
    sources: []const Source,
    metadata_by_unit: []const ?[]const m.Env,
) ![]const m.Env {
    if (!std.fs.path.isAbsolute(r.out_dir)) return error.ExpectedAbsoluteOutDir;
    if (r.jobs == 0) return error.MissingJobCapacity;
    if ((r.rustflags.len != 0 or r.profile != .debug or r.opt_level != .@"0") and r.effective_cfg == null) {
        return error.MissingEffectiveCfg;
    }
    var vars = Variables{ .a = a };
    for (base) |v| {
        if (r.effective_cfg != null and
            mem.startsWith(u8, v.name, "CARGO_CFG_") and
            !mem.eql(u8, v.name, "CARGO_CFG_FEATURE"))
        {
            continue;
        }
        try vars.put(v.name, v.value);
    }
    if (r.effective_cfg) |flags| {
        for (flags) |v| try vars.put(try variable(a, "CARGO_CFG_", v.name), v.value);
    }
    if (r.path) |path| try vars.tool("PATH", path);
    try vars.put("OUT_DIR", r.out_dir);
    const tmp = try temporary(a, r.out_dir);
    try vars.put("TMPDIR", tmp);
    if (@import("builtin").os.tag == .windows) {
        try vars.put("TMP", tmp);
        try vars.put("TEMP", tmp);
        if (r.path != null) {
            // Point build scripts at the broker shims when the caller did not override compiler variables.
            for ([_][2]S{
                .{ "CC", "cc" },
                .{ "CXX", "c++" },
                .{ "AR", "ar" },
                .{ "RANLIB", "ranlib" },
            }) |pair| {
                if (!vars.table.contains(pair[0])) try vars.put(pair[0], pair[1]);
            }
        }
    }
    try vars.tool("CARGO", r.cargo);
    try vars.tool("RUSTC", r.rustc_probe);
    try vars.tool("RUSTDOC", r.rustdoc);
    if (r.wrapper) |path| try vars.tool("RUSTC_WRAPPER", path);
    if (r.workspace_wrapper) |path| try vars.tool("RUSTC_WORKSPACE_WRAPPER", path);
    if (r.linker) |path| try vars.tool("RUSTC_LINKER", path);
    if (r.makeflags) |value| try vars.put("CARGO_MAKEFLAGS", value);
    try vars.put("NUM_JOBS", try std.fmt.allocPrint(a, "{d}", .{r.jobs}));
    try vars.put("DEBUG", if (r.debug_info) "true" else "false");
    try vars.put("OPT_LEVEL", @tagName(r.opt_level));
    try vars.put("PROFILE", @tagName(r.profile));
    // The crate `pkg-config` asks nothing for another system without it. Ours answers for the target, never the
    // machine.
    if (vars.table.get("HOST")) |host| {
        if (vars.table.get("TARGET")) |target| {
            if (!mem.eql(u8, host, target)) try vars.put("PKG_CONFIG_ALLOW_CROSS", "1");
        }
    }
    for (r.rustflags) |flag| if (mem.findScalar(u8, flag, 0x1f) != null) return error.InvalidEncodedRustflag;
    try vars.put("CARGO_ENCODED_RUSTFLAGS", try mem.join(a, "\x1f", r.rustflags));
    for (sources) |src| {
        if (src.script >= metadata_by_unit.len) return error.MissingDependencyMetadata;
        const entries = metadata_by_unit[src.script] orelse return error.MissingDependencyMetadata;
        for (entries) |kv| {
            if (kv.name.len == 0) return error.EmptyMetadataKey;
            const key = try std.fmt.allocPrint(a, "{s}_{s}", .{ src.links, kv.name });
            try vars.put(try variable(a, "DEP_", key), kv.value);
        }
    }
    const result = try a.alloc(m.Env, vars.table.count());
    for (result, vars.table.keys(), vars.table.values()) |*entry, name, value| {
        entry.* = .{ .name = name, .value = value };
    }
    return result;
}

pub fn ofScript(a: A, unit: units.Unit, r: Runtime, metadata_by_unit: []const ?[]const m.Env) ![]const m.Env {
    if (unit.target.kind != .build) return error.ExpectedBuildScript;
    return complete(a, unit.run_env, r, unit.metadata_sources, metadata_by_unit);
}

test "rust.host script environment carries direct links across a target edge" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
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
    const list = try units.emit(a, &nodes, .own);
    const dir = if (@import("builtin").os.tag == .windows) "C:\\bin" else "/bin";
    var runtime = Runtime{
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
    const script = list[2];
    try testing.expectEqual(0, script.dependencies.len);
    try testing.expectError(error.ExpectedBuildScript, ofScript(a, list[3], runtime, &.{}));
    try testing.expectError(error.MissingEffectiveCfg, ofScript(a, script, runtime, &.{}));
    runtime.effective_cfg = &.{.{ .name = "target_feature", .value = "a,b" }};
    try testing.expectError(error.MissingDependencyMetadata, ofScript(a, script, runtime, &.{null}));
    const completed = try ofScript(a, script, runtime, &.{&.{.{ .name = "lib-path", .value = "foo" }}});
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
            if (mem.eql(u8, v.name, pair[0])) {
                try testing.expectEqualStrings(pair[1], v.value);
                break;
            }
        } else return error.MissingScriptVariable;
    }
    // The crate `pkg-config` refuses to ask for another system unless this is set.
    for ([_]S{ "aarch64-apple-darwin", "x86_64-unknown-linux-gnu" }, [_]bool{ false, true }) |target, crosses| {
        const env = try complete(
            a,
            &.{ .{ .name = "HOST", .value = "aarch64-apple-darwin" }, .{ .name = "TARGET", .value = target } },
            runtime,
            &.{},
            &.{},
        );
        const set = for (env) |v| {
            if (mem.eql(u8, v.name, "PKG_CONFIG_ALLOW_CROSS")) break true;
        } else false;
        try testing.expectEqual(crosses, set);
    }
    try testing.expectError(
        error.InvalidScriptValue,
        ofScript(a, script, runtime, &.{&.{.{ .name = "data", .value = "bad\x00" }}}),
    );
}
