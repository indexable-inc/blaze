//! The graph knows package and target facts. The executor owns tools, paths and completed scripts.
const std = @import("std");
const m = @import("../package/model.zig");
const cfg = @import("../package/cfg.zig");
const S = m.S;
const A = std.mem.Allocator;
const Env = std.ArrayList(m.Env);

fn variable(a: A, comptime prefix: S, name: S) !S {
    const key = try std.fmt.allocPrint(a, prefix ++ "{s}", .{name});
    for (key[prefix.len..]) |*c| c.* = if (c.* == '-') '_' else std.ascii.toUpper(c.*);
    return key;
}

pub fn planned(a: A, n: m.Node, opts: m.Options) ![]const m.Env {
    const target = if (n.host) opts.host else opts.target;
    var out: Env = .empty;
    try out.appendSlice(a, n.pkg.env);
    try out.append(a, .{ .name = "HOST", .value = opts.host });
    try out.append(a, .{ .name = "TARGET", .value = target });
    if (n.pkg.links) |links| try out.append(a, .{ .name = "CARGO_MANIFEST_LINKS", .value = links });
    for (n.features) |feature| try out.append(a, .{ .name = try variable(a, "CARGO_FEATURE_", feature), .value = "1" });
    if (n.features.len != 0) try out.append(a, .{ .name = "CARGO_CFG_FEATURE", .value = try std.mem.join(a, ",", n.features) });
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

pub const Source = struct { links: S, script: usize };

/// What the compiler probe needs to check source: the pinned library and the
/// recorded output of each library script, named by unit number.
pub const Library = struct { root: S, outputs: S };

pub const Runtime = struct {
    library: ?Library = null,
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
    native: ?@import("native_tool.zig").Grant = null,
};

const Variables = struct {
    a: A,
    table: std.StringArrayHashMapUnmanaged(S) = .empty,

    fn put(self: *Variables, name: S, value: S) !void {
        if (name.len == 0 or std.mem.findScalar(u8, name, '=') != null or std.mem.findScalar(u8, name, 0) != null) return error.InvalidScriptVariable;
        if (std.mem.findScalar(u8, value, 0) != null) return error.InvalidScriptValue;
        try self.table.put(self.a, name, value);
    }

    fn tool(self: *Variables, name: S, path: S) !void {
        if (!std.fs.path.isAbsolute(path)) return error.ExpectedAbsoluteToolPath;
        try self.put(name, path);
    }
};

/// metadata_by_unit[script] is null until the script completes, even if it emits no keys.
pub fn complete(a: A, base: []const m.Env, r: Runtime, sources: []const Source, metadata_by_unit: []const ?[]const m.Env) ![]const m.Env {
    if (!std.fs.path.isAbsolute(r.out_dir)) return error.ExpectedAbsoluteOutDir;
    if (r.jobs == 0) return error.MissingJobCapacity;
    if ((r.rustflags.len != 0 or r.profile != .debug or r.opt_level != .@"0") and r.effective_cfg == null) return error.MissingEffectiveCfg;
    var vars = Variables{ .a = a };
    for (base) |v| {
        if (r.effective_cfg != null and std.mem.startsWith(u8, v.name, "CARGO_CFG_") and !std.mem.eql(u8, v.name, "CARGO_CFG_FEATURE")) continue;
        try vars.put(v.name, v.value);
    }
    if (r.effective_cfg) |flags| {
        for (flags) |v| try vars.put(try variable(a, "CARGO_CFG_", v.name), v.value);
    }
    if (r.native) |grant| {
        const host = vars.table.get("HOST") orelse return error.MissingHost;
        const target = vars.table.get("TARGET") orelse return error.MissingTarget;
        for (try grant.environment(a, host, target)) |v| try vars.put(v.name, v.value);
    }
    if (r.library) |library| {
        try vars.tool("BLAZE_LIBRARY", library.root);
        try vars.tool("BLAZE_LIBRARY_OUTPUTS", library.outputs);
    }
    try vars.put("OUT_DIR", r.out_dir);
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
    for (r.rustflags) |flag| if (std.mem.findScalar(u8, flag, 0x1f) != null) return error.InvalidEncodedRustflag;
    try vars.put("CARGO_ENCODED_RUSTFLAGS", try std.mem.join(a, "\x1f", r.rustflags));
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
    for (result, vars.table.keys(), vars.table.values()) |*entry, name, value| entry.* = .{ .name = name, .value = value };
    return result;
}
