pub const directives = @import("directives.zig");
pub const bridge = @import("bridge.zig");
test {
    _ = directives;
    _ = bridge;
}

const std = @import("std");
const builtin = @import("builtin");
const Env = @import("../package/model.zig").Env;
const Unit = @import("../package/units.zig").Unit;
const S = []const u8;
const A = std.mem.Allocator;

pub const Output = struct {
    digest: [32]u8,
    out_dir: S,
    ordered: []const directives.Directive,
    stderr: S,
    stdout: S,

    pub fn metadata(self: Output, a: A) ![]const Env {
        var result: std.ArrayList(Env) = .empty;
        for (self.ordered) |item| if (item == .metadata) try result.append(a, item.metadata);
        return result.items;
    }

    pub fn apply(self: Output, a: A, unit: Unit) !Unit {
        var cfgs: std.ArrayList(S) = .empty;
        try cfgs.appendSlice(a, unit.cfgs);
        var env: std.StringArrayHashMapUnmanaged(S) = .empty;
        for (unit.env) |v| try env.put(a, v.name, v.value);
        try env.put(a, "OUT_DIR", self.out_dir);
        for (self.ordered) |item| switch (item) {
            .cfg => |flag| try cfgs.append(a, flag),
            .env => |v| try env.put(a, v.name, v.value),
            .err => return error.BuildScriptDiagnostic,
            .metadata, .rerun_path, .rerun_env, .warning, .check_cfg, .link_arg, .link_lib, .link_search => {},
        };
        var result = unit;
        result.cfgs = cfgs.items;
        const vars = try a.alloc(Env, env.count());
        for (vars, env.keys(), env.values()) |*v, k, value| v.* = .{ .name = k, .value = value };
        result.env = vars;
        return result;
    }
};

/// The image is an executable, not a library exporting blaze_entry. It may
/// start one other executable, the compiler probe, under the same confinement.
pub const Program = struct { rustc: ?S = null };

/// The probe leaves the reason here when it cannot answer. A failed exit alone
/// would read as "the compiler rejects this" and select the wrong branch.
pub const probe_gap = ".blaze-probe-gap";

pub const Runner = struct {
    io: std.Io,
    worker: S,
    diagnostic: S = "",
    reads: []const S = &.{},
    program: ?Program = null,

    /// Trusted caller supplies canonical, private roots and a fresh output directory.
    pub fn run(self: *Runner, a: A, image: S, source: S, out: S, env: []const Env) !Output {
        const result = try self.spawn(a, image, source, out, env, .none);
        return self.parse(a, out, result.stdout, result.stderr);
    }

    pub fn parse(self: *Runner, a: A, out: S, stdout: S, stderr: S) !Output {
        const items = try directives.parse(a, stdout);
        for (items) |item| if (item == .err) {
            self.diagnostic = item.err;
            return error.BuildScriptDiagnostic;
        };
        var digest: [32]u8 = undefined;
        std.crypto.hash.Blake3.hash(stdout, &digest, .{});
        return .{ .digest = digest, .ordered = items, .stdout = stdout, .stderr = stderr, .out_dir = out };
    }

    pub fn expand(self: *Runner, a: A, image: S, source: S, out: S, env: []const Env, packet: S) !std.process.RunResult {
        if (builtin.os.tag == .windows) return error.UnsupportedWindowsMacroInput;

        var dir = try std.Io.Dir.cwd().openDir(self.io, out, .{ .follow_symlinks = false, .iterate = true });
        defer dir.close(self.io);
        var it = dir.iterate();
        if (try it.next(self.io) != null) return error.ExpectedFreshOutput;
        try dir.writeFile(self.io, .{ .sub_path = "requests", .data = packet, .flags = .{ .exclusive = true } });
        return self.spawn(a, image, source, out, env, .none);
    }

    pub fn response(a: A, bytes: S, requests: []const batch.Request) !batch.Response {
        var r = bridge.Reader{ .rest = bytes };
        const frames = try a.alloc(S, requests.len);
        const diagnostics = try a.alloc([]const server.Diagnostic, requests.len);
        for (frames, requests, diagnostics) |*frame, req, *diags| {
            frame.* = try r.take(try r.number(u64));
            diags.* = try @import("diagnostics.zig").decode(a, try r.take(try r.number(u64)), req.spans.len);
            try @import("groups.zig").validate(frame.*, req.spans.len);
        }
        if (r.rest.len != 0) return error.TrailingBridgeData;
        return .{ .frames = frames, .diagnostics = diagnostics };
    }

    fn spawn(self: *Runner, a: A, image: S, source: S, out: S, env: []const Env, timeout: std.Io.Timeout) !std.process.RunResult {
        if (builtin.os.tag != .macos and builtin.os.tag != .linux and builtin.os.tag != .windows) return error.HostConfinementUnavailable;
        self.diagnostic = "";
        var args: std.ArrayList(S) = .empty;
        for ([_]S{ self.worker, image, source, out }) |path| {
            self.diagnostic = path;
            if (path.len < 2 or !std.fs.path.isAbsolute(path) or std.mem.findScalar(u8, path, 0) != null) return error.InvalidHostPath;
            const real = try std.Io.Dir.cwd().realPathFileAlloc(self.io, path, a);
            if (!std.mem.eql(u8, path, real)) return error.NonCanonicalHostPath;
            try args.append(a, path);
        }
        if (self.program) |program| {
            if (builtin.os.tag != .macos) return error.UnsupportedHostProgram;
            try args.append(a, "+exec");
            if (program.rustc) |path| {
                self.diagnostic = path;
                if (!std.fs.path.isAbsolute(path) or !std.mem.eql(u8, path, try std.Io.Dir.cwd().realPathFileAlloc(self.io, path, a))) return error.NonCanonicalHostPath;
                try args.appendSlice(a, &.{ "+rustc", path });
            }
        }
        for ([_]S{ source, image, self.worker }) |path| {
            if (std.mem.eql(u8, path, out) or (std.mem.startsWith(u8, path, out) and std.fs.path.isSep(path[out.len]))) return error.OverlappingHostPaths;
        }
        if (std.mem.startsWith(u8, out, source) and std.fs.path.isSep(out[source.len])) return error.OverlappingHostPaths;
        if (self.reads.len > 128) return error.TooManyDependencyGrants;
        if (self.reads.len != 0 and builtin.os.tag == .windows) return error.UnsupportedWindowsDependencyGrant;
        for (self.reads) |path| {
            self.diagnostic = path;
            if (path.len < 2 or !std.fs.path.isAbsolute(path) or std.mem.findScalar(u8, path, 0) != null) return error.InvalidDependencyGrant;
            if (!std.mem.eql(u8, path, try std.Io.Dir.cwd().realPathFileAlloc(self.io, path, a))) return error.NonCanonicalHostPath;
            if (std.mem.eql(u8, path, out) or (std.mem.startsWith(u8, path, out) and path[out.len] == '/') or (std.mem.startsWith(u8, out, path) and out[path.len] == '/')) return error.OverlappingHostPaths;
            try args.append(a, path);
        }
        for (env) |v| {
            if (v.name.len == 0 or v.name[0] == '/' or std.mem.findAny(u8, v.name, "=\x00") != null or std.mem.findScalar(u8, v.value, 0) != null) return error.InvalidScriptVariable;
            if (self.program != null and std.mem.startsWith(u8, v.name, "DYLD_")) return error.InvalidScriptVariable;
            try args.append(a, try std.fmt.allocPrint(a, "{s}={s}", .{ v.name, v.value }));
        }
        var clean = std.process.Environ.Map.init(a);
        defer clean.deinit();
        self.diagnostic = self.worker;
        const launch = if (builtin.os.tag == .linux) @import("spawn.zig").run else std.process.run;
        const result = try launch(a, self.io, .{ .argv = args.items, .timeout = timeout, .environ_map = &clean, .stdout_limit = .limited(4 << 20), .stderr_limit = .limited(1 << 20) });
        if (self.program != null) {
            const gap = try std.fs.path.join(a, &.{ out, probe_gap });
            if (std.Io.Dir.cwd().readFileAlloc(self.io, gap, a, .limited(4096))) |reason| {
                self.diagnostic = reason;
                return error.UnansweredCompilerProbe;
            } else |err| if (err != error.FileNotFound) return err;
        }
        self.diagnostic = result.stderr;
        switch (result.term) {
            .exited => |code| switch (code) {
                0 => {},
                71 => return error.HostSupervisorFailed,
                73 => return error.HostWallTimeExceeded,
                74 => return error.HostMemoryExceeded,
                else => return error.HostGuestFailed,
            },
            else => return error.HostSupervisorFailed,
        }
        return result;
    }
};

/// Bind the installed worker, never an executable chosen by a package.
/// mono passes the image and the two grants in that order.
pub fn Confined(comptime worker: S) type {
    return struct {
        pub fn run(a: A, io: std.Io, argv: []const S, timeout: std.Io.Timeout) anyerror!std.process.RunResult {
            if (argv.len != 3) return error.ExpectedHostImageSourceAndOutput;
            var runner = Runner{ .io = io, .worker = worker };
            return runner.spawn(a, argv[0], argv[1], argv[2], &.{}, timeout);
        }
    };
}

test "rust.host runner requires explicit grants" {
    const runner = @import("../mono/native.zig").Runner{ .confined = &Confined("/worker").run };
    try std.testing.expectError(error.ExpectedHostImageSourceAndOutput, runner.run(std.testing.allocator, std.testing.io, &.{}));
}

test "rust.host confined program runs only itself and the probe" {
    const t = std.testing;
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    const root = t.environ.getPosix("BLAZE_HOST_FIXTURE") orelse return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rustc = try std.fs.path.join(a, &.{ root, "rustc" });
    var runner = Runner{ .io = t.io, .worker = try std.fs.path.join(a, &.{ root, "worker" }), .program = .{ .rustc = rustc } };
    const image = try std.fs.path.join(a, &.{ root, "program" });
    const src = try std.fs.path.join(a, &.{ root, "src" });
    const triple = "aarch64-apple-darwin";
    const env = [_]Env{ .{ .name = "RUSTC", .value = rustc }, .{ .name = "HOST", .value = triple }, .{ .name = "TARGET", .value = triple }, .{ .name = "CASE", .value = "gap" } };
    var outs: [2]S = undefined;
    for (&outs, [_]S{ "program_out", "gap_out" }) |*out, name| {
        out.* = try std.fs.path.join(a, &.{ root, name });
        try std.Io.Dir.cwd().createDir(t.io, out.*, .default_dir);
    }
    const result = runner.run(a, image, src, outs[0], env[0..3]) catch |err| {
        std.debug.print("{s}\n", .{runner.diagnostic});
        return err;
    };
    try t.expectEqual(2, result.ordered.len);
    try t.expect(std.mem.find(u8, result.stdout, "VERSION=1.102.0-nightly") != null);
    try t.expectError(error.UnansweredCompilerProbe, runner.run(a, image, src, outs[1], &env));
    try t.expect(std.mem.startsWith(u8, runner.diagnostic, "MissingProbeLibrary"));
    try t.expectError(error.InvalidScriptVariable, runner.run(a, image, src, outs[0], &.{.{ .name = "DYLD_INSERT_LIBRARIES", .value = rustc }}));
}

test "rust.host supervised fixture" {
    const t = std.testing;
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    const root = t.environ.getPosix("BLAZE_HOST_FIXTURE") orelse return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var runner = Runner{ .reads = &.{try std.fs.path.join(a, &.{ root, "dependency" })}, .io = t.io, .worker = try std.fs.path.join(a, &.{ root, "worker" }) };
    const image = try std.fs.path.join(a, &.{ root, "script.dylib" });
    const src = try std.fs.path.join(a, &.{ root, "src" });
    const out = try std.fs.path.join(a, &.{ root, "out" });
    const build_root = try std.fs.path.join(a, &.{ src, "build.rs" });
    try std.Io.Dir.cwd().writeFile(t.io, .{ .sub_path = build_root, .data = "fn main() {}" });
    var records = t.tmpDir(.{});
    defer records.cleanup();
    var cache = Cache{ .arena = a, .runner = runner, .store = records.dir };
    const script = Unit{ .package = .{ .dir = src, .name = "example", .version = "1.0.0" }, .target = .{ .name = "build", .path = "build.rs", .kind = .build }, .crate_name = "build", .root = build_root, .edition = .rust2021, .features = &.{}, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false };
    const compiler: [32]u8 = @splat(1);
    var helper = script;
    helper.target.kind = .lib;
    helper.package.dir = runner.reads[0];
    var build = script;
    build.dependencies = &.{.{ .unit = 0, .extern_name = "helper" }};
    const units = [_]Unit{ helper, build };
    const keys = try modules.plan(a, t.io, &units, compiler, &.{ null, null });
    const given = [_]?Image{ null, .{ .module_id = keys[1], .library = image, .reads = runner.reads, .source = src, .runtime = .{ .out_dir = out, .cargo = "/tools/build", .rustc_probe = "/tools/probe", .rustdoc = "/tools/docs", .jobs = 1, .debug_info = true, .opt_level = .@"0", .profile = .debug, .rustflags = &.{} } } };
    const Session = @import("../session.zig").Session;
    var target = script;
    target.target.kind = .lib;
    target.build_script = 1;
    var unused = build;
    unused.package.dir = "undeclared";
    const plan_units = [_]Unit{ helper, build, unused, target };
    const plan_images = [_]?Image{ null, given[1], null, null };
    var plan = try Session.Plan.init(a, &plan_units, 3);
    try plan.prepareHost(a, &cache, compiler, &plan_images);
    try plan.prepareHost(a, &cache, compiler, &plan_images);
    const result = plan.scripts[1].?;
    try t.expectEqual(1, cache.executions);
    try t.expect(plan.scripts[2] == null);
    var fresh = Cache{ .arena = a, .runner = runner, .store = records.dir };
    try plan.prepareHost(a, &fresh, compiler, &plan_images);
    try t.expectEqualDeep(result, plan.scripts[1].?);
    try t.expectEqual(0, fresh.executions);
    const Fixture = struct {
        fn read(_: A, _: S) !S {
            return "#[cfg(confined)] pub struct Included;";
        }
    };
    var session = try Session.init(a, &.{});
    const crate = (try plan.next(&session, Fixture.read)).?;
    try t.expectEqual(1, std.mem.countScalar(@import("../names/defs.zig").Kind, crate.rows.items(.kind), .struct_));
    try t.expect(try plan.next(&session, Fixture.read) == null);
    try t.expectError(error.HostPlanAlreadyStarted, plan.prepareHost(a, &fresh, compiler, &plan_images));
    plan = try Session.Plan.init(a, &plan_units, 3);
    const span: bridge.Span = @fromBackingInt(1);
    const loc = server.Location{ .start = 0, .end = 1, .file = "caller.rs", .local = null, .parent = null, .source = span, .line = 1, .column = 1, .text = "!" };
    const item = try expansion.fixtureInput(a, "pub struct Owner;");
    const request = batch.Request{ .index = 0, .globals = @splat(span), .spans = &.{loc}, .input = item };
    var attr = request;
    attr.index = 1;
    attr.attribute = try expansion.fixtureInput(a, "mode = 42u32");
    var bang = request;
    bang.input = try expansion.fixtureInput(a, "r#type::path([1u8])");
    const client = try std.fs.path.join(a, &.{ root, "client.dylib" });
    const scratch = try std.fs.path.join(a, &.{ root, "macros" });
    const calls = [_]batch.Request{ request, attr, bang };
    _ = try cache.expand(client, src, scratch, &.{}, &calls);
    const frames = try cache.expand(client, src, scratch, &.{}, &calls);
    try t.expectEqual(2, cache.executions);
    const replay = try fresh.expand(client, src, scratch, &.{}, &calls);
    try t.expectEqualDeep(frames, replay);
    try t.expectEqual(0, fresh.executions);
    for (frames.diagnostics) |group| {
        try t.expectEqual(2, group.len);
        try t.expectEqualStrings("generated", group[0].message);
        try t.expectEqual(0, group[1].parent.?);
    }
    try expansion.checkGenerated(a, frames.frames);
    try std.Io.Dir.cwd().writeFile(t.io, .{ .sub_path = try std.fs.path.join(a, &.{ out, "result" }), .data = "changed" });
    try t.expectError(error.ChangedHostOutput, plan.prepareHost(a, &fresh, compiler, &plan_images));
    const path = try std.fs.path.join(a, &.{ helper.package.dir, "edited.rs" });
    try std.Io.Dir.cwd().writeFile(t.io, .{ .sub_path = path, .data = "pub fn changed() {}", .flags = .{ .exclusive = true } });
    try t.expectError(error.StaleHostModule, plan.prepareHost(a, &cache, compiler, &plan_images));
    const applied = try result.apply(a, script);
    try t.expectEqualStrings("confined", applied.cfgs[0]);
    try t.expectEqualStrings("confined", result.ordered[0].cfg);
    try t.expectError(error.HostMemoryExceeded, runner.run(a, image, src, out, &.{.{ .name = "CASE", .value = "memory" }}));
    try t.expectError(error.HostWallTimeExceeded, runner.run(a, image, src, out, &.{.{ .name = "CASE", .value = "timeout" }}));
}
pub const server = @import("server.zig");
test {
    _ = server;
}
pub const probe = @import("probe.zig");
test {
    _ = probe;
}

pub const Cache = @import("cache.zig").Cache;
pub const Image = @import("cache.zig").Image;
pub const native_tool = @import("native_tool.zig");
test {
    _ = native_tool;
}
pub const modules = @import("modules.zig");
pub const images = @import("images.zig");
test {
    _ = images;
}
test {
    _ = modules;
}
pub const expansion = @import("expansion.zig");

pub const batch = @import("batch.zig");
