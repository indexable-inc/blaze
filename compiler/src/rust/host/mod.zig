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
const cache = @import("cache.zig");
const Io = std.Io;
const fmt = std.fmt;
const fs = std.fs;
const mem = std.mem;
const process = std.process;
const ArrayList = std.ArrayList;

pub const Output = struct {
    digest: [32]u8,
    out_dir: S,
    ordered: []const directives.Directive,
    stderr: S,
    stdout: S,
    /// The system libraries that are not here, of this script and of those whose metadata it read. When there are
    /// any, the output is for checking only: nothing that needs it can be linked.
    without: []const S = &.{},
    /// What its script asked `rustc`. Only from a cache that `tells` it.
    asked: []const probes.Asked = &.{},

    pub fn metadata(self: Output, a: A) ![]const Env {
        var result: ArrayList(Env) = .empty;
        for (self.ordered) |item| if (item == .metadata) try result.append(a, item.metadata);
        return result.items;
    }

    pub fn apply(self: Output, a: A, unit: Unit) !Unit {
        var cfgs: ArrayList(S) = .empty;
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

/// Runtime authority for executable images. Only a script can receive command tools.
pub const Program = union(enum) {
    script: ?tool_broker.Tools,
    macro_library: S,

    fn defaults(self: Program) Limits {
        return switch (self) {
            .script => |tools| if (tools != null) .builder else .program,
            .macro_library => .macros,
        };
    }
};

/// What one run may use. No answer depends on them, and none of a run that met one is stored: so they are in no key.
pub const Limits = struct {
    /// Seconds of the processor, of a program and of each that it starts.
    cpu: u64,
    /// Bytes of one written file.
    file: u64 = 64 << 20,
    /// Seconds in which neither the program nor a tool worked, and seconds of the clock in all. They only end a run
    /// that waits for ever: on a loaded Mac, a build with 30 s of work took more than 180.
    wall: u64,
    all: u64,
    /// Resident bytes. The worker waits until the Mac has as many.
    memory: u64 = 256 << 20,
    /// Living processes of the run.
    processes: u64 = default_processes,

    /// Default and maximum process limits accepted by the workers.
    pub const default_processes: u64 = 16;
    pub const max_processes: u64 = 1024;

    pub const library: Limits = .{ .cpu = 5, .wall = 5, .all = 900 };
    /// Generators such as those of cranelift need tens of seconds of the processor, and a script that builds a compiler
    /// from C++ waits for its tools for half an hour.
    pub const program: Limits = .{ .cpu = 120, .wall = 180, .all = 3600 };
    /// A program with tools may build a library and run its tests: libsodium had passed 54 of its 77 after 120 s.
    pub const builder: Limits = .{ .cpu = 600, .wall = 180, .all = 3600 };
    /// wasm_bindgen takes 231 MB for web-sys as leptos has it, the most of the crates that were measured.
    pub const macros: Limits = .{ .cpu = 120, .wall = 180, .all = 3600, .memory = 512 << 20 };
    /// Has room for one large source file, and for Zig's parallel C/C++ runtime compiles on many-core machines.
    pub const tool: Limits = .{
        .cpu = 600,
        .file = 1 << 30,
        .wall = 600,
        .all = 600,
        .memory = 4 << 30,
        .processes = 256,
    };

    /// The worker's first argument.
    pub fn text(l: Limits, a: A) !S {
        std.debug.assert(l.processes > 0);
        std.debug.assert(l.processes <= max_processes);
        return fmt.allocPrint(a, "{d},{d},{d},{d},{d},{d}", .{
            l.cpu,                     l.file,   l.wall * std.time.ns_per_s,
            l.all * std.time.ns_per_s, l.memory, l.processes,
        });
    }

    /// The limit that ended a run, with its size. Null when none did.
    pub fn met(l: Limits, a: A, term: process.Child.Term) !?S {
        return switch (term) {
            .exited => |code| switch (code) {
                73 => try fmt.allocPrint(a, "the limit of {d} s without work, or {d} s of the clock", .{
                    l.wall,
                    l.all,
                }),
                74 => try fmt.allocPrint(a, "the limit of {d} MiB of memory", .{l.memory >> 20}),
                75 => "this machine had no room for more processes or memory",
                76 => try fmt.allocPrint(a, "the limit of {d} processes", .{l.processes}),
                78 => try fmt.allocPrint(a, "the limit of {d} s of the processor", .{l.cpu}),
                79 => try fmt.allocPrint(a, "the limit of {d} MiB for one file", .{l.file >> 20}),
                else => null,
            },
            else => null,
        };
    }
};

pub const Runner = struct {
    io: Io,
    worker: S,
    /// Null for those of `program`, or of a library without one.
    limits: ?Limits = null,
    diagnostic: S = "",
    reads: []const S = &.{},
    /// Immutable dependency directories whose programs a script with tools may start.
    exec_reads: []const S = &.{},
    program: ?Program = null,
    /// Answers `rustc`. Without it that is refused by name.
    probes: ?probes.Records = null,
    /// What the last program asked it.
    asked: []const probes.Asked = &.{},
    /// The system libraries that it wanted and that are not here.
    missing: []const S = &.{},

    /// Trusted caller supplies canonical, private roots and a fresh output directory.
    pub fn run(self: *Runner, a: A, image: S, source: S, out: S, env: []const Env) !Output {
        if (self.program) |p| if (p != .script) return error.ExpectedScriptRuntime;
        // The script's TMPDIR. Its files are no output.
        const temporary = try @import("environment.zig").temporary(a, out);
        try Io.Dir.cwd().createDirPath(self.io, temporary);
        const result = try self.spawn(a, image, source, out, env, .none);
        try Io.Dir.cwd().deleteTree(self.io, temporary);
        return self.parse(a, out, result.stdout, result.stderr) catch |err| {
            if (err == error.BuildScriptDiagnostic) try self.lacks(a);
            return err;
        };
    }

    /// A script that failed after `pkg-config` named no library failed for want of it, as far as anyone can say.
    fn lacks(self: *Runner, a: A) !void {
        if (self.missing.len == 0) return;
        self.diagnostic = try mem.concat(a, u8, &.{ try mem.join(a, ", ", self.missing), ": ", self.diagnostic });
        return error.MissingSystemLibrary;
    }

    pub fn parse(self: *Runner, a: A, out: S, stdout: S, stderr: S) !Output {
        const items = try directives.parse(a, stdout);
        for (items) |item| {
            if (item == .err) {
                self.diagnostic = item.err;
                return error.BuildScriptDiagnostic;
            }
        }
        var digest: [32]u8 = undefined;
        std.crypto.hash.Blake3.hash(stdout, &digest, .{});
        return .{ .digest = digest, .ordered = items, .stdout = stdout, .stderr = stderr, .out_dir = out };
    }

    pub fn expand(self: *Runner, a: A, image: S, source: S, out: S, env: []const Env, packet: S) !process.RunResult {
        // A library entry can serve either protocol and has no command grant.
        if (self.program) |p| if (p != .macro_library) return error.ExpectedMacroRuntime;
        var dir = try Io.Dir.cwd().openDir(self.io, out, .{ .follow_symlinks = false, .iterate = true });
        defer dir.close(self.io);
        var it = dir.iterate();
        if (try it.next(self.io) != null) return error.ExpectedFreshOutput;
        try dir.writeFile(self.io, .{ .sub_path = "requests", .data = packet, .flags = .{ .exclusive = true } });
        return self.spawn(a, image, source, out, env, .none);
    }

    fn validateGrant(self: *Runner, a: A, path: S, out: S) !void {
        self.diagnostic = path;
        if (path.len < 2 or !fs.path.isAbsolute(path) or mem.findScalar(u8, path, 0) != null) {
            return error.InvalidDependencyGrant;
        }
        if (!mem.eql(u8, path, try Io.Dir.cwd().realPathFileAlloc(self.io, path, a))) {
            return error.NonCanonicalHostPath;
        }
        if (mem.eql(u8, path, out) or
            (mem.startsWith(u8, path, out) and path[out.len] == '/') or
            (mem.startsWith(u8, out, path) and out[path.len] == '/'))
        {
            return error.OverlappingHostPaths;
        }
    }

    fn containsPath(paths: []const S, path: S) bool {
        for (paths) |old| if (mem.eql(u8, old, path)) return true;
        return false;
    }

    /// Returns `reads` unchanged when every entry of `exec_reads` is already present, else `reads` plus any unique
    /// `exec_reads` entries not already in `reads`.
    pub fn mergeReads(a: A, reads: []const S, exec_reads: []const S) ![]const S {
        if (exec_reads.len == 0) return reads;
        var extra: usize = 0;
        for (exec_reads) |path| {
            if (!containsPath(reads, path)) {
                extra += 1;
            }
        }
        if (extra == 0) return reads;
        var all: ArrayList(S) = .empty;
        try all.ensureTotalCapacity(a, reads.len + extra);
        all.appendSliceAssumeCapacity(reads);
        for (exec_reads) |path| {
            if (!containsPath(all.items, path)) all.appendAssumeCapacity(path);
        }
        return all.items;
    }

    fn appendGrants(
        self: *Runner,
        a: A,
        args: *ArrayList(S),
        out: S,
        allow_exec: bool,
    ) !void {
        var emitted_exec: ArrayList(S) = .empty;
        if (allow_exec) {
            for (self.exec_reads) |path| {
                if (containsPath(emitted_exec.items, path)) continue;
                try self.validateGrant(a, path, out);
                try emitted_exec.append(a, path);
                try args.appendSlice(a, &.{ "+exec-read", path });
            }
        }
        var emitted_read: ArrayList(S) = .empty;
        for (self.reads) |path| {
            if (containsPath(emitted_exec.items, path) or containsPath(emitted_read.items, path)) continue;
            try self.validateGrant(a, path, out);
            try emitted_read.append(a, path);
            try args.append(a, path);
        }
        // Without tools, executable dependency grants stay strictly read-only.
        if (!allow_exec) {
            for (self.exec_reads) |path| {
                if (containsPath(emitted_read.items, path)) continue;
                try self.validateGrant(a, path, out);
                try emitted_read.append(a, path);
                try args.append(a, path);
            }
        }
    }

    fn spawn(
        self: *Runner,
        a: A,
        image: S,
        source: S,
        out: S,
        env: []const Env,
        timeout: Io.Timeout,
    ) !process.RunResult {
        // windows_box.zig could hold them, but they also need tools, a macro library and their limits there.
        if (builtin.os.tag == .windows) return error.UnsupportedHostProgram;
        if (builtin.os.tag != .macos and builtin.os.tag != .linux) return error.HostConfinementUnavailable;
        self.diagnostic = "";
        self.asked = &.{};
        self.missing = &.{};
        var args: ArrayList(S) = .empty;
        const limits = self.limits orelse if (self.program) |p| p.defaults() else Limits.library;
        for ([_]S{ self.worker, image, source, out }, 0..) |path, i| {
            self.diagnostic = path;
            if (path.len < 2 or !fs.path.isAbsolute(path) or mem.findScalar(u8, path, 0) != null) {
                return error.InvalidHostPath;
            }
            const real = try Io.Dir.cwd().realPathFileAlloc(self.io, path, a);
            if (!mem.eql(u8, path, real)) return error.NonCanonicalHostPath;
            try args.append(a, path);
            if (i == 0) try args.append(a, try limits.text(a));
        }
        var broker: ?tool_broker.Broker = null;
        defer if (broker) |*b| b.deinit();
        if (self.program) |program| {
            try args.append(a, "+exec");
            switch (program) {
                .macro_library => |path| {
                    self.diagnostic = path;
                    if (!fs.path.isAbsolute(path) or
                        !mem.eql(u8, path, try Io.Dir.cwd().realPathFileAlloc(self.io, path, a)))
                    {
                        return error.NonCanonicalHostPath;
                    }
                    try args.appendSlice(a, &.{ "+library", path });
                },
                .script => |maybe| if (maybe) |tools| {
                    broker = try .init(a, self.io, .{
                        .worker = self.worker,
                        .tools = tools,
                        .source = source,
                        .out = out,
                        .reads = try mergeReads(a, self.reads, self.exec_reads),
                        .env = env,
                        .probes = self.probes,
                    });
                },
            }
        }
        for ([_]S{ source, image, self.worker }) |path| {
            if (mem.eql(u8, path, out) or (mem.startsWith(u8, path, out) and fs.path.isSep(path[out.len]))) {
                return error.OverlappingHostPaths;
            }
        }
        if (mem.startsWith(u8, out, source) and fs.path.isSep(out[source.len])) return error.OverlappingHostPaths;
        if (broker) |b| try args.appendSlice(a, &.{ "+tools", b.o.tools.shims, b.dir });
        try self.appendGrants(a, &args, out, broker != null);
        for (env) |v| {
            if (v.name.len == 0 or
                v.name[0] == '/' or
                mem.findAny(u8, v.name, "=\x00") != null or
                mem.findScalar(u8, v.value, 0) != null)
            {
                return error.InvalidScriptVariable;
            }
            if (self.program != null and (mem.startsWith(u8, v.name, "DYLD_") or mem.startsWith(u8, v.name, "LD_"))) {
                return error.InvalidScriptVariable;
            }
            try args.append(a, try fmt.allocPrint(a, "{s}={s}", .{ v.name, v.value }));
        }
        var clean = process.Environ.Map.init(a);
        defer clean.deinit();
        self.diagnostic = self.worker;
        const launch = if (builtin.os.tag == .linux) @import("spawn.zig").run else process.run;
        if (broker) |*b| try b.start();
        const ran = launch(a, self.io, .{
            .argv = args.items,
            .timeout = timeout,
            .environ_map = &clean,
            .stdout_limit = .limited(bridge.most_output),
            .stderr_limit = .limited(1 << 20),
        });
        if (broker) |*b| {
            b.finish();
            const well = if (ran) |r| b.failed == null and std.meta.eql(r.term, .{ .exited = 0 }) else |_| false;
            if (!well) try b.keepLog(a, if (ran) |r| &.{ "+ the script\n", r.stdout, "\n", r.stderr } else |_| &.{});
            self.asked = try a.dupe(probes.Asked, b.asked.items);
            const missing = try a.alloc(S, b.missing.items.len);
            for (missing, b.missing.items) |*to, name| to.* = try a.dupe(u8, name);
            self.missing = missing;
            if (b.failed) |err| {
                self.diagnostic = try a.dupe(u8, b.why);
                return err;
            }
        }
        var result = try ran;
        // cc-rs prints this among its directives, where no refusal looks.
        if (broker) |b| {
            if (b.said.len != 0 and !std.meta.eql(result.term, .{ .exited = 0 })) {
                result.stderr = try mem.concat(a, u8, &.{ result.stderr, "\n", b.said });
            }
        }
        // A script such as those of system-deps names the reason on its last directive.
        self.diagnostic = if (mem.trim(u8, result.stderr, " \n").len != 0) result.stderr else result.stdout;
        if (mem.trim(u8, self.diagnostic, " \n").len == 0) self.diagnostic = switch (result.term) {
            .exited => |code| try fmt.allocPrint(a, "it said nothing and ended with status {d}", .{code}),
            else => "",
        };
        if (try limits.met(a, result.term)) |limit| self.diagnostic = limit;
        ended(result.term) catch |err| {
            if (err == error.HostGuestFailed) try self.lacks(a);
            return err;
        };
        return result;
    }

    /// What the worker's status says about the guest.
    pub fn ended(term: process.Child.Term) !void {
        switch (term) {
            .exited => |code| switch (code) {
                0 => {},
                67 => return error.HostConfinementUnavailable,
                71 => return error.HostSupervisorFailed,
                73, 78 => return error.HostTimeExceeded,
                74 => return error.HostMemoryExceeded,
                // Other work on this machine left no room for the guest's probes. A later run can succeed.
                75 => return error.HostMachineBusy,
                76 => return error.HostProcessesExceeded,
                77 => return error.HostToolKilled,
                79 => return error.HostFileSizeExceeded,
                else => return error.HostGuestFailed,
            },
            else => return error.HostSupervisorFailed,
        }
    }
};

test "rust.host confined program runs only itself and the shims" {
    const t = std.testing;
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    const root = t.environ.getPosix("BLAZE_HOST_FIXTURE") orelse return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const shims = try fs.path.join(a, &.{ root, "shims" });
    const rustc = try fs.path.join(a, &.{ shims, "rustc" });
    const Fake = struct {
        fn answer(_: *anyopaque, _: A, q: probes.Question) !probes.Answer {
            if (mem.eql(u8, q.args[0], "--version")) return .{ .stdout = "rustc 1.2.3\n" };
            for (q.files) |f| {
                if (mem.eql(u8, f.name, "-") or mem.eql(u8, f.name, "/out/probe.rs")) {
                    return if (mem.eql(u8, f.text, "good")) .{ .stdout = "" } else .{ .rejected = "E0658" };
                }
            }
            return .{ .gap = "no source" };
        }
    };
    var temp = t.tmpDir(.{});
    defer temp.cleanup();
    var fake: u8 = 0;
    var runner = Runner{
        .io = t.io,
        .worker = try fs.path.join(a, &.{ root, "worker" }),
        .program = .{ .script = .{ .zig = root, .shims = shims, .digest = @splat(0) } },
        .probes = .{
            .io = t.io,
            .dir = temp.dir,
            .compiler = .{ .context = &fake, .answer = Fake.answer },
            .by = @splat(0),
        },
    };
    const image = try fs.path.join(a, &.{ root, "program" });
    const src = try fs.path.join(a, &.{ root, "src" });
    const triple = "aarch64-apple-darwin";
    const env = [_]Env{
        .{ .name = "RUSTC", .value = rustc },
        .{ .name = "HOST", .value = triple },
        .{ .name = "TARGET", .value = triple },
        .{ .name = "LAST", .value = try fs.path.join(a, &.{ root, "grants", "299", "data" }) },
        .{ .name = "CASE", .value = "gap" },
    };
    // No number bounds the libraries of a script.
    const grants = try a.alloc(S, 300);
    for (grants, 0..) |*grant, i| {
        grant.* = try fmt.allocPrint(a, "{s}/grants/{d}", .{ root, i });
        try Io.Dir.cwd().createDirPath(t.io, grant.*);
    }
    try Io.Dir.cwd().writeFile(t.io, .{ .sub_path = env[3].value, .data = "last" });
    runner.reads = grants;
    var outs: [2]S = undefined;
    for (&outs, [_]S{ "program_out", "gap_out" }) |*out, name| {
        out.* = try fs.path.join(a, &.{ root, name });
        try Io.Dir.cwd().deleteTree(t.io, out.*);
        try Io.Dir.cwd().createDir(t.io, out.*, .default_dir);
    }
    const result = runner.run(a, image, src, outs[0], env[0..4]) catch |err| {
        std.debug.print("{s}\n", .{runner.diagnostic});
        return err;
    };
    try t.expectEqual(2, result.ordered.len);
    try t.expect(mem.find(u8, result.stdout, "VERSION=1.2.3") != null);
    // The version, and a source that is good and one that is not.
    try t.expectEqual(3, runner.asked.len);
    try t.expectError(error.UnansweredCompilerProbe, runner.run(a, image, src, outs[1], &env));
    try t.expect(mem.startsWith(u8, runner.diagnostic, "no source"));
    try t.expectError(
        error.InvalidScriptVariable,
        runner.run(a, image, src, outs[0], &.{ env[1], env[2], .{ .name = "DYLD_INSERT_LIBRARIES", .value = rustc } }),
    );
}

pub const server = @import("server.zig");

test {
    _ = server;
}

test {
    if (builtin.os.tag == .linux) _ = @import("linux_worker.zig");
    _ = @import("windows_box.zig");
}

pub const Cache = cache.Cache;
pub const Final = cache.Final;
pub const Image = cache.Image;
pub const Published = cache.Published;
pub const apple_sdk = @import("apple_sdk.zig");
pub const tool_broker = @import("tool_broker.zig");
pub const probes = @import("probes.zig");
pub const libraries = @import("libraries.zig");
pub const undecided = @import("undecided.zig");
pub const causes = @import("causes.zig");

test {
    _ = causes;
    _ = undecided;
    _ = libraries;
    _ = tool_broker;
    _ = probes;
}

pub const modules = @import("modules.zig");
pub const images = @import("images.zig");
pub const known = @import("known.zig");
pub const reruns = @import("reruns.zig");
pub const macros = @import("macros.zig");
pub const expander = @import("expander.zig");

test {
    _ = macros;
}

test {
    _ = images;
}

test {
    _ = modules;
}

pub const expansion = @import("expansion.zig");

pub const batch = @import("batch.zig");

test "rust.host command authority belongs to the script runtime only" {
    const t = std.testing;
    var runner: Runner = .{ .io = t.io, .worker = "", .program = .{ .script = null } };
    try t.expectEqual(Limits.program, runner.program.?.defaults());
    try t.expectError(error.ExpectedMacroRuntime, runner.expand(t.allocator, "", "", "", &.{}, ""));
    runner.program = .{ .script = .{ .zig = "", .shims = "", .digest = @splat(0) } };
    try t.expectEqual(Limits.builder, runner.program.?.defaults());
    try t.expectError(error.ExpectedMacroRuntime, runner.expand(t.allocator, "", "", "", &.{}, ""));
    runner.program = .{ .macro_library = "" };
    try t.expectEqual(Limits.macros, runner.program.?.defaults());
    try t.expectError(error.ExpectedScriptRuntime, runner.run(t.allocator, "", "", "", &.{}));
}

test "rust.host runner emits executable dependency grants only with tools and validates all paths" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_]S{ "out", "dep", "docs" }) |dir| try tmp.dir.createDirPath(t.io, dir);
    const out = try tmp.dir.realPathFileAlloc(t.io, "out", a);
    const dep = try tmp.dir.realPathFileAlloc(t.io, "dep", a);
    const docs = try tmp.dir.realPathFileAlloc(t.io, "docs", a);
    var runner: Runner = .{
        .io = t.io,
        .worker = "",
        .reads = &.{ docs, dep },
        .exec_reads = &.{ dep, dep },
    };
    var with_tools: ArrayList(S) = .empty;
    try runner.appendGrants(a, &with_tools, out, true);
    try t.expectEqualDeep(@as([]const S, &.{ "+exec-read", dep, docs }), with_tools.items);

    var without_tools: ArrayList(S) = .empty;
    try runner.appendGrants(a, &without_tools, out, false);
    try t.expectEqualDeep(@as([]const S, &.{ docs, dep }), without_tools.items);

    runner.reads = &.{};
    runner.exec_reads = &.{"relative"};
    try t.expectError(error.InvalidDependencyGrant, runner.appendGrants(a, &with_tools, out, true));
    runner.exec_reads = &.{out};
    try t.expectError(error.OverlappingHostPaths, runner.appendGrants(a, &with_tools, out, true));
}

test "rust.host limits format and report their process cap" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try t.expectEqualStrings(
        "600,67108864,180000000000,3600000000000,268435456,16",
        try Limits.builder.text(a),
    );
    try t.expectEqualStrings(
        "600,1073741824,600000000000,600000000000,4294967296,256",
        try Limits.tool.text(a),
    );
    try t.expectEqualStrings("the limit of 16 processes", (try Limits.builder.met(a, .{ .exited = 76 })).?);
    try t.expectEqualStrings("the limit of 256 processes", (try Limits.tool.met(a, .{ .exited = 76 })).?);
    if (builtin.os.tag == .linux) {
        const tree = @import("linux_tree.zig");
        try t.expectEqual(@as(u64, tree.most), Limits.default_processes);
        try t.expectEqual(@as(u64, tree.max), Limits.max_processes);
    }
}
