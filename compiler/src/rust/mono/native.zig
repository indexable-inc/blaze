//! Only compiler-owned fixtures may enter the host runner. Corpus callers
//! must supply a confined runner even for the oracle binary.
const std = @import("std");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const Result = std.process.RunResult;
const Panic = @import("../package/cfg.zig").Panic;
const Env = @import("../package/model.zig").Env;

pub const Runner = struct {
    confined: ?*const fn (A, Io, []const S, Io.Timeout) anyerror!Result = null,

    pub fn run(self: Runner, a: A, io: Io, argv: []const S) !Result {
        const spawn = self.confined orelse return error.GapConfinedRunner;
        return spawn(a, io, argv, deadline(io));
    }

    fn deadline(io: Io) Io.Timeout {
        return after(io, 5);
    }

    fn after(io: Io, seconds: i64) Io.Timeout {
        const timeout: Io.Timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(seconds) } };
        return timeout.toDeadline(io);
    }

    fn fixture(a: A, io: Io, argv: []const S) !Result {
        if (argv.len == 0) return error.MissingWorker;
        return std.process.run(a, io, .{
            .argv = argv,
            .timeout = deadline(io),
            .stdout_limit = .limited(1 << 20),
            .stderr_limit = .limited(1 << 20),
        });
    }
};

pub fn match(expected: Result, actual: Result) !void {
    if (!std.meta.eql(expected.term, actual.term)) return error.StatusMismatch;
    if (!std.mem.eql(u8, expected.stdout, actual.stdout)) return error.StdoutMismatch;
    if (!samePanics(expected.stderr, actual.stderr)) return error.StderrMismatch;
}

/// Equal text, but for the number of the thread in each panic message, which every run has anew.
fn samePanics(expected: S, actual: S) bool {
    const end = ") panicked at ";
    var a = std.mem.splitSequence(u8, expected, end);
    var b = std.mem.splitSequence(u8, actual, end);
    while (a.next()) |x| {
        const y = b.next() orelse return false;
        const last = a.peek() == null;
        if (last != (b.peek() == null)) return false;
        if (last) return std.mem.eql(u8, x, y);
        const i = std.mem.trimEnd(u8, x, "0123456789");
        const j = std.mem.trimEnd(u8, y, "0123456789");
        if (i.len == x.len or j.len == y.len or !std.mem.eql(u8, i, j)) return false;
    }
    unreachable;
}

/// The caller supplies a built-in source. An empty worker command skips the
/// JIT and compares only the linked executable. No path from a package is allowed here.
/// `panic` is what the image does.
pub fn compare(a: A, io: Io, source: S, worker_argv: []const S, image: *const Image, entry: u32, panic: Panic) !void {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const tmp = arena.allocator();
    const cwd = Io.Dir.cwd();
    const dir = try scratchDir(tmp, io);
    defer cwd.deleteTree(io, dir) catch |err| std.log.err("remove {s}: {t}", .{ dir, err });
    const src = try std.fs.path.join(tmp, &.{ dir, "entry.rs" });
    const exe = try std.fs.path.join(tmp, &.{ dir, if (@import("builtin").os.tag == .windows) "oracle.exe" else "oracle" });
    try cwd.writeFile(io, .{ .sub_path = src, .data = source });
    try rustc(tmp, io, panic, &.{ "--edition=2024", "-lSystem", try std.fmt.allocPrint(tmp, "--remap-path-prefix={s}/=", .{dir}), src, "-o", exe }, &.{});
    const oracle = try Runner.fixture(tmp, io, &.{exe});
    if (worker_argv.len != 0) try match(oracle, try Runner.fixture(tmp, io, worker_argv));
    const linked = try std.fs.path.join(tmp, &.{ dir, "linked" });
    try image.write(tmp, io, linked, entry, "fixture");
    const ours = try Runner.fixture(tmp, io, &.{linked});
    match(oracle, ours) catch |err| {
        std.log.err("{t}: rustc's {f}, ours {f}\n--- rustc's stdout, stderr\n{s}\n{s}\n--- ours\n{s}\n{s}", .{ err, oracle.term, ours.term, oracle.stdout, oracle.stderr, ours.stdout, ours.stderr });
        return err;
    };
}

pub fn scratchDir(a: A, io: Io) !S {
    const windows = @import("builtin").os.tag == .windows;
    var nonce: [16]u8 = undefined;
    try io.randomSecure(&nonce);
    // The confined runner takes canonical paths only, and /tmp is a link on macOS.
    const root = if (windows) ".\\" else if (@import("builtin").os.tag == .macos) "/private/tmp/" else "/tmp/";
    const dir = try std.fmt.allocPrint(a, "{s}blaze-oracle-{s}", .{ root, std.fmt.bytesToHex(nonce, .lower) });
    try Io.Dir.cwd().createDir(io, dir, if (windows) .default_dir else .fromMode(0o700));
    return dir;
}

/// `env` is what the source can read, beside this process's own.
pub fn rustc(a: A, io: Io, panic: Panic, args: []const S, env: []const Env) !void {
    const fixed = [_]S{ "rustc", "+nightly-2026-11-15", switch (panic) {
        .abort => "-Cpanic=abort",
        .unwind => "-Cpanic=unwind",
    }, "-Ccodegen-units=1" };
    var argv: std.ArrayList(S) = .empty;
    if (env.len != 0) try argv.append(a, "/usr/bin/env");
    for (env) |v| try argv.append(a, try std.fmt.allocPrint(a, "{s}={s}", .{ v.name, v.value }));
    try argv.appendSlice(a, &fixed);
    try argv.appendSlice(a, args);
    const build = try std.process.run(a, io, .{
        .argv = argv.items,
        .timeout = Runner.after(io, 120),
        .stdout_limit = .limited(1 << 20),
        .stderr_limit = .limited(1 << 20),
    });
    if (build.term.success()) return;
    std.log.err("rustc {f}: {s}", .{ build.term, build.stderr });
    return error.OracleCompilationFailed;
}

test "rust.mono runner requires confinement and compares both streams and termination" {
    const t = std.testing;
    const runner: Runner = .{};
    try t.expectError(error.GapConfinedRunner, runner.run(t.allocator, t.io, &.{}));
    var bytes = [_]u8{ 'a', 'b' };
    const original: Result = .{ .term = .{ .exited = 17 }, .stdout = bytes[0..1], .stderr = bytes[1..] };
    try match(original, original);
    var changed = original;
    changed.stdout = &.{};
    try t.expectError(error.StdoutMismatch, match(original, changed));
    changed = original;
    changed.stderr = &.{};
    try t.expectError(error.StderrMismatch, match(original, changed));
    changed = original;
    changed.term = .{ .exited = 0 };
    try t.expectError(error.StatusMismatch, match(original, changed));
    const panic = "\nthread 'main' (71) panicked at entry.rs:1:5:\nno\n";
    try t.expect(samePanics(panic, "\nthread 'main' (9) panicked at entry.rs:1:5:\nno\n"));
    for ([_]S{
        "",
        "\nthread 'main' (9) panicked at entry.rs:1:6:\nno\n",
        "\nthread 'work' (71) panicked at entry.rs:1:5:\nno\n",
        "\nthread 'main' () panicked at entry.rs:1:5:\nno\n",
        panic ++ panic,
    }) |other| try t.expect(!samePanics(panic, other));
}

const ssa = @import("../../ir/ssa/mod.zig");
const dep = @import("../../codegen/dep_fn_cache.zig");
const summary = @import("../../codegen/fn_summary.zig");
const artifact = @import("../../store/artifact_cache.zig");
const arm = @import("../../codegen/aarch64/module.zig");
const types = @import("../../codegen/aarch64/types.zig");
const executable = @import("../../codegen/executable.zig");
const Image = executable.Image;

// Build.consider hashes the physical signature and every SSA column. Include
// the remaining function metadata in the shard key. Bucket by code shape so
// a small edit doesn't republish a single pack containing every cached leaf.
fn shard(f: *const ssa.Function) summary.FnValId {
    var key: summary.FnValId = @splat(0);
    key[0] = @bitCast(f.attrs);
    std.mem.writeInt(u32, key[1..5], f.param_noalias_mask, .little);
    key[5] = @backingInt(f.ret_type);
    key[6] = f.param_count;
    key[7] = @truncate(f.insts.len);
    return key;
}

/// `hits` counts functions that an earlier build left in the store. Only arm64 has one.
pub fn compile(a: A, io: std.Io, home: []const u8, target: executable.Target, module: *const ssa.Module, hits: *usize) !Image {
    return switch (target) {
        .aarch64_macos => .{ .aarch64_macos = try leaves(a, io, home, .native, target.features(), module, hits) },
        .aarch64_linux => .{ .aarch64_linux = try leaves(a, io, home, .linux, target.features(), module, hits) },
        .x86_64_linux => .{ .x86_64_linux = try @import("../../codegen/x86_64.zig").compileModule(a, module, .native) },
    };
}

fn leaves(a: A, io: std.Io, home: []const u8, mode: types.CodegenMode, cpu: types.CpuFeatures, module: *const ssa.Module, hits: *usize) !types.CompiledModule {
    const compiler = summary.depKey(try artifact.compilerId(io), "rust.mono.aarch64.v1", @splat(0), "", 0);
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    var cache: dep.Build = .{
        .store = .{ .io = io, .dir = try dep.openDir(io, home) },
        .compiler = compiler,
        .mode = mode,
        .cpu = cpu,
        .arena = scratch,
        .tier = 0,
    };
    defer cache.deinit();

    // BZFN uses a nonempty path for lookup and capture. Spelling and dense
    // definition numbers are not inputs to emission of relocation-free code.
    var view = module.*;
    view.functions = try module.functions.clone(scratch);
    try cache.prepare(view.functions.items.len);
    for (view.functions.items, 0..) |*f, i| {
        f.name = "rust.mono";
        try cache.consider(shard(f), &view, i);
    }
    const image = try arm.compileWithDeps(a, &view, &cache);
    hits.* = cache.count;
    return image;
}

test "rust.mono native leaves survive renaming and reordering but invalidate on body or metadata changes" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var storage = std.heap.ArenaAllocator.init(t.allocator);
    defer storage.deinit();
    const a = storage.allocator();
    const home = try dir.dir.realPathFileAlloc(t.io, ".", a);
    const Case = struct {
        value: u64 = 7,
        name: []const u8 = "",
        cold: bool = false,
        first: bool = true,
        hits: usize,
    };
    for ([_]Case{
        .{ .hits = 0 },
        .{ .hits = 1, .first = false, .name = "other" },
        .{ .hits = 0, .value = 8 },
        .{ .hits = 0, .cold = true },
        .{ .hits = 1 },
    }) |case| {
        var m: ssa.Module = .{};
        var leaf = try ssa.SsaBuilder.init(a, case.name, &.{}, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.ret(try leaf.constU64(case.value));
        var f = try leaf.finish();
        f.attrs.cold = case.cold;
        const id: ssa.FnId = @intFromBool(!case.first);
        var caller = try ssa.SsaBuilder.init(a, "caller", &.{}, .u64);
        defer caller.deinit();
        caller.switchToBlock(try caller.createBlock());
        try caller.ret(try caller.call(id, .u64, &.{}));
        if (case.first) _ = try m.addFunction(a, f);
        _ = try m.addFunction(a, try caller.finish());
        if (!case.first) _ = try m.addFunction(a, f);
        const expected = try arm.compileModule(a, &m, .native, executable.Target.aarch64_macos.features());
        var hits: usize = 0;
        const actual = (try compile(a, t.io, home, .aarch64_macos, &m, &hits)).aarch64_macos;
        try t.expectEqual(case.hits, hits);
        try t.expectEqualStrings(case.name, m.functions.items[id].name);
        try t.expectEqualSlices(u32, expected.words.items, actual.words.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
    }
}

const work = @import("../../fast/work_pool.zig");

pub fn tests(self: anytype, root: anytype, workers: ?*work.WorkPool) !void {
    const has = @import("../items/data.zig").hasAttribute;
    const T = @import("../types/ty.zig").Term;
    var entries: std.ArrayList(ssa.FnId) = .empty;
    for (root.builtins.tests.items) |case| {
        if (case.kind != .unit) return error.GapCustomTest;
        const d = root.owners.get(case.place) orelse return error.MissingTestDefinition;
        self.out.at = d;
        if (self.q.kind(d) != .fn_ or (try self.q.generics(d)).count() != 0) return error.InvalidTest;
        if (has(self.q, d, "should_panic")) return error.GapExpectedPanic;
        const signature = try self.q.signature(d);
        const sig = self.ts.get(signature.sig).sig;
        const params = self.ts.items(sig.tys);
        if (signature.is_async or sig.flags.is_unsafe or sig.flags.variadic or sig.abi != .empty or params.len != 1 or params[0].term() != T.unit) return error.GapTestSignature;
        const key = try self.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } });
        try self.demand(key, 1);
        if (!has(self.q, d, "ignore")) try entries.append(self.a, self.ids.get(key).?.id);
    }
    if (self.jobs.items.len == 0) return error.NoTestRoots;
    try self.finish(workers);
    var b = try ssa.SsaBuilder.init(self.a, "", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    for (entries.items) |id| _ = try b.call(id, .void, &.{});
    try b.ret(try b.constU64(0));
    self.out.entry = try self.out.module.addFunction(self.a, try b.finish());
}
