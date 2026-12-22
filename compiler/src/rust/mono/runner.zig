//! Only compiler-owned fixtures may enter the host runner. Corpus callers
//! must supply a confined runner even for the oracle binary.
const std = @import("std");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const Result = std.process.RunResult;

pub const Runner = struct {
    confined: ?*const fn (A, Io, []const S, Io.Timeout) anyerror!Result = null,

    pub fn run(self: Runner, a: A, io: Io, argv: []const S) !Result {
        const spawn = self.confined orelse return error.GapConfinedRunner;
        return spawn(a, io, argv, deadline(io));
    }

    fn deadline(io: Io) Io.Timeout {
        const timeout: Io.Timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(5) } };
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

fn match(expected: Result, actual: Result) !void {
    if (!std.meta.eql(expected.term, actual.term)) return error.StatusMismatch;
    if (!std.mem.eql(u8, expected.stdout, actual.stdout)) return error.StdoutMismatch;
    if (!std.mem.eql(u8, expected.stderr, actual.stderr)) return error.StderrMismatch;
}

/// The caller supplies a built-in source and either a worker command or a
/// linked fixture. No path from a package is allowed here.
pub fn compare(a: A, io: Io, source: S, worker_argv: []const S, image: *const @import("../../codegen/aarch64.zig").CompiledModule, entry: u32) !void {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const tmp = arena.allocator();
    const cwd = Io.Dir.cwd();
    const windows = @import("builtin").os.tag == .windows;
    var nonce: [16]u8 = undefined;
    try io.randomSecure(&nonce);
    const dir = try std.fmt.allocPrint(tmp, "{s}blaze-oracle-{s}", .{
        if (windows) ".\\" else "/tmp/", std.fmt.bytesToHex(nonce, .lower),
    });
    try cwd.createDir(io, dir, if (windows) .default_dir else .fromMode(0o700));
    defer cwd.deleteTree(io, dir) catch |err| std.log.err("remove {s}: {t}", .{ dir, err });
    const src = try std.fs.path.join(tmp, &.{ dir, "fixture.rs" });
    const exe = try std.fs.path.join(tmp, &.{ dir, if (windows) "oracle.exe" else "oracle" });
    try cwd.writeFile(io, .{ .sub_path = src, .data = source });
    const build = try Runner.fixture(tmp, io, &.{
        "rustc", "+nightly-2026-11-15", "--edition=2024", "-Cpanic=abort", "-Ccodegen-units=1", "-lSystem", src, "-o", exe,
    });
    if (!build.term.success()) {
        std.log.err("rustc {f}: {s}", .{ build.term, build.stderr });
        return error.OracleCompilationFailed;
    }
    const oracle = try Runner.fixture(tmp, io, &.{exe});
    const worker = try Runner.fixture(tmp, io, worker_argv);
    try match(oracle, worker);
    const linked = try std.fs.path.join(tmp, &.{ dir, "linked" });
    try @import("../../codegen/macho.zig").writeExecutableFile(tmp, io, linked, image, entry, "fixture");
    try match(oracle, try Runner.fixture(tmp, io, &.{linked}));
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
}
