//! BLAZE_JOBS=8 zig test tools/daemon.zig -lc after `zig build` (or `zig build -Doptimize=safe`)
const std = @import("std");
const builtin = @import("builtin");
const t = std.testing;
const io = t.io;
const S = []const u8;
const A = std.mem.Allocator;
const debug = std.debug;
const fmt = std.fmt;
const heap = std.heap;
const json = std.json;
const mem = std.mem;
const path = std.fs.path;
const process = std.process;
const Io = std.Io;
const c = std.c;

const StatusInfo = struct {
    version: u32,
    pid: u32,
    socket: S,
    compiler_id: S,
    uptime_secs: u64,
    idle_timeout_secs: u32,
    requests_served: u64,
    library_loaded: bool,
};

fn blazeExe(a: A) !S {
    const raw = if (c.getenv("BLAZE_BIN")) |p| mem.span(p) else "zig-out/bin/blaze";
    return Io.Dir.cwd().realPathFileAlloc(io, raw, a);
}

fn cloneEnv(a: A) !process.Environ.Map {
    const own: process.Environ = .{
        .block = if (builtin.os.tag == .windows) .global else .{ .slice = @ptrCast(mem.span(c.environ)) },
    };
    var map = try own.createMap(a);
    _ = map.swapRemove("BLAZE_DAEMON");
    _ = map.swapRemove("BLAZE_DAEMON_SOCKET");
    _ = map.swapRemove("BLAZE_DAEMON_IDLE_SECS");
    _ = map.swapRemove("RUST_TEST_THREADS");
    return map;
}

fn runIn(a: A, cwd: S, env: *const process.Environ.Map, argv: []const S) !process.RunResult {
    return process.run(a, io, .{
        .argv = argv,
        .cwd = .{ .path = cwd },
        .environ_map = env,
        .stdout_limit = .limited(8 << 20),
        .stderr_limit = .limited(8 << 20),
    });
}

fn writeCrate(dir: Io.Dir, sub: S, name: S, lib_rs: ?S, main_rs: ?S) !void {
    var pkg = try dir.createDirPathOpen(io, sub, .{});
    defer pkg.close(io);
    try pkg.createDirPath(io, "src");
    var buf: [256]u8 = undefined;
    const toml = try fmt.bufPrint(
        &buf,
        "[package]\nname = \"{s}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        .{name},
    );
    try pkg.writeFile(io, .{ .sub_path = "Cargo.toml", .data = toml });
    if (lib_rs) |src| try pkg.writeFile(io, .{ .sub_path = "src/lib.rs", .data = src });
    if (main_rs) |src| try pkg.writeFile(io, .{ .sub_path = "src/main.rs", .data = src });
}

test "daemon serves concurrent multi-worktree clients with exact parity, profile switch, status and clean stop" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const exe = try blazeExe(a);
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    const sock = try path.join(a, &.{ root, "e2e.sock" });

    try writeCrate(tmp.dir, "wt-ok", "wt_ok", "pub fn add(x: u32, y: u32) -> u32 { x + y }\n", null);
    try writeCrate(tmp.dir, "wt-err", "wt_err", "pub fn broken( {\n", null);
    try writeCrate(
        tmp.dir,
        "wt-test",
        "wt_test",
        "#[test] fn passes() { assert_eq!(2 + 2, 4); }\n#[test] fn checks_math() { assert_eq!(3 * 3, 9); }\n",
        null,
    );
    try writeCrate(tmp.dir, "wt-build", "wt_build", null, "fn main() { let _ = 1u32 + 2; }\n");

    const wt_ok = try path.join(a, &.{ root, "wt-ok" });
    const wt_err = try path.join(a, &.{ root, "wt-err" });
    const wt_test = try path.join(a, &.{ root, "wt-test" });
    const wt_build = try path.join(a, &.{ root, "wt-build" });

    const direct_env = try cloneEnv(a);
    var daemon_env = try cloneEnv(a);
    try daemon_env.put("BLAZE_DAEMON", "1");
    try daemon_env.put("BLAZE_DAEMON_SOCKET", sock);
    try daemon_env.put("BLAZE_DAEMON_IDLE_SECS", "120");

    defer {
        const stop_clean = runIn(a, root, &daemon_env, &.{ exe, "daemon", "stop", "--socket", sock }) catch null;
        _ = stop_clean;
    }

    // Collect direct baselines.
    const base_ok = try runIn(a, wt_ok, &direct_env, &.{ exe, "check", "." });
    try t.expectEqual(@as(u8, 0), base_ok.term.exited);
    const base_err = try runIn(a, wt_err, &direct_env, &.{ exe, "check", "." });
    try t.expectEqual(@as(u8, 1), base_err.term.exited);
    const base_list = try runIn(a, wt_test, &direct_env, &.{ exe, "test", "--list", "." });
    try t.expectEqual(@as(u8, 0), base_list.term.exited);
    const base_build = try runIn(a, wt_build, &direct_env, &.{ exe, "build", ".", "-o", "out-direct" });
    try t.expectEqual(@as(u8, 0), base_build.term.exited);
    const base_world = try runIn(a, wt_ok, &direct_env, &.{ exe, "world", "." });
    try t.expectEqual(@as(u8, 0), base_world.term.exited);

    // Fire 4 concurrent clients simultaneously against a cold socket (tests atomic lockfile auto-start + queuing).
    const Job = struct {
        cwd: S,
        env: *const process.Environ.Map,
        argv: []const S,
        result: ?process.RunResult = null,
        failed: bool = false,
    };
    var jobs = [_]Job{
        .{ .cwd = wt_ok, .env = &daemon_env, .argv = &.{ exe, "check", "." } },
        .{ .cwd = wt_err, .env = &daemon_env, .argv = &.{ exe, "check", "." } },
        .{ .cwd = wt_test, .env = &daemon_env, .argv = &.{ exe, "test", "--list", "." } },
        .{ .cwd = wt_build, .env = &daemon_env, .argv = &.{ exe, "build", ".", "-o", "out-daemon" } },
    };
    var threads: [4]std.Thread = undefined;
    for (&jobs, 0..) |*job, i| {
        threads[i] = try std.Thread.spawn(.{}, struct {
            fn run(j: *Job) void {
                j.result = runIn(heap.page_allocator, j.cwd, j.env, j.argv) catch {
                    j.failed = true;
                    return;
                };
            }
        }.run, .{job});
    }
    for (&threads) |th| th.join();
    for (&jobs) |job| {
        try t.expect(!job.failed);
        try t.expect(job.result != null);
    }

    // Exact exit code and stdout/stderr parity.
    try t.expectEqual(base_ok.term.exited, jobs[0].result.?.term.exited);
    try t.expectEqualStrings(base_ok.stdout, jobs[0].result.?.stdout);
    try t.expectEqualStrings(base_ok.stderr, jobs[0].result.?.stderr);

    try t.expectEqual(base_err.term.exited, jobs[1].result.?.term.exited);
    try t.expectEqualStrings(base_err.stdout, jobs[1].result.?.stdout);
    try t.expectEqualStrings(base_err.stderr, jobs[1].result.?.stderr);

    try t.expectEqual(base_list.term.exited, jobs[2].result.?.term.exited);
    try t.expectEqualStrings(base_list.stdout, jobs[2].result.?.stdout);
    try t.expectEqualStrings(base_list.stderr, jobs[2].result.?.stderr);

    try t.expectEqual(base_build.term.exited, jobs[3].result.?.term.exited);
    try Io.Dir.cwd().access(io, try path.join(a, &.{ wt_build, "out-daemon" }), .{});

    // Explicit --daemon flag for `world`, `test --rerun`, and `--opt speed` profile switch in one broker.
    var flag_env = try cloneEnv(a);
    try flag_env.put("BLAZE_DAEMON_SOCKET", sock);
    const d_world = try runIn(a, wt_ok, &flag_env, &.{ exe, "--daemon", "world", "." });
    try t.expectEqual(base_world.term.exited, d_world.term.exited);
    try t.expectEqualStrings(base_world.stdout, d_world.stdout);
    try t.expectEqualStrings(base_world.stderr, d_world.stderr);

    const d_test = try runIn(a, wt_test, &flag_env, &.{ exe, "test", "--daemon", "--rerun", "." });
    errdefer debug.print("daemon test stderr:\n{s}\nstdout:\n{s}\n", .{ d_test.stderr, d_test.stdout });
    try t.expectEqual(@as(u8, 0), d_test.term.exited);

    const d_speed = try runIn(
        a,
        wt_build,
        &flag_env,
        &.{ exe, "--daemon", "build", "--opt", "speed", ".", "-o", "out-speed" },
    );
    try t.expectEqual(@as(u8, 0), d_speed.term.exited);
    try Io.Dir.cwd().access(io, try path.join(a, &.{ wt_build, "out-speed" }), .{});

    // A client with a differing RUST_TEST_THREADS env triggers pre-execution fallback cleanly (does not increment
    // count).
    var env_diff = try cloneEnv(a);
    try env_diff.put("BLAZE_DAEMON_SOCKET", sock);
    try env_diff.put("RUST_TEST_THREADS", "1");
    const env_fb = try runIn(a, wt_ok, &env_diff, &.{ exe, "--daemon", "check", "." });
    try t.expectEqual(@as(u8, 0), env_fb.term.exited);
    try t.expect(mem.find(u8, env_fb.stderr, "warning: daemon unavailable") != null);

    // Status shows 1 single PID served all 7 compatible requests with warm library loaded.
    const st = try runIn(a, root, &flag_env, &.{ exe, "daemon", "status", "--json" });
    try t.expectEqual(@as(u8, 0), st.term.exited);
    const info = try json.parseFromSliceLeaky(StatusInfo, a, st.stdout, .{ .ignore_unknown_fields = true });
    try t.expect(info.pid > 0);
    try t.expect(info.compiler_id.len > 0);
    try t.expectEqual(@as(u64, 7), info.requests_served);
    try t.expect(info.library_loaded);

    // Clean stop removes socket BEFORE returning and subsequent status reports not running.
    const stop_res = try runIn(a, root, &flag_env, &.{ exe, "daemon", "stop" });
    try t.expectEqual(@as(u8, 0), stop_res.term.exited);
    try t.expectError(error.FileNotFound, Io.Dir.cwd().access(io, sock, .{}));
    const st_after = try runIn(a, root, &flag_env, &.{ exe, "daemon", "status" });
    try t.expectEqual(@as(u8, 1), st_after.term.exited);
}

test "daemon exits on idle timeout and SIGTERM, protects non-socket files, and falls back cleanly" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const exe = try blazeExe(a);
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    try writeCrate(tmp.dir, "wt-fb", "wt_fb", "pub fn ok() -> u32 { 7 }\n", null);
    const wt_fb = try path.join(a, &.{ root, "wt-fb" });

    // 1. Existing regular file at `--socket` must survive `start` and `stop` untouched.
    try tmp.dir.writeFile(io, .{ .sub_path = "regular.dat", .data = "do-not-delete" });
    const reg_file = try path.join(a, &.{ root, "regular.dat" });
    const env = try cloneEnv(a);
    const start_reg = try runIn(a, root, &env, &.{ exe, "daemon", "start", "--socket", reg_file });
    try t.expectEqual(@as(u8, 1), start_reg.term.exited);
    const stop_reg = try runIn(a, root, &env, &.{ exe, "daemon", "stop", "--socket", reg_file });
    try t.expectEqual(@as(u8, 1), stop_reg.term.exited);
    try t.expectEqualStrings("do-not-delete", try tmp.dir.readFileAlloc(io, "regular.dat", a, .limited(64)));

    // 2. Idle timeout exit removes socket automatically.
    const idle_sock = try path.join(a, &.{ root, "idle.sock" });
    const started = try runIn(a, root, &env, &.{ exe, "daemon", "start", "--socket", idle_sock, "--idle-seconds=1" });
    try t.expectEqual(@as(u8, 0), started.term.exited);
    try io.sleep(.fromMilliseconds(1500), .awake);
    const st_idle = try runIn(a, root, &env, &.{ exe, "daemon", "status", "--socket", idle_sock });
    try t.expectEqual(@as(u8, 1), st_idle.term.exited);
    try t.expectError(error.FileNotFound, Io.Dir.cwd().access(io, idle_sock, .{}));

    // 3. SIGTERM causes clean exit 0 and removes owned socket.
    const sig_sock = try path.join(a, &.{ root, "sig.sock" });
    var child = try process.spawn(io, .{
        .argv = &.{ exe, "daemon", "run", "--socket", sig_sock, "--idle-seconds=60" },
        .cwd = .{ .path = root },
        .environ_map = &env,
        .stdin = .ignore,
        .stdout = .ignore,
        .stderr = .ignore,
    });
    var ready = false;
    for (0..50) |_| {
        const probe = try runIn(a, root, &env, &.{ exe, "daemon", "status", "--socket", sig_sock });
        if (probe.term.exited == 0) {
            ready = true;
            break;
        }
        try io.sleep(.fromMilliseconds(50), .awake);
    }
    try t.expect(ready);
    _ = c.kill(child.id.?, c.SIG.TERM);
    const term = try child.wait(io);
    try t.expectEqual(@as(u8, 0), term.exited);
    try t.expectError(error.FileNotFound, Io.Dir.cwd().access(io, sig_sock, .{}));

    // 4. Fallback when socket path cannot be created (e.g. path exceeds sun_path limit).
    var long_buf: [200]u8 = @splat('a');
    long_buf[0] = '/';
    var fb_env = try cloneEnv(a);
    try fb_env.put("BLAZE_DAEMON", "1");
    try fb_env.put("BLAZE_DAEMON_SOCKET", &long_buf);
    const silent_fb = try runIn(a, wt_fb, &fb_env, &.{ exe, "check", "." });
    try t.expectEqual(@as(u8, 0), silent_fb.term.exited);
    try t.expectEqualStrings("", silent_fb.stderr);

    var explicit_env = try cloneEnv(a);
    try explicit_env.put("BLAZE_DAEMON_SOCKET", &long_buf);
    const warn_fb = try runIn(a, wt_fb, &explicit_env, &.{ exe, "--daemon", "check", "." });
    try t.expectEqual(@as(u8, 0), warn_fb.term.exited);
    try t.expect(mem.find(u8, warn_fb.stderr, "warning: daemon unavailable") != null);
}
