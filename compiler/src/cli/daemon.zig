//! Local Unix-socket build broker (`blaze daemon`) over `commands.Persistent`.
//! Shares one bounded work pool and warm library mapping across concurrent worktrees.
const std = @import("std");
const builtin = @import("builtin");
const assert = std.debug.assert;
const c = std.c;
const posix = std.posix;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const json = std.json;
const mem = std.mem;
const path = std.fs.path;
const testing = std.testing;
const sources = @import("sources");
const commands = @import("../project/commands.zig");
const common = @import("../fast/command.zig");
const os_fast = @import("../fast/os_fast.zig");
const nowNs = @import("../accel/platform.zig").now;
const wire = @import("daemon_wire.zig");

const eq = common.eq;
const Thread = std.Thread;
const atomic = std.atomic;
const crypto = std.crypto;
const heap = std.heap;
const os = std.os;
const process = std.process;
const time = std.time;
const supported = builtin.os.tag != .windows;

pub const help =
    \\blaze daemon start|status|stop|run [--socket PATH] [--idle-seconds=N] [--json]
    \\  Share one persistent work pool and warm library cache across worktrees via a local Unix socket.
    \\  Set BLAZE_DAEMON=1 or pass --daemon to check, test, build or world to use it automatically.
    \\
;

const daemon_usage = "usage: blaze daemon start|status|stop|run [--socket PATH] [--idle-seconds=N] [--json]";

pub const Route = struct {
    cmd: S,
    args: []const S,
    explicit: bool,
};

pub fn envEnabled(env: process.Environ) bool {
    const raw = os_fast.lookupEnv(env, "BLAZE_DAEMON") orelse return false;
    return eq(raw, "1") or std.ascii.eqlIgnoreCase(raw, "true") or std.ascii.eqlIgnoreCase(raw, "yes");
}

fn beforeDoubleDash(args: []const S) usize {
    for (args, 0..) |arg, i| {
        if (eq(arg, "--")) return i;
    }
    return args.len;
}

/// Flags across `check`, `test`, `build`, and `world` that consume the immediately following argument.
fn optionTakesValue(arg: S) bool {
    return eq(arg, "-o") or
        eq(arg, "--bin") or
        eq(arg, "--module") or
        eq(arg, "--opt") or
        eq(arg, "--target") or
        eq(arg, "--profile") or
        eq(arg, "--profile-map") or
        eq(arg, "--explain") or
        eq(arg, "--explain-only") or
        eq(arg, "--freeze") or
        eq(arg, "--without") or
        eq(arg, "--features") or
        eq(arg, "--rust-version") or
        eq(arg, "--limit") or
        eq(arg, "--definition");
}

/// Extract daemon routing for `check`, `test`, `build`, or `world`.
/// Accepts `blaze --daemon CMD ...` or `blaze CMD ... --daemon ...` (only before `--`, never as an option value),
/// or `BLAZE_DAEMON=1`. Returns null when direct execution should be used.
pub fn route(a: A, env: process.Environ, argv: []const S) !?Route {
    if (argv.len == 0) return null;
    var explicit = false;
    var cmd = argv[0];
    var rest = argv[1..];
    if (eq(cmd, "--daemon")) {
        if (argv.len < 2 or !wire.supportedCommand(argv[1])) return null;
        explicit = true;
        cmd = argv[1];
        rest = argv[2..];
    } else if (!wire.supportedCommand(cmd)) {
        return null;
    }

    const cut = beforeDoubleDash(rest);
    var flag_count: usize = 0;
    var i: usize = 0;
    while (i < cut) : (i += 1) {
        if (optionTakesValue(rest[i])) {
            i += 1;
            continue;
        }
        if (eq(rest[i], "--daemon")) flag_count += 1;
    }
    if (flag_count != 0) explicit = true;
    if (!explicit and !envEnabled(env)) return null;
    if (flag_count == 0) return .{ .cmd = cmd, .args = rest, .explicit = explicit };

    var filtered: std.ArrayList(S) = .empty;
    try filtered.ensureTotalCapacity(a, rest.len - flag_count);
    i = 0;
    while (i < cut) : (i += 1) {
        if (optionTakesValue(rest[i])) {
            filtered.appendAssumeCapacity(rest[i]);
            if (i + 1 < cut) {
                i += 1;
                filtered.appendAssumeCapacity(rest[i]);
            }
            continue;
        }
        if (!eq(rest[i], "--daemon")) filtered.appendAssumeCapacity(rest[i]);
    }
    filtered.appendSliceAssumeCapacity(rest[cut..]);
    assert(filtered.items.len == rest.len - flag_count);
    return .{ .cmd = cmd, .args = filtered.items, .explicit = explicit };
}

const Subcommand = enum { start, status, stop, run };

const CliOptions = struct {
    sub: Subcommand,
    socket: ?S = null,
    idle_seconds: u32 = wire.default_idle_seconds,
    json: bool = false,
    listen_stdin: bool = false,
};

fn defaultIdleFromEnv(env: process.Environ) !u32 {
    const raw = os_fast.lookupEnv(env, "BLAZE_DAEMON_IDLE_SECS") orelse return wire.default_idle_seconds;
    if (raw.len == 0) return wire.default_idle_seconds;
    return wire.parseIdleSeconds(raw);
}

fn parseCliOptions(env: process.Environ, args: []const S) !?CliOptions {
    if (args.len == 0) return null;
    const sub = std.meta.stringToEnum(Subcommand, args[0]) orelse return null;
    var opts: CliOptions = .{
        .sub = sub,
        .idle_seconds = try defaultIdleFromEnv(env),
    };
    var i: usize = 1;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (eq(arg, "--json")) {
            if (sub != .start and sub != .status) return null;
            opts.json = true;
        } else if (eq(arg, "--listen-stdin")) {
            if (sub != .run) return null;
            opts.listen_stdin = true;
        } else if (eq(arg, "--socket")) {
            i += 1;
            if (i >= args.len or args[i].len == 0) return null;
            opts.socket = args[i];
        } else if (mem.startsWith(u8, arg, "--socket=")) {
            const val = arg["--socket=".len..];
            if (val.len == 0) return null;
            opts.socket = val;
        } else if (eq(arg, "--idle-seconds")) {
            if (sub != .start and sub != .run) return null;
            i += 1;
            if (i >= args.len) return null;
            opts.idle_seconds = try wire.parseIdleSeconds(args[i]);
        } else if (mem.startsWith(u8, arg, "--idle-seconds=")) {
            if (sub != .start and sub != .run) return null;
            opts.idle_seconds = try wire.parseIdleSeconds(arg["--idle-seconds=".len..]);
        } else {
            return null;
        }
    }
    return opts;
}

const SocketSpec = struct {
    path: S,
    private_dir: bool,
};

fn hashTagged(h: *crypto.hash.Blake3, tag: S, value: ?S) void {
    h.update(tag);
    h.update(&.{0});
    if (value) |v| {
        h.update(&.{1});
        h.update(v);
    } else {
        h.update(&.{0});
    }
    h.update(&.{0});
}

pub fn computeCompilerId(a: A, exe_path: S, exe_inode: u64, exe_mtime_ns: i128) !S {
    var h = crypto.hash.Blake3.init(.{});
    const ver = wire.protocol_version;
    h.update(mem.asBytes(&ver));
    hashTagged(&h, "rev", sources.revision);
    h.update(&sources.library);
    hashTagged(&h, "os", @tagName(builtin.os.tag));
    hashTagged(&h, "arch", @tagName(builtin.cpu.arch));
    hashTagged(&h, "mode", @tagName(builtin.mode));
    hashTagged(&h, "exe", exe_path);
    h.update(mem.asBytes(&exe_inode));
    h.update(mem.asBytes(&exe_mtime_ns));
    var digest: [32]u8 = undefined;
    h.final(&digest);
    const hex = std.fmt.bytesToHex(digest[0..16], .lower);
    return a.dupe(u8, &hex);
}

fn isTrackedEnvKey(key: S) bool {
    return eq(key, "HOME") or
        eq(key, "USERPROFILE") or
        eq(key, "BLAZE_STORE_DIR") or
        eq(key, "BLAZE_STD") or
        eq(key, "BLAZE_TIMING") or
        eq(key, "BLAZE_COUNT_BOUNDS") or
        mem.startsWith(u8, key, "RUST") or
        mem.startsWith(u8, key, "CARGO_");
}

/// Order-independent digest of all command-relevant environment variables (excluding `BLAZE_DAEMON*` and `BLAZE_JOBS`).
pub fn computeEnvDigest(a: A, env: process.Environ) !S {
    var map = try env.createMap(a);
    defer map.deinit();
    var xor_acc: [32]u8 = @splat(0);
    var count: u64 = 0;
    var it = map.iterator();
    while (it.next()) |entry| {
        const key = entry.key_ptr.*;
        if (!isTrackedEnvKey(key)) continue;
        var entry_h = crypto.hash.Blake3.init(.{});
        entry_h.update(key);
        entry_h.update(&.{0});
        entry_h.update(entry.value_ptr.*);
        var part: [32]u8 = undefined;
        entry_h.final(&part);
        for (&xor_acc, part) |*dst, b| dst.* ^= b;
        count += 1;
    }
    var final_h = crypto.hash.Blake3.init(.{});
    final_h.update("blaze-daemon-env-v1");
    final_h.update(mem.asBytes(&count));
    final_h.update(&xor_acc);
    var digest: [32]u8 = undefined;
    final_h.final(&digest);
    const hex = std.fmt.bytesToHex(digest[0..16], .lower);
    return a.dupe(u8, &hex);
}

pub fn computeSocketSpec(
    a: A,
    override: ?S,
    cwd: S,
    home: ?S,
    store_dir: ?S,
    compiler_id: S,
    env_digest: S,
) !SocketSpec {
    if (override) |raw| {
        if (raw.len == 0 or mem.findScalar(u8, raw, 0) != null) return error.InvalidSocketPath;
        const resolved = if (path.isAbsolute(raw))
            try a.dupe(u8, raw)
        else
            try path.resolve(a, &.{ cwd, raw });
        return .{ .path = resolved, .private_dir = false };
    }
    const base_dir = if (store_dir) |sd|
        if (sd.len != 0) try path.join(a, &.{ sd, "daemon" }) else return error.EmptyStorePath
    else if (home) |h|
        if (h.len != 0) try path.join(a, &.{ h, ".blaze", "daemon" }) else return error.MissingHome
    else
        return error.MissingHome;

    var h = crypto.hash.Blake3.init(.{});
    hashTagged(&h, "compiler", compiler_id);
    hashTagged(&h, "env", env_digest);
    var digest: [32]u8 = undefined;
    h.final(&digest);
    const hex = std.fmt.bytesToHex(digest[0..8], .lower);
    const name = try std.fmt.allocPrint(a, "{s}.sock", .{&hex});
    return .{ .path = try path.join(a, &.{ base_dir, name }), .private_dir = true };
}

const ResolvedIdentity = struct {
    spec: SocketSpec,
    compiler_id: S,
    env_digest: S,
};

fn resolveIdentity(a: A, io: Io, env: process.Environ, cli_override: ?S) !ResolvedIdentity {
    const override = cli_override orelse blk: {
        const from_env = os_fast.lookupEnv(env, "BLAZE_DAEMON_SOCKET") orelse break :blk null;
        break :blk if (from_env.len != 0) from_env else null;
    };
    const cwd = try Io.Dir.cwd().realPathFileAlloc(io, ".", a);
    const exe = try process.executablePathAlloc(io, a);
    var inode: u64 = 0;
    var mtime_ns: i128 = 0;
    if (Io.Dir.cwd().statFile(io, exe, .{})) |stat| {
        inode = @intCast(stat.inode);
        mtime_ns = stat.mtime.nanoseconds;
    } else |err| switch (err) {
        error.FileNotFound, error.AccessDenied, error.NotDir => {},
        else => return err,
    }
    const compiler_id = try computeCompilerId(a, exe, inode, mtime_ns);
    const env_digest = try computeEnvDigest(a, env);
    const home = os_fast.lookupEnv(env, "HOME");
    const store_dir = os_fast.lookupEnv(env, "BLAZE_STORE_DIR");
    const spec = try computeSocketSpec(a, override, cwd, home, store_dir, compiler_id, env_digest);
    return .{ .spec = spec, .compiler_id = compiler_id, .env_digest = env_digest };
}

pub fn command(
    a: A,
    io: Io,
    env: process.Environ,
    args: []const S,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
    execute_fn: anytype,
) !u8 {
    if (args.len == 1 and (eq(args[0], "--help") or eq(args[0], "-h"))) {
        try stdout.writeAll(help);
        return 0;
    }
    const opts = parseCliOptions(env, args) catch |err| {
        try stderr.print("blaze daemon: {t}\n{s}\n", .{ err, daemon_usage });
        return 1;
    } orelse {
        try stderr.print("blaze: {s}\n", .{daemon_usage});
        return 1;
    };
    if (!supported) {
        try stderr.writeAll("blaze daemon: Unix domain sockets are not supported on this platform\n");
        return 1;
    }
    const id = try resolveIdentity(a, io, env, opts.socket);
    return switch (opts.sub) {
        .run => posix_ipc.serveCommand(a, io, id, opts, execute_fn),
        .start => posix_ipc.startCommand(a, io, id, opts, stdout, stderr),
        .status => posix_ipc.statusCommand(a, io, id.spec, opts.json, stdout, stderr),
        .stop => posix_ipc.stopCommand(a, io, id.spec, stdout, stderr),
    };
}

/// Attempt to execute `cmd` through the local build broker.
/// Returns non-null exit code when the broker executed the command (or failed post-dispatch, preserving
/// at-most-once execution); returns null ONLY when safe to fall back locally before execution started.
pub fn tryForward(
    a: A,
    io: Io,
    env: process.Environ,
    cmd: S,
    args: []const S,
    ci: bool,
    explicit_flag: bool,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
) !?u8 {
    assert(wire.supportedCommand(cmd));
    if (!supported) {
        if (explicit_flag) {
            try stderr.writeAll("blaze: warning: daemon unsupported on this platform, running directly\n");
        }
        return null;
    }
    const outcome = try posix_ipc.forwardCommand(a, io, env, cmd, args, ci, stdout, stderr);
    return switch (outcome) {
        .executed => |rc| rc,
        .fallback => |reason| blk: {
            if (explicit_flag) {
                try stderr.print("blaze: warning: daemon unavailable ({t}), running directly\n", .{reason});
            }
            break :blk null;
        },
        .post_dispatch_error => |err| blk: {
            try stderr.print("blaze: daemon connection lost during execution ({t})\n", .{err});
            break :blk @as(u8, 1);
        },
    };
}

const posix_ipc = if (supported) struct {
    const sun_path_len = @typeInfo(@FieldType(c.sockaddr.un, "path")).array.len;
    const default_client_io_timeout_ms: u32 = 5_000;
    const client_connect_timeout_ms: u32 = 5_000;
    const client_send_timeout_ms: u32 = 5_000;
    const client_control_timeout_ms: u32 = 5_000;
    const client_run_reply_timeout_ms: u32 = 30 * 60 * 1000;
    const max_connect_busy_retries: u32 = 20;

    const SockAddr = struct {
        addr: c.sockaddr.un,
        len: c.socklen_t,
    };

    const PathMeta = struct {
        kind: Io.File.Kind,
        uid: c.uid_t,
        mode: u32,
        inode: u64,
        dev: u64,
    };

    const BoundSocket = struct {
        fd: c.fd_t,
        meta: PathMeta,
    };

    pub const PeerCred = struct {
        uid: c.uid_t,
        pid: ?c.pid_t,
    };

    const ForwardOutcome = union(enum) {
        executed: u8,
        fallback: anyerror,
        post_dispatch_error: anyerror,
    };

    var signal_wake_fd: atomic.Value(c.fd_t) = .init(-1);
    var stop_requested: atomic.Value(bool) = .init(false);

    fn onStopSignal(_: posix.SIG) callconv(.c) void {
        stop_requested.store(true, .release);
        const fd = signal_wake_fd.load(.acquire);
        if (fd >= 0) {
            const byte = [1]u8{'s'};
            _ = c.write(fd, &byte, 1);
        }
    }

    fn modeToKind(mode: u32) Io.File.Kind {
        const fmt = if (builtin.os.tag == .linux) mode & os.linux.S.IFMT else mode & c.S.IFMT;
        if (builtin.os.tag == .linux) {
            return switch (fmt) {
                os.linux.S.IFSOCK => .unix_domain_socket,
                os.linux.S.IFDIR => .directory,
                os.linux.S.IFREG => .file,
                os.linux.S.IFLNK => .sym_link,
                else => .unknown,
            };
        }
        return switch (fmt) {
            c.S.IFSOCK => .unix_domain_socket,
            c.S.IFDIR => .directory,
            c.S.IFREG => .file,
            c.S.IFLNK => .sym_link,
            else => .unknown,
        };
    }

    fn statEntryNoFollow(dir_fd: c.fd_t, name_z: [*:0]const u8) !?PathMeta {
        if (builtin.os.tag == .linux) {
            const L = os.linux;
            var st: L.Statx = undefined;
            const rc = L.statx(dir_fd, name_z, L.AT.SYMLINK_NOFOLLOW, .BASIC_STATS, &st);
            switch (L.errno(rc)) {
                .SUCCESS => {},
                .NOENT, .NOTDIR => return null,
                .ACCES, .PERM => return error.AccessDenied,
                else => return error.StatFailed,
            }
            if (!st.mask.TYPE or !st.mask.UID or !st.mask.INO) return error.StatFailed;
            return .{
                .kind = modeToKind(st.mode),
                .uid = st.uid,
                .mode = st.mode,
                .inode = st.ino,
                .dev = (@as(u64, st.dev_major) << 32) | st.dev_minor,
            };
        }
        var st: c.Stat = undefined;
        const rc = c.fstatat(dir_fd, name_z, &st, c.AT.SYMLINK_NOFOLLOW);
        if (rc != 0) {
            return switch (c.errno(rc)) {
                .NOENT, .NOTDIR => null,
                .ACCES, .PERM => error.AccessDenied,
                else => error.StatFailed,
            };
        }
        return .{
            .kind = modeToKind(@intCast(st.mode)),
            .uid = st.uid,
            .mode = @intCast(st.mode),
            .inode = @intCast(st.ino),
            .dev = @intCast(st.dev),
        };
    }

    fn statPathNoFollow(a: A, target: S) !?PathMeta {
        const z = try a.dupeSentinel(u8, target, 0);
        defer a.free(z);
        const fdcwd: c.fd_t = if (builtin.os.tag == .linux) os.linux.AT.FDCWD else c.AT.FDCWD;
        return statEntryNoFollow(fdcwd, z.ptr);
    }

    fn unlinkIfMatching(dir_fd: c.fd_t, base_z: [*:0]const u8, expected: PathMeta) !bool {
        const cur = (try statEntryNoFollow(dir_fd, base_z)) orelse return false;
        if (cur.kind != .unix_domain_socket or
            cur.uid != c.geteuid() or
            cur.inode != expected.inode or
            cur.dev != expected.dev)
        {
            return false;
        }
        const rc = c.unlinkat(dir_fd, base_z, 0);
        if (rc == 0) return true;
        return switch (c.errno(rc)) {
            .NOENT => false,
            .ACCES, .PERM => error.AccessDenied,
            else => error.UnlinkFailed,
        };
    }

    fn unlinkIfMatchingLogged(dir_fd: c.fd_t, base_z: [*:0]const u8, expected: PathMeta, label: S) void {
        if (unlinkIfMatching(dir_fd, base_z, expected)) |_| {} else |err| {
            std.log.err("blaze daemon: failed to remove socket {s}: {t}", .{ label, err });
        }
    }

    fn makeSockAddr(socket_path: S) !SockAddr {
        if (socket_path.len == 0 or socket_path.len >= sun_path_len) return error.SocketPathTooLong;
        if (mem.findScalar(u8, socket_path, 0) != null) return error.InvalidSocketPath;
        var addr: c.sockaddr.un = .{ .path = @splat(0) };
        @memcpy(addr.path[0..socket_path.len], socket_path);
        const len: c.socklen_t = @intCast(@offsetOf(c.sockaddr.un, "path") + socket_path.len + 1);
        if (@hasField(c.sockaddr.un, "len")) addr.len = @intCast(len);
        return .{ .addr = addr, .len = len };
    }

    fn configureSocketFd(fd: c.fd_t, nonblocking: bool) !void {
        if (c.fcntl(fd, c.F.SETFD, @as(c_int, c.FD_CLOEXEC)) != 0) return error.SocketCreateFailed;
        if (nonblocking) {
            const nb: c_int = @intCast(@as(u32, @bitCast(c.O{ .NONBLOCK = true })));
            const flags = c.fcntl(fd, c.F.GETFL);
            if (flags < 0 or c.fcntl(fd, c.F.SETFL, flags | nb) != 0) return error.SocketCreateFailed;
        }
        if (builtin.os.tag.isDarwin()) {
            const one: c_int = 1;
            if (c.setsockopt(fd, c.SOL.SOCKET, c.SO.NOSIGPIPE, &one, @sizeOf(c_int)) != 0) {
                return error.SocketCreateFailed;
            }
        }
    }

    fn openSocket(nonblocking: bool) !c.fd_t {
        const fd = c.socket(c.AF.UNIX, c.SOCK.STREAM, 0);
        if (fd < 0) return error.SocketCreateFailed;
        errdefer _ = c.close(fd);
        try configureSocketFd(fd, nonblocking);
        return fd;
    }

    pub fn verifyPeerUid(fd: c.fd_t, expected_uid: c.uid_t) !PeerCred {
        assert(fd >= 0);
        if (builtin.os.tag == .linux) {
            const Ucred = extern struct { pid: c.pid_t, uid: c.uid_t, gid: c.gid_t };
            var cred: Ucred = undefined;
            var len: c.socklen_t = @sizeOf(Ucred);
            if (c.getsockopt(fd, c.SOL.SOCKET, c.SO.PEERCRED, &cred, &len) != 0 or len != @sizeOf(Ucred)) {
                return error.PeerCredFailed;
            }
            if (cred.uid != expected_uid) return error.PeerUidMismatch;
            return .{ .uid = cred.uid, .pid = cred.pid };
        }
        if (builtin.os.tag.isDarwin()) {
            var euid: os_fast.PeerId = undefined;
            var egid: os_fast.PeerId = undefined;
            if (os_fast.getpeereid(fd, &euid, &egid) != 0) return error.PeerCredFailed;
            if (euid != expected_uid) return error.PeerUidMismatch;
            return .{ .uid = euid, .pid = null };
        }
        return error.PeerCredUnsupported;
    }

    fn pollSocketWait(fd: c.fd_t, events: i16, wake_read_fd: c.fd_t, deadline_ns: u64) !void {
        // Loop ends when fd is ready, wake_read_fd signals, or monotonic deadline_ns expires.
        while (true) {
            if (wake_read_fd >= 0 and stop_requested.load(.acquire)) return error.ShutdownRequested;
            const now = nowNs();
            if (now >= deadline_ns) return error.ClientTimedOut;
            const rem_ms = (deadline_ns - now + time.ns_per_ms - 1) / time.ns_per_ms;
            const timeout_ms: c_int = @intCast(@min(rem_ms, @as(u64, std.math.maxInt(c_int))));
            var pfds = [_]c.pollfd{
                .{ .fd = fd, .events = events, .revents = 0 },
                .{ .fd = wake_read_fd, .events = c.POLL.IN, .revents = 0 },
            };
            const nfds: c.nfds_t = if (wake_read_fd >= 0) 2 else 1;
            const ready = c.poll(&pfds, nfds, timeout_ms);
            if (ready == 0) continue;
            if (ready < 0) {
                if (c.errno(ready) == .INTR) continue;
                return error.PollFailed;
            }
            if (wake_read_fd >= 0 and (pfds[1].revents & c.POLL.IN) != 0) return error.ShutdownRequested;
            if ((pfds[0].revents & (c.POLL.ERR | c.POLL.NVAL)) != 0) return error.BrokenPipe;
            return;
        }
    }

    fn deadlineAfterMs(timeout_ms: u32) u64 {
        return nowNs() + @as(u64, timeout_ms) * time.ns_per_ms;
    }

    fn writeAllFdUntil(fd: c.fd_t, data: S, wake_read_fd: c.fd_t, deadline_ns: u64) !void {
        var rest = data;
        // Loop ends when all bytes are sent, socket breaks, absolute deadline_ns expires, or shutdown signals.
        while (rest.len != 0) {
            if (wake_read_fd >= 0 and stop_requested.load(.acquire)) return error.ShutdownRequested;
            if (nowNs() >= deadline_ns) return error.ClientTimedOut;
            const n = c.send(fd, rest.ptr, rest.len, c.MSG.NOSIGNAL);
            if (n > 0) {
                rest = rest[@intCast(n)..];
                continue;
            }
            if (n < 0) {
                switch (c.errno(n)) {
                    .INTR => continue,
                    .AGAIN => {
                        try pollSocketWait(fd, c.POLL.OUT, wake_read_fd, deadline_ns);
                        continue;
                    },
                    else => return error.BrokenPipe,
                }
            }
            return error.BrokenPipe;
        }
    }

    fn writeAllFdBounded(fd: c.fd_t, data: S, wake_read_fd: c.fd_t, timeout_ms: u32) !void {
        return writeAllFdUntil(fd, data, wake_read_fd, deadlineAfterMs(timeout_ms));
    }

    const ReadResult = enum { ok, eof, truncated };

    fn readExactFdUntil(fd: c.fd_t, buf: []u8, wake_read_fd: c.fd_t, deadline_ns: u64) !ReadResult {
        var rest = buf;
        // Loop ends when buf is full, EOF arrives, absolute deadline_ns expires, or shutdown signals.
        while (rest.len != 0) {
            if (wake_read_fd >= 0 and stop_requested.load(.acquire)) return error.ShutdownRequested;
            if (nowNs() >= deadline_ns) return error.ClientTimedOut;
            const n = c.read(fd, rest.ptr, rest.len);
            if (n > 0) {
                rest = rest[@intCast(n)..];
                continue;
            }
            if (n == 0) return if (rest.len == buf.len) .eof else .truncated;
            switch (c.errno(n)) {
                .INTR => continue,
                .AGAIN => {
                    try pollSocketWait(fd, c.POLL.IN, wake_read_fd, deadline_ns);
                    continue;
                },
                else => return error.SocketReadFailed,
            }
        }
        return .ok;
    }

    fn readExactFdBounded(fd: c.fd_t, buf: []u8, wake_read_fd: c.fd_t, timeout_ms: u32) !ReadResult {
        return readExactFdUntil(fd, buf, wake_read_fd, deadlineAfterMs(timeout_ms));
    }

    fn sendReplyFd(
        fd: c.fd_t,
        a: A,
        status: u8,
        stdout: S,
        stderr: S,
        error_code: ?S,
        wake_read_fd: c.fd_t,
        timeout_ms: u32,
    ) !void {
        const header_frame = try wire.encodeReplyHeaderFrame(a, status, stdout.len, stderr.len, error_code);
        defer a.free(header_frame);
        const deadline_ns = deadlineAfterMs(timeout_ms);
        try writeAllFdUntil(fd, header_frame, wake_read_fd, deadline_ns);
        if (stdout.len != 0) try writeAllFdUntil(fd, stdout, wake_read_fd, deadline_ns);
        if (stderr.len != 0) try writeAllFdUntil(fd, stderr, wake_read_fd, deadline_ns);
    }

    fn readReplyFdBounded(fd: c.fd_t, a: A, timeout_ms: u32) !wire.Reply {
        const deadline_ns = deadlineAfterMs(timeout_ms);
        var prefix: [4]u8 = undefined;
        if (try readExactFdUntil(fd, &prefix, -1, deadline_ns) != .ok) return error.TruncatedReplyHeader;
        const header_len = mem.readInt(u32, &prefix, .little);
        try wire.validateReplyHeaderLen(header_len);
        const header_bytes = try a.alloc(u8, header_len);
        if (try readExactFdUntil(fd, header_bytes, -1, deadline_ns) != .ok) return error.TruncatedReplyHeader;
        const header = try wire.decodeReplyHeaderPayload(a, header_bytes);
        const stdout = try a.alloc(u8, header.stdout_len);
        if (try readExactFdUntil(fd, stdout, -1, deadline_ns) != .ok) return error.TruncatedReplyBody;
        const stderr = try a.alloc(u8, header.stderr_len);
        if (try readExactFdUntil(fd, stderr, -1, deadline_ns) != .ok) return error.TruncatedReplyBody;
        return .{ .header = header, .stdout = stdout, .stderr = stderr };
    }

    fn ensureSocketDir(a: A, io: Io, spec: SocketSpec) !void {
        const dir_path = path.dirname(spec.path) orelse return error.InvalidSocketPath;
        var dir = try Io.Dir.cwd().createDirPathOpen(io, dir_path, .{
            .permissions = .fromMode(0o700),
            .open_options = .{ .iterate = true, .follow_symlinks = false },
        });
        defer dir.close(io);
        const meta = (try statPathNoFollow(a, dir_path)) orelse return error.InvalidSocketDirectory;
        if (meta.kind != .directory) return error.InvalidSocketDirectory;
        const my_uid = c.geteuid();
        if (spec.private_dir) {
            if (meta.uid != my_uid) return error.SocketDirectoryOwnerMismatch;
            if (c.fchmod(dir.handle, 0o700) != 0) return error.SocketDirectoryPermissions;
        } else {
            const sticky = (meta.mode & 0o1000) != 0;
            if (meta.uid != my_uid and !sticky) return error.SocketDirectoryOwnerMismatch;
        }
    }

    fn openOwnedLockFile(a: A, io: Io, spec: SocketSpec, suffix: S, nonblocking: bool) !Io.File {
        try ensureSocketDir(a, io, spec);
        const lock_path = try std.fmt.allocPrint(a, "{s}{s}", .{ spec.path, suffix });
        defer a.free(lock_path);
        const file = try Io.Dir.cwd().createFile(io, lock_path, .{
            .truncate = false,
            .lock = .exclusive,
            .lock_nonblocking = nonblocking,
            .permissions = .fromMode(0o600),
        });
        errdefer file.close(io);
        const meta = (try statPathNoFollow(a, lock_path)) orelse return error.InvalidLockFile;
        if (meta.kind != .file or meta.uid != c.geteuid()) return error.InvalidLockFile;
        return file;
    }

    fn isDaemonAlive(a: A, io: Io, spec: SocketSpec) !bool {
        const file = openOwnedLockFile(a, io, spec, ".alive", true) catch |err| switch (err) {
            error.WouldBlock => return true,
            else => return err,
        };
        file.close(io);
        return false;
    }

    /// Remove a dead Unix domain socket anchored on its parent directory fd only after confirming
    /// no live daemon holds `.alive`, the entry is a socket owned by this UID, and inode+dev match.
    fn removeStaleSocketIfOwned(a: A, io: Io, spec: SocketSpec) !bool {
        if (try isDaemonAlive(a, io, spec)) return false;
        const dir_path = path.dirname(spec.path) orelse return error.InvalidSocketPath;
        const base = path.basename(spec.path);
        var dir = Io.Dir.cwd().openDir(io, dir_path, .{ .follow_symlinks = false }) catch |err| switch (err) {
            error.FileNotFound => return false,
            else => return err,
        };
        defer dir.close(io);
        const base_z = try a.dupeSentinel(u8, base, 0);
        defer a.free(base_z);
        const meta = (try statEntryNoFollow(dir.handle, base_z.ptr)) orelse return false;
        if (meta.kind != .unix_domain_socket) return error.NotASocket;
        if (meta.uid != c.geteuid()) return error.SocketOwnerMismatch;
        return unlinkIfMatching(dir.handle, base_z.ptr, meta);
    }

    fn connectOnce(socket_path: S) !?c.fd_t {
        const sa = try makeSockAddr(socket_path);
        const fd = try openSocket(true);
        errdefer _ = c.close(fd);
        const deadline_ns = nowNs() + @as(u64, client_connect_timeout_ms) * time.ns_per_ms;
        var retries: u32 = 0;
        while (retries < 16) : (retries += 1) {
            const rc = c.connect(fd, @ptrCast(&sa.addr), sa.len);
            if (rc == 0) {
                _ = try verifyPeerUid(fd, c.geteuid());
                return fd;
            }
            switch (c.errno(rc)) {
                .INTR => continue,
                .INPROGRESS, .AGAIN => {
                    try pollSocketWait(fd, c.POLL.OUT, -1, deadline_ns);
                    var so_err: c_int = 0;
                    var err_len: c.socklen_t = @sizeOf(c_int);
                    if (c.getsockopt(fd, c.SOL.SOCKET, c.SO.ERROR, &so_err, &err_len) != 0) return error.ConnectFailed;
                    if (so_err == 0) {
                        _ = try verifyPeerUid(fd, c.geteuid());
                        return fd;
                    }
                    if (so_err < 0) return error.ConnectFailed;
                    const err_code: c.E = @fromBackingInt(@intCast(so_err));
                    return switch (err_code) {
                        .CONNREFUSED => error.StaleSocket,
                        .NOTSOCK, .PROTOTYPE, .OPNOTSUPP => error.NotASocket,
                        .ACCES, .PERM => error.AccessDenied,
                        else => error.ConnectFailed,
                    };
                },
                .NOENT => {
                    _ = c.close(fd);
                    return null;
                },
                // errdefer closes `fd`; do not close a second time here.
                .CONNREFUSED => return error.StaleSocket,
                .NOTSOCK, .PROTOTYPE, .OPNOTSUPP => return error.NotASocket,
                .ACCES, .PERM => return error.AccessDenied,
                else => return error.ConnectFailed,
            }
        }
        return error.ConnectFailed;
    }

    fn bindListener(a: A, io: Io, spec: SocketSpec) !BoundSocket {
        try ensureSocketDir(a, io, spec);
        const sa = try makeSockAddr(spec.path);
        const dir_path = path.dirname(spec.path) orelse return error.InvalidSocketPath;
        const base = path.basename(spec.path);
        var dir = try Io.Dir.cwd().openDir(io, dir_path, .{ .follow_symlinks = false });
        defer dir.close(io);
        const base_z = try a.dupeSentinel(u8, base, 0);
        defer a.free(base_z);
        var fd = try openSocket(false);
        errdefer _ = c.close(fd);
        // Ensure fd != 0 so dup2(fd, 0) during spawn always clears FD_CLOEXEC on child stdin.
        if (fd == 0) {
            const moved = c.fcntl(fd, c.F.DUPFD_CLOEXEC, @as(c_int, 3));
            if (moved < 0) return error.SocketCreateFailed;
            _ = c.close(fd);
            fd = moved;
        }
        const old_mask = c.umask(0o177);
        const bind_rc = c.bind(fd, @ptrCast(&sa.addr), sa.len);
        _ = c.umask(old_mask);
        if (bind_rc != 0) return error.SocketBindFailed;
        const meta = (try statEntryNoFollow(dir.handle, base_z.ptr)) orelse return error.SocketBindFailed;
        if (meta.kind != .unix_domain_socket) return error.SocketBindFailed;
        errdefer unlinkIfMatchingLogged(dir.handle, base_z.ptr, meta, spec.path);
        if (c.fchmodat(dir.handle, base_z.ptr, 0o600, 0) != 0) return error.SocketPermissionsFailed;
        if (c.listen(fd, 128) != 0) return error.SocketListenFailed;
        return .{ .fd = fd, .meta = meta };
    }

    fn removeOwnedSocket(a: A, io: Io, spec: SocketSpec, expected: PathMeta, use_lock: bool) void {
        var lock_file: ?Io.File = null;
        if (use_lock) {
            lock_file = openOwnedLockFile(a, io, spec, ".lock", false) catch null;
        }
        defer if (lock_file) |f| f.close(io);
        const dir_path = path.dirname(spec.path) orelse return;
        const base = path.basename(spec.path);
        var dir = Io.Dir.cwd().openDir(io, dir_path, .{ .follow_symlinks = false }) catch return;
        defer dir.close(io);
        const base_z = a.dupeSentinel(u8, base, 0) catch return;
        defer a.free(base_z);
        unlinkIfMatchingLogged(dir.handle, base_z.ptr, expected, spec.path);
    }

    fn spawnDetached(a: A, io: Io, spec: SocketSpec, idle_seconds: u32) !void {
        const bound = try bindListener(a, io, spec);
        var handed_off = false;
        defer {
            _ = c.close(bound.fd);
            if (!handed_off) removeOwnedSocket(a, io, spec, bound.meta, false);
        }
        const exe = try process.executablePathAlloc(io, a);
        const idle_str = try std.fmt.allocPrint(a, "{d}", .{idle_seconds});
        var child_env = try os_fast.environment(a);
        defer child_env.deinit();
        _ = child_env.swapRemove("BLAZE_DAEMON");
        const listener_file: Io.File = .{ .handle = bound.fd, .flags = .{ .nonblocking = false } };
        _ = try process.spawn(io, .{
            .argv = &.{ exe, "daemon", "run", "--listen-stdin", "--socket", spec.path, "--idle-seconds", idle_str },
            .environ_map = &child_env,
            .stdin = .{ .file = listener_file },
            .stdout = .ignore,
            .stderr = .ignore,
            .pgid = 0,
        });
        handed_off = true;
    }

    fn connectOrStart(a: A, io: Io, spec: SocketSpec, idle_seconds: u32) !c.fd_t {
        if (connectOnce(spec.path)) |opt| {
            if (opt) |fd| return fd;
        } else |err| if (err != error.StaleSocket) return err;

        const lock_file = try openOwnedLockFile(a, io, spec, ".lock", false);
        defer lock_file.close(io);
        if (connectOnce(spec.path)) |opt| {
            if (opt) |fd| return fd;
        } else |err| {
            if (err != error.StaleSocket) return err;
            const removed = try removeStaleSocketIfOwned(a, io, spec);
            if (!removed) {
                // Live broker still holds `.alive` (e.g. transient backlog refusal); retry connect.
                var tries: u32 = 0;
                while (tries < max_connect_busy_retries) : (tries += 1) {
                    try io.sleep(.fromMilliseconds(25), .awake);
                    if (connectOnce(spec.path)) |retry_opt| {
                        if (retry_opt) |fd| return fd;
                    } else |retry_err| if (retry_err != error.StaleSocket) return retry_err;
                }
                return error.DaemonBusy;
            }
        }
        try spawnDetached(a, io, spec, idle_seconds);
        // Probe once on its own connection so the newly spawned broker is confirmed alive
        // before releasing the start lock or issuing a build request.
        {
            const probe_fd = (try connectOnce(spec.path)) orelse return error.DaemonStartFailed;
            defer _ = c.close(probe_fd);
            const probe = try exchange(a, probe_fd, .{ .version = wire.protocol_version, .op = .status });
            if (probe.header.status != 0) return error.DaemonStartFailed;
        }
        return (try connectOnce(spec.path)) orelse return error.DaemonStartFailed;
    }

    fn exchangeBounded(a: A, fd: c.fd_t, req: wire.Request, reply_timeout_ms: u32) !wire.Reply {
        const frame = try wire.encodeRequestFrame(a, req);
        defer a.free(frame);
        try writeAllFdBounded(fd, frame, -1, client_send_timeout_ms);
        return readReplyFdBounded(fd, a, reply_timeout_ms);
    }

    fn exchange(a: A, fd: c.fd_t, req: wire.Request) !wire.Reply {
        const timeout = if (req.op == .run) client_run_reply_timeout_ms else client_control_timeout_ms;
        return exchangeBounded(a, fd, req, timeout);
    }

    fn queryStatus(a: A, socket_path: S) !?wire.StatusInfo {
        const fd = connectOnce(socket_path) catch |err| {
            if (err == error.StaleSocket) return null;
            return err;
        } orelse return null;
        defer _ = c.close(fd);
        const reply = try exchange(a, fd, .{ .version = wire.protocol_version, .op = .status });
        if (reply.header.status != 0) return error.DaemonStatusFailed;
        return try json.parseFromSliceLeaky(wire.StatusInfo, a, reply.stdout, .{ .ignore_unknown_fields = true });
    }

    fn startCommand(
        a: A,
        io: Io,
        id: ResolvedIdentity,
        opts: CliOptions,
        stdout: *Io.Writer,
        stderr: *Io.Writer,
    ) !u8 {
        const fd = connectOrStart(a, io, id.spec, opts.idle_seconds) catch |err| {
            try stderr.print("blaze daemon: failed to start ({t})\n", .{err});
            return 1;
        };
        defer _ = c.close(fd);
        const reply = exchange(a, fd, .{ .version = wire.protocol_version, .op = .status }) catch |err| {
            try stderr.print("blaze daemon: started but status failed ({t})\n", .{err});
            return 1;
        };
        if (reply.header.status != 0) {
            try stderr.writeAll(reply.stderr);
            return reply.header.status;
        }
        const info = try json.parseFromSliceLeaky(wire.StatusInfo, a, reply.stdout, .{ .ignore_unknown_fields = true });
        if (opts.json) {
            try stdout.writeAll(reply.stdout);
            try stdout.writeByte('\n');
        } else {
            try stdout.print("blaze daemon running (pid={d}, socket={s})\n", .{ info.pid, info.socket });
        }
        return 0;
    }

    fn statusCommand(a: A, _: Io, spec: SocketSpec, as_json: bool, stdout: *Io.Writer, stderr: *Io.Writer) !u8 {
        const info = (try queryStatus(a, spec.path)) orelse {
            if (as_json) {
                try stdout.print("{{\"running\":false,\"socket\":\"{f}\"}}\n", .{std.zig.fmtString(spec.path)});
            } else {
                try stderr.print("blaze daemon: not running ({s})\n", .{spec.path});
            }
            return 1;
        };
        if (as_json) {
            try json.Stringify.value(info, .{}, stdout);
            try stdout.writeByte('\n');
        } else {
            try stdout.print(
                "pid: {d}\nsocket: {s}\nuptime_secs: {d}\nidle_timeout_secs: {d}\nrequests_served: {d}\nlibrary_loaded: {}\n",
                .{
                    info.pid,
                    info.socket,
                    info.uptime_secs,
                    info.idle_timeout_secs,
                    info.requests_served,
                    info.library_loaded,
                },
            );
        }
        return 0;
    }

    fn stopCommand(a: A, io: Io, spec: SocketSpec, stdout: *Io.Writer, stderr: *Io.Writer) !u8 {
        const fd = connectOnce(spec.path) catch |err| {
            if (err == error.NotASocket) {
                try stderr.print("blaze daemon: refusing to remove '{s}' ({t})\n", .{ spec.path, err });
                return 1;
            }
            if (err == error.StaleSocket) {
                const lock_file = try openOwnedLockFile(a, io, spec, ".lock", false);
                defer lock_file.close(io);
                if (connectOnce(spec.path)) |live| {
                    if (live) |live_fd| {
                        defer _ = c.close(live_fd);
                        _ = try exchange(a, live_fd, .{ .version = wire.protocol_version, .op = .stop });
                        try stdout.writeAll("blaze daemon stopped\n");
                        return 0;
                    }
                } else |re_err| if (re_err == error.StaleSocket) {
                    const cleaned = removeStaleSocketIfOwned(a, io, spec) catch |clean_err| {
                        try stderr.print("blaze daemon: refusing to remove '{s}' ({t})\n", .{ spec.path, clean_err });
                        return 1;
                    };
                    if (cleaned) {
                        try stdout.writeAll("blaze daemon: not running (cleaned stale socket)\n");
                    } else {
                        try stderr.writeAll("blaze daemon: busy\n");
                        return 1;
                    }
                    return 0;
                }
                try stdout.writeAll("blaze daemon: not running\n");
                return 0;
            }
            return err;
        } orelse {
            try stdout.writeAll("blaze daemon: not running\n");
            return 0;
        };
        defer _ = c.close(fd);
        const reply = try exchange(a, fd, .{ .version = wire.protocol_version, .op = .stop });
        if (reply.stdout.len != 0) {
            try stdout.writeAll(reply.stdout);
        } else {
            try stdout.writeAll("blaze daemon stopped\n");
        }
        return reply.header.status;
    }

    fn isPreExecutionRejection(error_code: ?S) bool {
        const code = error_code orelse return false;
        return eq(code, "env_mismatch") or eq(code, "version_mismatch") or eq(code, "compiler_mismatch");
    }

    fn forwardCommand(
        a: A,
        io: Io,
        env: process.Environ,
        cmd: S,
        args: []const S,
        ci: bool,
        stdout: *Io.Writer,
        stderr: *Io.Writer,
    ) !ForwardOutcome {
        const id = resolveIdentity(a, io, env, null) catch |err| {
            if (err == error.OutOfMemory) return err;
            return .{ .fallback = err };
        };
        const idle_seconds = defaultIdleFromEnv(env) catch wire.default_idle_seconds;
        const cwd = Io.Dir.cwd().realPathFileAlloc(io, ".", a) catch |err| {
            if (err == error.OutOfMemory) return err;
            return .{ .fallback = err };
        };
        const frame = wire.encodeRequestFrame(a, .{
            .version = wire.protocol_version,
            .op = .run,
            .cmd = cmd,
            .cwd = cwd,
            .args = args,
            .ci = ci,
            .compiler_id = id.compiler_id,
            .env_digest = id.env_digest,
        }) catch |err| {
            if (err == error.OutOfMemory) return err;
            return .{ .fallback = err };
        };
        defer a.free(frame);

        const fd = connectOrStart(a, io, id.spec, idle_seconds) catch |err| {
            if (err == error.OutOfMemory) return err;
            return .{ .fallback = err };
        };
        defer _ = c.close(fd);

        // Once the request frame is sent, the broker may execute the command.
        // Do not retry locally on ambiguous post-dispatch disconnect (at-most-once execution).
        writeAllFdBounded(fd, frame, -1, client_send_timeout_ms) catch |err| return .{ .post_dispatch_error = err };
        const reply = readReplyFdBounded(fd, a, client_run_reply_timeout_ms) catch |err| {
            if (err == error.OutOfMemory) return err;
            return .{ .post_dispatch_error = err };
        };
        if (isPreExecutionRejection(reply.header.error_code)) {
            return .{ .fallback = error.DaemonIncompatible };
        }
        if (reply.stdout.len != 0) try stdout.writeAll(reply.stdout);
        if (reply.stderr.len != 0) try stderr.writeAll(reply.stderr);
        return .{ .executed = reply.header.status };
    }

    fn detachStdinListener() !c.fd_t {
        const listen_fd = c.fcntl(0, c.F.DUPFD_CLOEXEC, @as(c_int, 3));
        if (listen_fd < 0) return error.SocketCreateFailed;
        errdefer _ = c.close(listen_fd);
        const devnull = c.open("/dev/null", .{ .ACCMODE = .RDONLY, .CLOEXEC = true });
        if (devnull < 0) return error.DevNullOpenFailed;
        defer _ = c.close(devnull);
        if (c.dup2(devnull, 0) < 0) return error.StdinRedirectFailed;
        return listen_fd;
    }

    fn makeNonblockingPipe() ![2]c.fd_t {
        var fds: [2]c.fd_t = .{ -1, -1 };
        if (c.pipe(&fds) != 0) return error.PipeFailed;
        errdefer {
            _ = c.close(fds[0]);
            _ = c.close(fds[1]);
        }
        const nonblock: c_int = @intCast(@as(u32, @bitCast(c.O{ .NONBLOCK = true })));
        for (fds) |fd| {
            if (c.fcntl(fd, c.F.SETFD, @as(c_int, c.FD_CLOEXEC)) != 0) return error.PipeFailed;
            const flags = c.fcntl(fd, c.F.GETFL);
            if (flags < 0 or c.fcntl(fd, c.F.SETFL, flags | nonblock) != 0) return error.PipeFailed;
        }
        return fds;
    }

    const ServeConfig = struct {
        spec: SocketSpec,
        listen_fd: c.fd_t,
        bound_meta: PathMeta,
        idle_seconds: u32,
        compiler_id: S,
        env_digest: S,
        install_signals: bool,
        apply_chdir: bool = true,
        lock_on_shutdown: bool = true,
        client_io_timeout_ms: u32 = default_client_io_timeout_ms,
    };

    fn serveCommand(
        a: A,
        io: Io,
        id: ResolvedIdentity,
        opts: CliOptions,
        execute_fn: anytype,
    ) !u8 {
        // Prevent any child process spawned during builds/tests from recursing back into this broker.
        // Identity & env digest were already captured before mutating C environ.
        _ = os_fast.unsetenv("BLAZE_DAEMON");

        var listen_fd: c.fd_t = -1;
        var bound_meta: PathMeta = undefined;
        var alive_lock: ?Io.File = null;
        defer if (alive_lock) |f| f.close(io);

        if (opts.listen_stdin) {
            listen_fd = try detachStdinListener();
            errdefer _ = c.close(listen_fd);
            alive_lock = try openOwnedLockFile(a, io, id.spec, ".alive", true);
            bound_meta = (try statPathNoFollow(a, id.spec.path)) orelse return error.SocketNotFound;
        } else {
            const lock_file = try openOwnedLockFile(a, io, id.spec, ".lock", false);
            defer lock_file.close(io);
            if (connectOnce(id.spec.path)) |opt| {
                if (opt) |fd| {
                    _ = c.close(fd);
                    return error.DaemonAlreadyRunning;
                }
            } else |err| {
                if (err != error.StaleSocket) return err;
                if (!try removeStaleSocketIfOwned(a, io, id.spec)) return error.DaemonAlreadyRunning;
            }
            alive_lock = try openOwnedLockFile(a, io, id.spec, ".alive", true);
            const bound = try bindListener(a, io, id.spec);
            listen_fd = bound.fd;
            bound_meta = bound.meta;
        }

        // `serveLoop` owns closing `listen_fd` and removing the owned socket before sending stop ack.
        try serveLoop(io, .{
            .spec = id.spec,
            .listen_fd = listen_fd,
            .bound_meta = bound_meta,
            .idle_seconds = opts.idle_seconds,
            .compiler_id = id.compiler_id,
            .env_digest = id.env_digest,
            .install_signals = true,
            .apply_chdir = true,
            .lock_on_shutdown = true,
        }, execute_fn);
        return 0;
    }

    fn pollAccept(listen_fd: c.fd_t, wake_read_fd: c.fd_t, idle_ns: u64, last_activity_ns: u64) !?c.fd_t {
        // Loop ends when a client connects, a stop signal arrives, idle_ns elapses, or listener fails.
        while (true) {
            if (wake_read_fd >= 0 and stop_requested.load(.acquire)) return null;
            var timeout_ms: c_int = -1;
            if (idle_ns != 0) {
                const elapsed = nowNs() -| last_activity_ns;
                if (elapsed >= idle_ns) return null;
                const rem_ms = (idle_ns - elapsed + time.ns_per_ms - 1) / time.ns_per_ms;
                timeout_ms = @intCast(@min(rem_ms, @as(u64, std.math.maxInt(c_int))));
            }
            var pfds = [_]c.pollfd{
                .{ .fd = listen_fd, .events = c.POLL.IN, .revents = 0 },
                .{ .fd = wake_read_fd, .events = c.POLL.IN, .revents = 0 },
            };
            const nfds: c.nfds_t = if (wake_read_fd >= 0) 2 else 1;
            const ready = c.poll(&pfds, nfds, timeout_ms);
            if (ready == 0) continue;
            if (ready < 0) {
                if (c.errno(ready) == .INTR) continue;
                return error.PollFailed;
            }
            if (wake_read_fd >= 0 and (pfds[1].revents & c.POLL.IN) != 0) return null;
            if ((pfds[0].revents & (c.POLL.ERR | c.POLL.NVAL)) != 0) return error.ListenerClosed;
            if ((pfds[0].revents & c.POLL.IN) == 0) continue;
            const fd = c.accept(listen_fd, null, null);
            if (fd >= 0) return fd;
            switch (c.errno(fd)) {
                .INTR, .AGAIN, .CONNABORTED => continue,
                else => return error.AcceptFailed,
            }
        }
    }

    const ServerState = struct {
        io: Io,
        config: ServeConfig,
        orig_cwd_fd: c.fd_t,
        wake_read_fd: c.fd_t,
        start_ns: u64,
        requests_served: u64 = 0,
        persistent: *commands.Persistent,
        stopping: bool = false,
        stop_reply_fd: ?c.fd_t = null,
    };

    fn trySendReplyFd(server: *const ServerState, fd: c.fd_t, a: A, status: u8, stdout: S, stderr: S, code: ?S) void {
        sendReplyFd(
            fd,
            a,
            status,
            stdout,
            stderr,
            code,
            server.wake_read_fd,
            server.config.client_io_timeout_ms,
        ) catch |err| switch (err) {
            error.BrokenPipe, error.ClientTimedOut, error.ShutdownRequested => {},
            else => std.log.err("blaze daemon: failed to write reply: {t}", .{err}),
        };
    }

    fn handleConnection(server: *ServerState, client_fd: c.fd_t, execute_fn: anytype) void {
        var keep_open = false;
        defer if (!keep_open) {
            _ = c.close(client_fd);
        };
        configureSocketFd(client_fd, true) catch return;
        _ = verifyPeerUid(client_fd, c.geteuid()) catch return;

        var arena = heap.ArenaAllocator.init(heap.page_allocator);
        defer arena.deinit();
        const a = arena.allocator();

        var prefix: [4]u8 = undefined;
        const head_read = readExactFdBounded(
            client_fd,
            &prefix,
            server.wake_read_fd,
            server.config.client_io_timeout_ms,
        ) catch return;
        if (head_read != .ok) return;
        const len = mem.readInt(u32, &prefix, .little);
        wire.validateRequestFrameLen(len) catch |err| {
            const code: S = if (err == error.EmptyRequest) "empty_request" else "request_too_large";
            const msg: S = if (err == error.EmptyRequest)
                "blaze daemon: empty request\n"
            else
                "blaze daemon: request exceeds 1 MiB limit\n";
            trySendReplyFd(server, client_fd, a, 1, "", msg, code);
            return;
        };
        const payload = a.alloc(u8, len) catch return;
        const body_read = readExactFdBounded(
            client_fd,
            payload,
            server.wake_read_fd,
            server.config.client_io_timeout_ms,
        ) catch return;
        if (body_read != .ok) return;

        const req = wire.decodeRequestPayload(a, payload) catch |err| {
            const code: S = switch (err) {
                error.VersionMismatch => "version_mismatch",
                error.UnsupportedCommand => "unsupported_command",
                else => "invalid_request",
            };
            const msg = std.fmt.allocPrint(a, "blaze daemon: {t}\n", .{err}) catch "blaze daemon: bad request\n";
            trySendReplyFd(server, client_fd, a, 1, "", msg, code);
            return;
        };
        if (req.op == .stop) {
            server.stopping = true;
            server.stop_reply_fd = client_fd;
            keep_open = true;
            return;
        }
        dispatchRequest(server, client_fd, a, req, execute_fn);
    }

    fn dispatchRequest(server: *ServerState, client_fd: c.fd_t, a: A, req: wire.Request, execute_fn: anytype) void {
        switch (req.op) {
            .status => {
                const info: wire.StatusInfo = .{
                    .version = wire.protocol_version,
                    .pid = @intCast(c.getpid()),
                    .socket = server.config.spec.path,
                    .compiler_id = server.config.compiler_id,
                    .uptime_secs = (nowNs() -| server.start_ns) / time.ns_per_s,
                    .idle_timeout_secs = server.config.idle_seconds,
                    .requests_served = server.requests_served,
                    .library_loaded = server.persistent.lib != null,
                };
                const encoded = json.Stringify.valueAlloc(a, info, .{}) catch return;
                trySendReplyFd(server, client_fd, a, 0, encoded, "", null);
            },
            .stop => unreachable,
            .run => runRequest(server, client_fd, a, req, execute_fn),
        }
    }

    fn runRequest(server: *ServerState, client_fd: c.fd_t, a: A, req: wire.Request, execute_fn: anytype) void {
        if (!eq(req.compiler_id, server.config.compiler_id)) {
            trySendReplyFd(
                server,
                client_fd,
                a,
                1,
                "",
                "blaze daemon: compiler version differs from running daemon\n",
                "compiler_mismatch",
            );
            return;
        }
        if (!eq(req.env_digest, server.config.env_digest)) {
            trySendReplyFd(
                server,
                client_fd,
                a,
                1,
                "",
                "blaze daemon: client environment differs from running daemon\n",
                "env_mismatch",
            );
            return;
        }
        if (req.cwd.len == 0 or !path.isAbsolute(req.cwd)) {
            trySendReplyFd(server, client_fd, a, 2, "", "blaze daemon: request requires an absolute cwd\n", "bad_cwd");
            return;
        }
        var changed_cwd = false;
        if (server.config.apply_chdir) {
            const cwd_z = a.dupeSentinel(u8, req.cwd, 0) catch return;
            if (c.chdir(cwd_z.ptr) != 0) {
                const msg = std.fmt.allocPrint(a, "blaze daemon: cannot enter directory '{s}'\n", .{req.cwd}) catch
                    "blaze daemon: invalid working directory\n";
                trySendReplyFd(server, client_fd, a, 2, "", msg, "bad_cwd");
                return;
            }
            changed_cwd = true;
        } else {
            const meta = (statPathNoFollow(a, req.cwd) catch null) orelse {
                trySendReplyFd(server, client_fd, a, 2, "", "blaze daemon: invalid working directory\n", "bad_cwd");
                return;
            };
            if (meta.kind != .directory) {
                trySendReplyFd(server, client_fd, a, 2, "", "blaze daemon: invalid working directory\n", "bad_cwd");
                return;
            }
        }

        var out_buf: wire.BoundedWriter = undefined;
        out_buf.init(a, wire.max_stream_bytes);
        var err_buf: wire.BoundedWriter = undefined;
        err_buf.init(a, wire.max_stream_bytes);
        const status = execute_fn(
            a,
            server.io,
            req.ci,
            req.cmd,
            req.args,
            &out_buf.writer,
            &err_buf.writer,
            server.persistent,
        ) catch |err| blk: {
            if (err == error.OutOfMemory or out_buf.oom or err_buf.oom) {
                server.stopping = true;
                break :blk @as(u8, 1);
            }
            if (!out_buf.overflow and !err_buf.overflow and err != error.Diagnosed) {
                err_buf.writer.print("blaze: {t}\n", .{err}) catch |w_err| switch (w_err) {
                    error.WriteFailed => {},
                };
            }
            break :blk @as(u8, 1);
        };
        // Restore cwd explicitly before sending the reply; retire the broker if restoration fails.
        if (changed_cwd and c.fchdir(server.orig_cwd_fd) != 0) {
            server.stopping = true;
        }
        server.requests_served += 1;
        if (out_buf.overflow or err_buf.overflow) {
            trySendReplyFd(
                server,
                client_fd,
                a,
                1,
                "",
                "blaze daemon: command output exceeded 64 MiB limit\n",
                "reply_too_large",
            );
            return;
        }
        trySendReplyFd(server, client_fd, a, status, out_buf.written(), err_buf.written(), null);
    }

    fn serveLoop(io: Io, config: ServeConfig, execute_fn: anytype) !void {
        var listener_closed = false;
        defer if (!listener_closed) {
            _ = c.close(config.listen_fd);
            removeOwnedSocket(heap.page_allocator, io, config.spec, config.bound_meta, config.lock_on_shutdown);
        };

        const orig_cwd_fd = c.open(".", .{ .ACCMODE = .RDONLY, .DIRECTORY = true, .CLOEXEC = true });
        if (orig_cwd_fd < 0) return error.OpenCwdFailed;
        defer _ = c.close(orig_cwd_fd);

        var wake_fds: [2]c.fd_t = .{ -1, -1 };
        var old_int: posix.Sigaction = undefined;
        var old_term: posix.Sigaction = undefined;
        if (config.install_signals) {
            wake_fds = try makeNonblockingPipe();
            stop_requested.store(false, .release);
            signal_wake_fd.store(wake_fds[1], .release);
            const act: posix.Sigaction = .{
                .handler = .{ .handler = onStopSignal },
                .mask = posix.sigemptyset(),
                .flags = 0,
            };
            posix.sigaction(.INT, &act, &old_int);
            posix.sigaction(.TERM, &act, &old_term);
        }
        defer if (config.install_signals) {
            posix.sigaction(.INT, &old_int, null);
            posix.sigaction(.TERM, &old_term, null);
            signal_wake_fd.store(-1, .release);
            _ = c.close(wake_fds[0]);
            _ = c.close(wake_fds[1]);
        };

        var persistent = try commands.Persistent.init(io);
        defer persistent.deinit();

        const start_ns = nowNs();
        var last_activity_ns = start_ns;
        const idle_ns: u64 = @as(u64, config.idle_seconds) * time.ns_per_s;
        var server: ServerState = .{
            .io = io,
            .config = config,
            .orig_cwd_fd = orig_cwd_fd,
            .wake_read_fd = wake_fds[0],
            .start_ns = start_ns,
            .persistent = &persistent,
        };

        // Loop ends on stop request, signal, idle timeout, or listener close.
        while (!server.stopping) {
            const client_fd = try pollAccept(config.listen_fd, wake_fds[0], idle_ns, last_activity_ns) orelse break;
            handleConnection(&server, client_fd, execute_fn);
            last_activity_ns = nowNs();
        }

        // Close listener and unlink owned socket under lock BEFORE acknowledging `.stop`,
        // so an immediate subsequent `start` never races with shutdown cleanup.
        _ = c.close(config.listen_fd);
        removeOwnedSocket(heap.page_allocator, io, config.spec, config.bound_meta, config.lock_on_shutdown);
        listener_closed = true;

        if (server.stop_reply_fd) |stop_fd| {
            defer _ = c.close(stop_fd);
            var ack_arena = heap.ArenaAllocator.init(heap.page_allocator);
            defer ack_arena.deinit();
            const ack_a = ack_arena.allocator();
            const msg = std.fmt.allocPrint(ack_a, "blaze daemon stopped (pid={d})\n", .{c.getpid()}) catch
                "blaze daemon stopped\n";
            trySendReplyFd(&server, stop_fd, ack_a, 0, msg, "", null);
        }
    }
} else struct {};

test "daemon route parses --daemon before and after command without consuming option values or args after --" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const empty_env: process.Environ = .{ .block = if (builtin.os.tag == .windows) .global else .{ .slice = &.{} } };

    const r1 = (try route(a, empty_env, &.{ "--daemon", "check", "--fresh", "." })).?;
    try t.expect(r1.explicit);
    try t.expectEqualStrings("check", r1.cmd);
    try t.expectEqual(2, r1.args.len);
    try t.expectEqualStrings("--fresh", r1.args[0]);

    const r2 = (try route(a, empty_env, &.{ "test", "--daemon", ".", "--", "--daemon", "--exact" })).?;
    try t.expect(r2.explicit);
    try t.expectEqualStrings("test", r2.cmd);
    try t.expectEqual(4, r2.args.len);
    try t.expectEqualStrings(".", r2.args[0]);
    try t.expectEqualStrings("--", r2.args[1]);
    try t.expectEqualStrings("--daemon", r2.args[2]);
    try t.expectEqualStrings("--exact", r2.args[3]);

    // `--daemon` as value to `-o` must stay an output filename, never activate forwarding.
    if (!envEnabled(empty_env)) {
        try t.expectEqual(@as(?Route, null), try route(a, empty_env, &.{ "build", "-o", "--daemon", "." }));
        try t.expectEqual(@as(?Route, null), try route(a, empty_env, &.{ "test", ".", "--", "--daemon" }));
        try t.expectEqual(@as(?Route, null), try route(a, empty_env, &.{ "check", "." }));
    }
    const r3 = (try route(a, empty_env, &.{ "--daemon", "build", "-o", "--daemon", "." })).?;
    try t.expect(r3.explicit);
    try t.expectEqual(3, r3.args.len);
    try t.expectEqualStrings("-o", r3.args[0]);
    try t.expectEqualStrings("--daemon", r3.args[1]);
    const r4 = (try route(a, empty_env, &.{ "test", "pkg", "--bin", "a", "--daemon", "--bin", "b" })).?;
    try t.expect(r4.explicit);
    try t.expectEqualStrings("test", r4.cmd);
    try t.expectEqualSlices(S, &.{ "pkg", "--bin", "a", "--bin", "b" }, r4.args);
    try t.expectEqual(@as(?Route, null), try route(a, empty_env, &.{ "--daemon", "daemon", "status" }));
    try t.expectEqual(@as(?Route, null), try route(a, empty_env, &.{ "run", "--daemon", "." }));
}

test "daemon socket path isolates by override, store, home, compiler identity and env digest" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const cid1 = try computeCompilerId(a, "/bin/blaze", 10, 20);
    const cid2 = try computeCompilerId(a, "/bin/blaze", 11, 20);
    try t.expect(!eq(cid1, cid2));

    const custom = try computeSocketSpec(a, "/tmp/custom.sock", "/w", "/h", null, cid1, "env1");
    try t.expectEqualStrings("/tmp/custom.sock", custom.path);
    try t.expect(!custom.private_dir);

    const s1 = try computeSocketSpec(a, null, "/w", "/home/a", null, cid1, "env1");
    const s2 = try computeSocketSpec(a, null, "/w", "/home/a", null, cid1, "env1");
    const s3 = try computeSocketSpec(a, null, "/w", "/home/a", null, cid2, "env1");
    const s4 = try computeSocketSpec(a, null, "/w", "/home/a", "/tmp/store", cid1, "env1");
    const s5 = try computeSocketSpec(a, null, "/w", "/home/a", null, cid1, "env2");
    try t.expect(s1.private_dir);
    try t.expectEqualStrings(s1.path, s2.path);
    try t.expect(!eq(s1.path, s3.path));
    try t.expect(!eq(s1.path, s4.path));
    try t.expect(!eq(s1.path, s5.path));
    try t.expect(mem.endsWith(u8, s1.path, ".sock"));
    const want_store_prefix = try path.join(a, &.{ "/tmp/store", "daemon" });
    try t.expect(mem.startsWith(u8, s4.path, want_store_prefix));
}

test "daemon stale cleanup preserves regular files and removes dead sockets safely" {
    if (!supported) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    // 1. A regular file at the socket path must NEVER be deleted by stale cleanup or stop.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "precious.txt", .data = "keep-me" });
    const reg_path = try path.join(a, &.{ dir, "precious.txt" });
    if (reg_path.len >= posix_ipc.sun_path_len) return error.SkipZigTest;
    const reg_spec: SocketSpec = .{ .path = reg_path, .private_dir = false };
    try t.expectError(error.NotASocket, posix_ipc.removeStaleSocketIfOwned(a, t.io, reg_spec));
    var out: Io.Writer.Allocating = .init(a);
    var err_w: Io.Writer.Allocating = .init(a);
    try t.expectEqual(@as(u8, 1), try posix_ipc.stopCommand(a, t.io, reg_spec, &out.writer, &err_w.writer));
    const kept = try tmp.dir.readFileAlloc(t.io, "precious.txt", a, .limited(64));
    try t.expectEqualStrings("keep-me", kept);

    // 2. A genuinely dead Unix socket IS removed cleanly once no `.alive` lock is held.
    const sock = try path.join(a, &.{ dir, "stale.sock" });
    if (sock.len >= posix_ipc.sun_path_len) return error.SkipZigTest;
    const sock_spec: SocketSpec = .{ .path = sock, .private_dir = true };
    const stale = try posix_ipc.bindListener(a, t.io, sock_spec);
    _ = c.close(stale.fd);
    try t.expectError(error.StaleSocket, posix_ipc.connectOnce(sock));
    try t.expect(try posix_ipc.removeStaleSocketIfOwned(a, t.io, sock_spec));
    try t.expectError(error.FileNotFound, Io.Dir.cwd().access(t.io, sock, .{}));
}

test "daemon verifies peer UID, enforces bounds, times out stalled clients, and exits on idle" {
    if (!supported) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const sock = try path.join(a, &.{ dir, "broker.sock" });
    if (sock.len >= posix_ipc.sun_path_len) return error.SkipZigTest;
    const spec: SocketSpec = .{ .path = sock, .private_dir = true };

    const bound = try posix_ipc.bindListener(a, t.io, spec);
    {
        const probe_client = (try posix_ipc.connectOnce(sock)).?;
        defer _ = c.close(probe_client);
        const probe_server = c.accept(bound.fd, null, null);
        try t.expect(probe_server >= 0);
        defer _ = c.close(probe_server);
        const my_uid = c.geteuid();
        const cred = try posix_ipc.verifyPeerUid(probe_server, my_uid);
        try t.expectEqual(my_uid, cred.uid);
        try t.expectError(error.PeerUidMismatch, posix_ipc.verifyPeerUid(probe_server, my_uid +% 1));
    }

    const Mock = struct {
        fn exec(
            _: A,
            _: Io,
            _: bool,
            cmd: S,
            args: []const S,
            out: *Io.Writer,
            err_w: *Io.Writer,
            _: ?*commands.Persistent,
        ) !u8 {
            try out.print("{s}:{d}\n", .{ cmd, args.len });
            if (args.len != 0 and eq(args[0], "--fail")) {
                try err_w.writeAll("simulated error\n");
                return 2;
            }
            return 0;
        }
    };
    const ServerArg = struct { io: Io, cfg: posix_ipc.ServeConfig };
    const server_thread = try Thread.spawn(.{}, struct {
        fn run(arg: ServerArg) void {
            posix_ipc.serveLoop(arg.io, arg.cfg, Mock.exec) catch |err| {
                std.debug.print("daemon test server error: {t}\n", .{err});
            };
        }
    }.run, .{ServerArg{
        .io = t.io,
        .cfg = .{
            .spec = spec,
            .listen_fd = bound.fd,
            .bound_meta = bound.meta,
            .idle_seconds = 1,
            .compiler_id = "cid-1",
            .env_digest = "env-1",
            .install_signals = false,
            .apply_chdir = false,
            .lock_on_shutdown = false,
            .client_io_timeout_ms = 200,
        },
    }});

    // Stalled client sending 1 byte and holding connection open must time out cleanly without wedging broker.
    const stalled_fd = (try posix_ipc.connectOnce(sock)).?;
    defer _ = c.close(stalled_fd);
    try posix_ipc.writeAllFdBounded(stalled_fd, &.{10}, -1, posix_ipc.client_send_timeout_ms);

    // Oversized request frame rejected cleanly without OOM or crash.
    {
        const huge_fd = (try posix_ipc.connectOnce(sock)).?;
        defer _ = c.close(huge_fd);
        var prefix: [4]u8 = undefined;
        mem.writeInt(u32, &prefix, wire.max_request_bytes + 1, .little);
        try posix_ipc.writeAllFdBounded(huge_fd, &prefix, -1, posix_ipc.client_send_timeout_ms);
        const rep = try posix_ipc.readReplyFdBounded(huge_fd, a, posix_ipc.client_control_timeout_ms);
        try t.expectEqual(@as(u8, 1), rep.header.status);
        try t.expectEqualStrings("request_too_large", rep.header.error_code.?);
    }

    // Version, compiler, and env mismatches return pre-execution rejections cleanly.
    {
        const ver_fd = (try posix_ipc.connectOnce(sock)).?;
        defer _ = c.close(ver_fd);
        const body = "{\"version\":99,\"op\":\"status\"}";
        var prefix: [4]u8 = undefined;
        mem.writeInt(u32, &prefix, body.len, .little);
        try posix_ipc.writeAllFdBounded(ver_fd, &prefix, -1, posix_ipc.client_send_timeout_ms);
        try posix_ipc.writeAllFdBounded(ver_fd, body, -1, posix_ipc.client_send_timeout_ms);
        const rep = try posix_ipc.readReplyFdBounded(ver_fd, a, posix_ipc.client_control_timeout_ms);
        try t.expectEqualStrings("version_mismatch", rep.header.error_code.?);
    }
    try tmp.dir.createDirPath(t.io, "wt-a");
    const wt_a = try tmp.dir.realPathFileAlloc(t.io, "wt-a", a);
    {
        const cmp_fd = (try posix_ipc.connectOnce(sock)).?;
        defer _ = c.close(cmp_fd);
        const rep = try posix_ipc.exchange(a, cmp_fd, .{
            .version = wire.protocol_version,
            .op = .run,
            .cmd = "check",
            .cwd = wt_a,
            .compiler_id = "other-cid",
            .env_digest = "env-1",
        });
        try t.expectEqualStrings("compiler_mismatch", rep.header.error_code.?);
    }
    {
        const env_fd = (try posix_ipc.connectOnce(sock)).?;
        defer _ = c.close(env_fd);
        const rep = try posix_ipc.exchange(a, env_fd, .{
            .version = wire.protocol_version,
            .op = .run,
            .cmd = "check",
            .cwd = wt_a,
            .compiler_id = "cid-1",
            .env_digest = "other-env",
        });
        try t.expectEqualStrings("env_mismatch", rep.header.error_code.?);
    }

    // Valid requests and bad cwd.
    {
        const fd_a = (try posix_ipc.connectOnce(sock)).?;
        defer _ = c.close(fd_a);
        const rep_a = try posix_ipc.exchange(a, fd_a, .{
            .version = wire.protocol_version,
            .op = .run,
            .cmd = "check",
            .cwd = wt_a,
            .args = &.{"."},
            .compiler_id = "cid-1",
            .env_digest = "env-1",
        });
        try t.expectEqual(@as(u8, 0), rep_a.header.status);
        try t.expectEqualStrings("check:1\n", rep_a.stdout);
    }
    {
        const fd_missing = (try posix_ipc.connectOnce(sock)).?;
        defer _ = c.close(fd_missing);
        const rep_m = try posix_ipc.exchange(a, fd_missing, .{
            .version = wire.protocol_version,
            .op = .run,
            .cmd = "check",
            .cwd = try path.join(a, &.{ dir, "does-not-exist" }),
            .args = &.{"."},
            .compiler_id = "cid-1",
            .env_digest = "env-1",
        });
        try t.expectEqual(@as(u8, 2), rep_m.header.status);
        try t.expectEqualStrings("bad_cwd", rep_m.header.error_code.?);
    }

    const status_info = (try posix_ipc.queryStatus(a, sock)).?;
    try t.expectEqual(@as(u64, 1), status_info.requests_served);
    try t.expectEqual(@as(u32, 1), status_info.idle_timeout_secs);
    try t.expectEqualStrings("cid-1", status_info.compiler_id);

    // Wait for 1-second idle timeout to cleanly exit and remove owned socket.
    server_thread.join();
    try t.expectError(error.FileNotFound, Io.Dir.cwd().access(t.io, sock, .{}));
}

test "daemon serializes concurrent multi-worktree clients and removes socket before stop ack" {
    if (!supported) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const sock = try path.join(a, &.{ dir, "multi.sock" });
    if (sock.len >= posix_ipc.sun_path_len) return error.SkipZigTest;
    const spec: SocketSpec = .{ .path = sock, .private_dir = true };

    const bound = try posix_ipc.bindListener(a, t.io, spec);
    var dirs: [4]S = undefined;
    for (0..4) |i| {
        const sub = try std.fmt.allocPrint(a, "wt-{d}", .{i});
        try tmp.dir.createDirPath(t.io, sub);
        dirs[i] = try tmp.dir.realPathFileAlloc(t.io, sub, a);
    }

    const Mock = struct {
        fn exec(
            _: A,
            _: Io,
            _: bool,
            cmd: S,
            args: []const S,
            out: *Io.Writer,
            _: *Io.Writer,
            _: ?*commands.Persistent,
        ) !u8 {
            try out.print("{s}|{s}\n", .{ cmd, if (args.len != 0) args[0] else "" });
            return 0;
        }
    };
    const ServerArg = struct { io: Io, cfg: posix_ipc.ServeConfig };
    const server_thread = try Thread.spawn(.{}, struct {
        fn run(arg: ServerArg) void {
            posix_ipc.serveLoop(arg.io, arg.cfg, Mock.exec) catch |err| {
                std.debug.print("daemon concurrent test server error: {t}\n", .{err});
            };
        }
    }.run, .{ServerArg{
        .io = t.io,
        .cfg = .{
            .spec = spec,
            .listen_fd = bound.fd,
            .bound_meta = bound.meta,
            .idle_seconds = 30,
            .compiler_id = "cid-m",
            .env_digest = "env-m",
            .install_signals = false,
            .apply_chdir = false,
            .lock_on_shutdown = false,
        },
    }});

    const ClientArg = struct {
        sock: S,
        cwd: S,
        cmd: S,
        tag: S,
        ok: *atomic.Value(bool),
    };
    var oks: [4]atomic.Value(bool) = .{ .init(false), .init(false), .init(false), .init(false) };
    const cmds = [_]S{ "check", "test", "build", "world" };
    var threads: [4]Thread = undefined;
    for (0..4) |i| {
        const tag = try std.fmt.allocPrint(a, "arg-{d}", .{i});
        threads[i] = try Thread.spawn(.{}, struct {
            fn run(arg: ClientArg) void {
                var local = heap.ArenaAllocator.init(heap.page_allocator);
                defer local.deinit();
                const la = local.allocator();
                const fd = (posix_ipc.connectOnce(arg.sock) catch return) orelse return;
                defer _ = c.close(fd);
                const rep = posix_ipc.exchange(la, fd, .{
                    .version = wire.protocol_version,
                    .op = .run,
                    .cmd = arg.cmd,
                    .cwd = arg.cwd,
                    .args = &.{arg.tag},
                    .compiler_id = "cid-m",
                    .env_digest = "env-m",
                }) catch return;
                const want = std.fmt.allocPrint(la, "{s}|{s}\n", .{ arg.cmd, arg.tag }) catch return;
                if (rep.header.status == 0 and eq(rep.stdout, want)) arg.ok.store(true, .release);
            }
        }.run, .{ClientArg{
            .sock = sock,
            .cwd = dirs[i],
            .cmd = cmds[i],
            .tag = tag,
            .ok = &oks[i],
        }});
    }
    for (&threads) |th| th.join();
    for (&oks) |*ok| try t.expect(ok.load(.acquire));

    const status_info = (try posix_ipc.queryStatus(a, sock)).?;
    try t.expectEqual(@as(u64, 4), status_info.requests_served);
    try t.expectEqual(@as(u32, @intCast(c.getpid())), status_info.pid);

    var out: Io.Writer.Allocating = .init(a);
    var err_w: Io.Writer.Allocating = .init(a);
    try t.expectEqual(@as(u8, 0), try posix_ipc.stopCommand(a, t.io, spec, &out.writer, &err_w.writer));
    try t.expect(mem.find(u8, out.written(), "stopped") != null);
    // Socket must already be removed before stop returns.
    try t.expectError(error.FileNotFound, Io.Dir.cwd().access(t.io, sock, .{}));
    server_thread.join();
}

test "daemon forward preserves at-most-once semantics on post-dispatch disconnect" {
    if (!supported) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const sock = try path.join(a, &.{ dir, "drop.sock" });
    if (sock.len >= posix_ipc.sun_path_len) return error.SkipZigTest;
    const spec: SocketSpec = .{ .path = sock, .private_dir = true };

    const bound = try posix_ipc.bindListener(a, t.io, spec);
    defer {
        _ = c.close(bound.fd);
        posix_ipc.removeOwnedSocket(a, t.io, spec, bound.meta, false);
    }

    // Drop server reads the full request frame and disconnects without replying.
    const drop_thread = try Thread.spawn(.{}, struct {
        fn run(listen_fd: c.fd_t) void {
            const cfd = c.accept(listen_fd, null, null);
            if (cfd < 0) return;
            defer _ = c.close(cfd);
            var prefix: [4]u8 = undefined;
            const head = posix_ipc.readExactFdBounded(cfd, &prefix, -1, posix_ipc.client_control_timeout_ms) catch
                return;
            if (head != .ok) return;
            const len = mem.readInt(u32, &prefix, .little);
            if (len > wire.max_request_bytes) return;
            const buf = heap.page_allocator.alloc(u8, len) catch return;
            defer heap.page_allocator.free(buf);
            _ = posix_ipc.readExactFdBounded(cfd, buf, -1, posix_ipc.client_control_timeout_ms) catch return;
        }
    }.run, .{bound.fd});

    var env_map = try os_fast.environment(a);
    defer env_map.deinit();
    try env_map.put("BLAZE_DAEMON_SOCKET", sock);
    const block = try env_map.createPosixBlock(a, .{});
    const test_env: process.Environ = .{ .block = block };

    var out: Io.Writer.Allocating = .init(a);
    var err_w: Io.Writer.Allocating = .init(a);
    const rc = try tryForward(a, t.io, test_env, "check", &.{"."}, false, true, &out.writer, &err_w.writer);
    drop_thread.join();

    // Must NOT return null (local fallback); must return exit status 1 and report lost connection.
    try t.expectEqual(@as(?u8, 1), rc);
    try t.expect(mem.find(u8, err_w.written(), "daemon connection lost during execution") != null);
}

test "daemon client times out cleanly against an unresponsive listener" {
    if (!supported) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const sock = try path.join(a, &.{ dir, "silent.sock" });
    if (sock.len >= posix_ipc.sun_path_len) return error.SkipZigTest;
    const spec: SocketSpec = .{ .path = sock, .private_dir = true };

    const bound = try posix_ipc.bindListener(a, t.io, spec);
    defer {
        _ = c.close(bound.fd);
        posix_ipc.removeOwnedSocket(a, t.io, spec, bound.meta, false);
    }

    {
        const client_fd = (try posix_ipc.connectOnce(sock)).?;
        defer _ = c.close(client_fd);
        // Listener never calls accept/reply; bounded client exchange must time out instead of hanging.
        try t.expectError(
            error.ClientTimedOut,
            posix_ipc.exchangeBounded(a, client_fd, .{ .version = wire.protocol_version, .op = .status }, 150),
        );
    }
    // Drain the closed first connection from the kernel backlog.
    const drained = c.accept(bound.fd, null, null);
    if (drained >= 0) _ = c.close(drained);

    // Slow-drip peer sending 1 byte every 40ms must still hit the 150ms absolute deadline.
    const drip_thread = try Thread.spawn(.{}, struct {
        fn run(listen_fd: c.fd_t, io: Io) void {
            const cfd = c.accept(listen_fd, null, null);
            if (cfd < 0) return;
            defer _ = c.close(cfd);
            var hdr: [4]u8 = undefined;
            mem.writeInt(u32, &hdr, 50, .little);
            posix_ipc.writeAllFdBounded(cfd, &hdr, -1, 500) catch return;
            for (0..10) |_| {
                io.sleep(.fromMilliseconds(40), .awake) catch return;
                posix_ipc.writeAllFdBounded(cfd, "x", -1, 500) catch return;
            }
        }
    }.run, .{ bound.fd, t.io });
    const drip_fd = (try posix_ipc.connectOnce(sock)).?;
    defer _ = c.close(drip_fd);
    const drip_res = posix_ipc.readReplyFdBounded(drip_fd, a, 150);
    drip_thread.join();
    try t.expectError(error.ClientTimedOut, drip_res);
}
