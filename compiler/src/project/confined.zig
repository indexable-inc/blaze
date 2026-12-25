//! Runs a built program with the supplied arguments and grants.
//! It reads the system's libraries and its package, writes there and in a temporary folder of its own, starts no other
//! program or process and reaches no other process. `May` says what else it is given. What a test starts has the same
//! confinement.
//! On Windows it reaches no address of this machine, also with `net`.
const std = @import("std");
const Env = @import("../rust/package/model.zig").Env;
const builtin = @import("builtin");
const linux = std.os.linux;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const now = @import("../accel/platform.zig").now;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const process = std.process;
const time = std.time;

/// Asked before a build whose result could not run.
pub fn supported() error{ GapConfinedRunner, GapLandlock }!void {
    switch (builtin.os.tag) {
        .macos => {},
        .linux => {
            if (!rules.supported()) return error.GapLandlock;
        },
        // Each version that Rust's std runs on has containers.
        .windows => {},
        else => return error.GapConfinedRunner,
    }
}

/// What a program is given beside itself and the system's libraries. A folder may also be a file.
pub const May = struct {
    sample_report: ?*S = null,
    /// Null for a file alone: what lies beside it, perhaps a whole home directory, is not its own.
    package: ?S,
    /// No terminal grant.
    isolated: bool = false,
    /// A writable grant cannot contain this directory or lie inside it.
    protected: ?S = null,
    /// Null inherits stdin. A supplied snapshot, even empty, ends with EOF.
    input: ?S = null,
    /// An already open stream. The caller keeps ownership until the child exits.
    input_file: ?Io.File = null,
    output: ?Io.File = null,
    errors: ?Io.File = null,
    /// Others' packages are only read, so that the next run finds them as they were fetched.
    keep: bool = false,
    read: []const S = &.{},
    write: []const S = &.{},
    /// Addresses of the internet and of this machine, never a socket that is a file.
    net: bool = false,
    /// To play sound, and no microphone. macOS judges such a program by its own rights, not by those of the terminal.
    audio: bool = false,
    /// The variables of this process that the program also has. Null: all of them, or none when isolated. Unless it has
    /// all, it cannot read them from this process either.
    env: ?[]const S = null,
    /// For a test: the package's programs. It may start these and itself, is told where they are, and starts in its
    /// package, all as with Cargo.
    test_of: ?[]const S = null,
    /// The folder in which `passed.zig` talks with a harness.
    told: ?S = null,
    /// What a test hears of a write that is refused.
    refusal: ?Refusal = null,
    /// What the manifest of its package says about it, as Cargo gives it to each program that it starts.
    variables: []const Env = &.{},
    /// What it prints goes nowhere.
    quiet: bool = false,
    deadline: ?*Deadline = null,
};

/// `root` is the workspace, and `before` and `after` stand around a name in it in what the manifest would say.
pub const Refusal = struct { root: S, before: S, after: S };

/// Ends a program that may never end by itself, such as one whose code was changed on purpose. By `accel/platform.zig`'s
/// clock, so `passed` says that this machine was too slow or the program too long, and never that the program is wrong.
pub const Deadline = struct {
    end_ns: u64,
    /// Of processor time, for each process by itself. The system ends whatever the program started and left running,
    /// also when nobody waits for it any more.
    cpu_s: u32,
    passed: bool = false,

    fn wait(d: *Deadline, io: Io, pid: std.c.pid_t) !u8 {
        var status: c_int = 0;
        // Ends with the program: it is killed once, and then the wait blocks.
        while (true) {
            const result = std.c.waitpid(pid, &status, if (d.passed) 0 else std.posix.W.NOHANG);
            if (result < 0) {
                if (std.posix.errno(result) == .INTR) continue;
                return error.ConfinedWait;
            }
            if (result == pid) return switch (Io.Threaded.statusToTerm(@bitCast(status))) {
                .exited => |code| code,
                .signal => |sig| {
                    if (sig == .XCPU) d.passed = true;
                    return ended(@intCast(@backingInt(sig)));
                },
                .stopped, .unknown => error.AbnormalTermination,
            };
            const left_ns = d.end_ns -| now();
            if (left_ns == 0) {
                try std.posix.kill(pid, .KILL);
                d.passed = true;
            } else try io.sleep(.fromNanoseconds(@intCast(@min(left_ns, 5 * time.ns_per_ms))), .awake);
        }
    }
};

fn containsPath(parent: S, path: S, insensitive: bool) bool {
    if (parent.len > path.len) return false;
    if (parent.len != path.len and parent.len != 1 and path[parent.len] != '/') return false;
    return if (insensitive) std.ascii.startsWithIgnoreCase(path, parent) else mem.startsWith(u8, path, parent);
}

pub fn checkWrite(protected: S, path: S, insensitive: bool) !void {
    if (containsPath(protected, path, insensitive) or containsPath(path, protected, insensitive)) {
        return error.ProtectedGrant;
    }
}

test "rust.check confined write grants respect protected directory boundaries" {
    const t = std.testing;
    const root = "/Users/name/.blaze";
    for ([_]S{ "/", "/Users/name", root, "/Users/name/.blaze/config.bl" }) |path|
        try t.expectError(error.ProtectedGrant, checkWrite(root, path, false));
    try t.expectError(error.ProtectedGrant, checkWrite(root, "/users/name/.BLAZE/config.bl", true));
    try checkWrite(root, "/Users/name/.blaze-sibling", true);
    try checkWrite(root, "/Users/name/.bla", false);
}

fn prepareEnvironment(env: *process.Environ.Map, given: ?[]const S, temp: S) !void {
    if (given) |names| {
        var few: process.Environ.Map = .init(env.allocator);
        errdefer few.deinit();
        for ([_][]const S{ needed, names }) |list| {
            for (list) |name| if (env.get(name)) |value| try few.put(name, value);
        }
        env.deinit();
        env.* = few;
    }
    for (temps) |name| try env.put(name, temp);
}

/// What a process needs of the system itself, whatever it was given. Windows finds the libraries for sockets by the
/// first, and starts no program in an app container (error 203) without the second, from which it makes the container's
/// own.
const needed: []const S = if (builtin.os.tag == .windows) &.{ "SystemRoot", "LOCALAPPDATA" } else &.{};
/// What names the folder for temporary files.
pub const temps: []const S = if (builtin.os.tag == .windows) &.{ "TMP", "TEMP" } else &.{"TMPDIR"};

test "rust.check confined programs get the variables that they were given and a private scratch" {
    const t = std.testing;
    var env: process.Environ.Map = .init(t.allocator);
    defer env.deinit();
    try env.put("HOST_ONLY", "parent");
    try env.put(temps[0], "/parent");
    try env.put("GIVEN", "yes");
    try prepareEnvironment(&env, null, "/local");
    try t.expectEqualStrings("parent", env.get("HOST_ONLY").?);
    // One that is not there and the folder for temporary files change nothing.
    try prepareEnvironment(&env, &.{ "GIVEN", "ABSENT", temps[0] }, "/private");
    try t.expectEqual(temps.len + 1, env.count());
    try t.expectEqualStrings("yes", env.get("GIVEN").?);
    for (temps) |name| try t.expectEqualStrings("/private", env.get(name).?);
    try prepareEnvironment(&env, &.{}, "/private");
    try t.expectEqual(temps.len, env.count());
    for (temps) |name| try t.expectEqualStrings("/private", env.get(name).?);
}

/// getcwd needs a readable directory on macOS. Mirror only explicit descendants of
/// the caller's directory. All paths are canonical, so no relative suffix contains "..".
fn isolatedCwd(a: A, io: Io, temp: S, caller: S, reads: []const S, writes: []const S) !S {
    var targets: std.StringArrayHashMapUnmanaged(S) = .empty;
    for ([_][]const S{ reads, writes }) |paths| {
        for (paths) |path| {
            if (containsPath(path, caller, false)) return caller;
            if (containsPath(caller, path, false)) {
                const suffix = mem.trimStart(u8, path[caller.len..], "/");
                try targets.put(a, suffix, path);
            }
        }
    }
    const home = try fs.path.join(a, &.{ temp, "cwd" });
    try Io.Dir.createDirAbsolute(io, home, .fromMode(0o700));
    const dir = try Io.Dir.openDirAbsolute(io, home, .{ .follow_symlinks = false });
    defer dir.close(io);
    // Create all parents before any links, so no link can redirect a later mkdir.
    var roots: ArrayList(S) = .empty;
    next: for (targets.keys()) |name| {
        var parent = fs.path.dirname(name);
        while (parent) |p| : (parent = fs.path.dirname(p)) {
            if (targets.contains(p)) continue :next;
        }
        if (fs.path.dirname(name)) |p| try dir.createDirPath(io, p);
        try roots.append(a, name);
    }
    for (roots.items) |name| try dir.symLink(io, targets.get(name).?, name, .{});
    return home;
}

test "rust.check confined isolated cwd mirrors grants without their parents or siblings" {
    if (builtin.os.tag != .linux and builtin.os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "work/src");
    try tmp.dir.createDirPath(t.io, "work/data");
    try tmp.dir.createDirPath(t.io, "scratch");
    for ([_]S{ "work/src/lib.rs", "work/data/sample", "work/data/hidden", "work/private", "external" }) |name|
        try tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = name });
    const caller = try tmp.dir.realPathFileAlloc(t.io, "work", a);
    const temp = try tmp.dir.realPathFileAlloc(t.io, "scratch", a);
    const src = try tmp.dir.realPathFileAlloc(t.io, "work/src", a);
    const file = try tmp.dir.realPathFileAlloc(t.io, "work/src/lib.rs", a);
    const sample = try tmp.dir.realPathFileAlloc(t.io, "work/data/sample", a);
    const external = try tmp.dir.realPathFileAlloc(t.io, "external", a);
    try t.expectEqualStrings(caller, try isolatedCwd(a, t.io, temp, caller, &.{caller}, &.{}));
    const home = try isolatedCwd(a, t.io, temp, caller, &.{ file, sample, external }, &.{ src, sample });
    const dir = try Io.Dir.openDirAbsolute(t.io, home, .{});
    defer dir.close(t.io);
    try t.expectEqualStrings(file, try dir.realPathFileAlloc(t.io, "src/lib.rs", a));
    try t.expectEqualStrings(sample, try dir.realPathFileAlloc(t.io, "data/sample", a));
    for ([_]S{ "data/hidden", "private", "external" }) |name|
        try t.expectError(error.FileNotFound, dir.access(t.io, name, .{}));
}

/// The program's status, or as in a shell 128 and the signal that ended it.
pub fn run(a: A, io: Io, may: May, file: S, args: []const S) !u8 {
    if (may.input_file != null and (may.input != null or builtin.os.tag == .windows)) return error.InvalidHostGrant;
    const p = try prepare(a, io, may, file);
    defer cleanup(io, p.temp);
    return switch (builtin.os.tag) {
        .macos => apple(a, io, p.whole, p.home, p.real, args, &p.env),
        .linux => landlock(a, io, p.whole, p.home, p.real, args, &p.env),
        .windows => boxed(a, io, p.whole, p.temp, p.home, p.real, args, &p.env),
        else => error.GapConfinedRunner,
    };
}

pub const Host = struct {
    temp: S,
    child: if (builtin.os.tag == .macos) process.Child else Started,

    pub fn wait(self: *Host, io: Io) !u8 {
        defer cleanup(io, self.temp);
        if (builtin.os.tag == .linux) return self.child.wait();
        if (builtin.os.tag == .macos) {
            defer self.child.kill(io);
            return waitApple(&self.child, io);
        }
        return error.GapLiveHost;
    }
};

/// Keep a alive through wait. The caller closes both child pipe ends after launch.
pub fn startHost(a: A, io: Io, may: May, file: S, input: Io.File, output: Io.File) !Host {
    if (builtin.os.tag != .linux and builtin.os.tag != .macos) return error.GapLiveHost;
    if (builtin.os.tag == .linux and !rules.scopes()) return error.GapLandlock;
    if (input.handle <= 2 or output.handle <= 2) return error.ClosedStandardStream;
    if (may.test_of != null or may.told != null or may.input_file != null or may.input != null or may.output != null) {
        return error.InvalidHostGrant;
    }
    var session = may;
    session.isolated = true;
    session.output = output;
    const p = try prepare(a, io, session, file);
    errdefer cleanup(io, p.temp);
    const args: []const S = &.{"__host"};
    return .{ .temp = p.temp, .child = if (builtin.os.tag == .macos)
        try spawnApple(a, io, p.whole, p.home, p.real, args, &p.env, input.handle, true)
    else
        try spawnLinux(a, io, p.whole, p.home, p.real, args, &p.env, input.handle, true) };
}

const sandbox = @import("../fast/os_fast.zig");
const host_probe = 0x424c5a45;

/// Refuse a direct invocation. The marker is installed only with the host profile.
pub fn verifyHost() !void {
    if (builtin.os.tag == .linux) {
        if (linux.errno(linux.prctl(host_probe, 0, 0, 0, 0)) != .NOMSG) return error.UnconfinedHost;
    } else if (builtin.os.tag == .macos) {
        const global_name = 2;
        const flags: c_int = global_name | sandbox.SANDBOX_CHECK_NO_REPORT;
        const pid = std.c.getpid();
        if (sandbox.sandbox_check(pid, "mach-lookup", flags, "blaze.live.host".ptr) != 0 or
            sandbox.sandbox_check(pid, "mach-lookup", flags, "blaze.live.none".ptr) <= 0) return error.UnconfinedHost;
    } else return error.GapLiveHost;
}

const Prepared = struct {
    whole: May,
    temp: S,
    home: ?S,
    real: S,
    env: process.Environ.Map,
};

fn cleanup(io: Io, temp: S) void {
    Io.Dir.cwd().deleteTree(io, temp) catch |err| std.debug.print("not removed: {s}: {t}\n", .{ temp, err });
}

fn prepare(a: A, io: Io, may: May, file: S) !Prepared {
    // Nobody has tried on Windows what an isolated program can still reach there.
    if (builtin.os.tag == .windows and may.isolated) return error.GapConfinedRunner;
    // Nor how a container there gets to play without the right to record.
    if (builtin.os.tag == .windows and may.audio) return error.GapAudioGrant;
    const cwd = Io.Dir.cwd();
    const real = try cwd.realPathFileAlloc(io, file, a);
    var env = try environment(a);
    const temp = try scratch(a, io, &env);
    errdefer cleanup(io, temp);
    // An isolated program has none unless it was given some.
    const variables = may.env orelse if (may.isolated) @as([]const S, &.{}) else null;
    try prepareEnvironment(&env, variables, temp);
    for (may.variables) |v| try env.put(v.name, v.value);
    if (may.test_of != null) try @import("test_folders.zig").prepare(a, io, &env, temp);
    if (may.told) |f| try env.put(@import("passed.zig").variable, try cwd.realPathFileAlloc(io, f, a));
    var reads: ArrayList(S) = .empty;
    var writes: ArrayList(S) = .empty;
    for (may.read) |p| try reads.append(a, try cwd.realPathFileAlloc(io, p, a));
    const protected = if (may.isolated and may.write.len != 0 and may.protected != null)
        try cwd.realPathFileAlloc(io, may.protected.?, a)
    else
        null;
    for (may.write) |p| {
        const path = try cwd.realPathFileAlloc(io, p, a);
        if (protected) |root| try checkWrite(root, path, builtin.os.tag == .macos);
        try writes.append(a, path);
    }
    const isolated_home = if (builtin.os.tag != .windows and may.isolated)
        try isolatedCwd(a, io, temp, try cwd.realPathFileAlloc(io, ".", a), reads.items, writes.items)
    else
        null;
    try writes.append(a, temp);
    if (may.told) |f| try writes.append(a, try cwd.realPathFileAlloc(io, f, a));
    if (may.package) |p| try (if (may.keep) &reads else &writes).append(a, try cwd.realPathFileAlloc(io, p, a));
    if (may.refusal) |r| {
        if (may.told) |f| {
            const own = "in its own temporary, home, cache, data, config and state folders, which its variables name";
            const list = try mem.concat(
                a,
                S,
                &.{
                    &.{
                        r.root,
                        if (may.package == null or may.keep) own else own ++ ", and in its package",
                        r.before,
                        r.after,
                    },
                    writes.items,
                },
            );
            try cwd.writeFile(io, .{
                .sub_path = try fs.path.join(a, &.{ f, "writes" }),
                .data = try mem.join(a, "\x00", list),
            });
        }
    }
    const starts = if (may.test_of) |given| try programPaths(a, io, &env, given) else null;
    const whole: May = .{
        .sample_report = may.sample_report,
        .package = null,
        .isolated = may.isolated,
        .input = may.input,
        .input_file = may.input_file,
        .output = may.output,
        .errors = may.errors,
        .read = reads.items,
        .write = writes.items,
        .net = may.net,
        .audio = may.audio,
        .env = variables,
        .test_of = starts,
        .quiet = may.quiet,
        .deadline = may.deadline,
    };
    const home: ?S = if (starts != null and may.package != null)
        try cwd.realPathFileAlloc(io, may.package.?, a)
    else
        isolated_home;
    return .{ .whole = whole, .temp = temp, .home = home, .real = real, .env = env };
}

fn programName(file: S) S {
    const name = fs.path.basename(file);
    return if (builtin.os.tag == .windows) mem.cutSuffix(u8, name, ".exe") orelse name else name;
}

/// The harness and the pass key must see the same CARGO_BIN_EXE_* values.
pub fn programPaths(a: A, io: Io, env: *process.Environ.Map, given: []const S) ![]const S {
    // Only the build can vouch for a package executable.
    var inherited: ArrayList(S) = .empty;
    var it = env.iterator();
    while (it.next()) |entry| {
        if (mem.startsWith(u8, entry.key_ptr.*, @import("../rust/package/units.zig").program_env)) {
            try inherited.append(a, entry.key_ptr.*);
        }
    }
    for (inherited.items) |key| _ = env.swapRemove(key);
    const starts = try a.alloc(S, given.len);
    for (given, starts) |p, *to| {
        to.* = try Io.Dir.cwd().realPathFileAlloc(io, p, a);
        try env.put(
            try mem.concat(a, u8, &.{ @import("../rust/package/units.zig").program_env, programName(p) }),
            to.*,
        );
    }
    return starts;
}

/// The status of a program that Windows ended is a number that no `u8` holds.
fn boxed(a: A, io: Io, may: May, temp: S, home: ?S, real: S, args: []const S, env: *const process.Environ.Map) !u8 {
    // A file ends where its bytes do, whether or not the program reads them.
    const input: ?Io.File = if (may.input) |bytes| given: {
        const path = try fs.path.join(a, &.{ temp, "stdin" });
        try Io.Dir.cwd().writeFile(io, .{ .sub_path = path, .data = bytes });
        break :given try Io.Dir.cwd().openFile(io, path, .{});
    } else null;
    defer if (input) |f| f.close(io);
    const code = try @import("../rust/host/windows_box.zig").run(a, io, .{
        .program = real,
        .args = args,
        .cwd = home,
        .env = env,
        .read = may.read,
        .write = may.write,
        .net = may.net,
        .starts = may.test_of,
        .quiet = may.quiet,
        .streams = .{
            if (input) |f| f.handle else null,      if (may.output) |f| f.handle else null,
            if (may.errors) |f| f.handle else null,
        },
    });
    if (math.cast(u8, code)) |status| return status;
    std.debug.print("blaze: the program ended with 0x{x}{s}\n", .{ code, switch (code) {
        0xC0000005 => ", an access of memory that is not its own",
        0xC00000FD => ", an overflow of its stack",
        0xC0000409 => ", an abort",
        0xC000013A => ", Ctrl-C",
        0xC0000135, 0xC0000139 => ", a library or function that this Windows lacks",
        else => "",
    } });
    return 255;
}

pub const environment = sandbox.environment;

/// A new folder that only this user can open.
pub fn scratch(a: A, io: Io, env: *const process.Environ.Map) !S {
    const base = if (builtin.os.tag == .windows)
        env.get("TEMP") orelse return error.MissingTemp
    else
        env.get("TMPDIR") orelse "/tmp";
    var random: [8]u8 = undefined;
    io.random(&random);
    const made = try fmt.allocPrint(a, "{s}" ++ fs.path.sep_str ++ "blaze-run-{s}", .{
        mem.trimEnd(u8, base, fs.path.sep_str),
        &fmt.bytesToHex(random, .lower),
    });
    try Io.Dir.cwd().createDir(io, made, if (builtin.os.tag == .windows) .default_dir else .fromMode(0o700));
    return Io.Dir.cwd().realPathFileAlloc(io, made, a);
}

fn ended(signal: u32) error{UnknownSignal}!u8 {
    return math.cast(u8, 128 + signal) orelse error.UnknownSignal;
}

const isolated_profile =
    \\(version 1)
    \\(deny default)
    \\(allow process-exec (literal (param "PROGRAM")))
    \\(allow file-read-metadata)
    \\(allow file-read* (literal "/") (literal (param "PROGRAM")) (subpath (param "PACKAGE"))
    \\    (subpath "/usr/lib") (subpath "/usr/share") (subpath "/System/Library")
    \\    (literal "/dev/null") (literal "/dev/zero") (literal "/dev/random") (literal "/dev/urandom"))
    \\(allow file-write* (subpath (param "PACKAGE")) (literal "/dev/null"))
    \\(allow sysctl-read)
    \\(allow signal (target self))
;
/// Without both rules, sysctl shows the arguments and the environment of each process of this person. `deny default`
/// does not cover that: either right is enough for it.
const no_environments =
    "\n(deny process-info-pidinfo)\n(allow process-info-pidinfo (target self))\n(deny sysctl-read (sysctl-name-prefix \"kern.procargs\"))";
/// After every rule that allows writing. The system then leaves both bits out of a mode, and says nothing: a program
/// that others run with this person's rights is no change of a file.
const no_foreign_rights = "\n(deny file-write-setugid)";
/// The service with the devices, which also gives the program the memory for its samples, and the one that knows which
/// audio units there are. A program that records gets silence, because no rule names `device-microphone`.
const sound =
    "\n(allow mach-lookup (global-name \"com.apple.audio.audiohald\") (global-name \"com.apple.audio.AudioComponentRegistrar\"))";
const profile = isolated_profile ++
    "\n(allow file-read* (subpath \"/dev\"))\n(allow file-write* (literal \"/dev/tty\"))";

pub const Limit = enum { slow, loud };
/// `end` is how the program ended, or the limit that ended it. The text is what it said until then.
pub const Said = struct { end: union(enum) { term: process.Child.Term, limit: Limit }, stdout: []u8, stderr: []u8 };

/// When a program counts as one that hangs. It goes by what the program did and not by the clock, so that a Mac with
/// much other work ends no sound one. All in nanoseconds of processor time but for the ticks.
const Patience = struct {
    /// Seconds between two looks at a silent program.
    const tick = 5;
    /// So much work without a word.
    const silent = 20 * time.ns_per_s;
    /// So much work at all.
    const whole = 300 * time.ns_per_s;
    /// Less than this in a tick is no work: a thread that wakes up to look at a clock.
    const some = 5 * time.ns_per_ms;
    /// So many ticks in a row without work or a word.
    const still = 12;

    spoke: u64 = 0,
    last: u64 = 0,
    idle: u32 = 0,

    fn ends(p: *Patience, spent: u64, said: bool) bool {
        p.idle = if (said or spent -| p.last >= some) 0 else p.idle + 1;
        p.last = spent;
        if (said) p.spoke = spent;
        return p.idle >= still or spent -| p.spoke >= silent or spent >= whole;
    }
};

/// Of all threads of a child, in nanoseconds.
fn processorTime(pid: std.c.pid_t) ?u64 {
    const counters = sandbox.counters;
    var out: counters.Usage = undefined;
    if (counters.proc_pid_rusage(pid, 4, &out) != 0) return null;
    var base: std.c.mach_timebase_info_data = undefined;
    if (std.c.mach_timebase_info(&base) != 0) return null;
    // Its first two are what the program and what the system spent for it.
    return @intCast(@as(u128, out.before[0] + out.before[1]) * base.numer / base.denom);
}

test "rust.check a confined program hangs when it works or waits without a word, however slow the clock makes it" {
    const s = time.ns_per_s;
    const Look = struct { u64, bool };
    const Case = struct { looks: []const Look, ends: bool };
    for ([_]Case{
        // Not started yet for 55 s, then a word.
        .{ .looks = &(@as([11]Look, @splat(.{ 0, false })) ++ [_]Look{.{ s, true }}), .ends = false },
        .{ .looks = &@as([12]Look, @splat(.{ 0, false })), .ends = true },
        .{ .looks = &@as([12]Look, @splat(.{ 7 * s, false })), .ends = false },
        .{ .looks = &.{ .{ 19 * s, false }, .{ 19 * s, true }, .{ 38 * s, false } }, .ends = false },
        .{ .looks = &.{ .{ s, true }, .{ 21 * s, false } }, .ends = true },
        .{ .looks = &.{.{ 300 * s, true }}, .ends = true },
    }) |case| {
        var p: Patience = .{};
        const over = for (case.looks) |look| {
            if (p.ends(look[0], look[1])) break true;
        } else false;
        try std.testing.expectEqual(case.ends, over);
    }
    if (builtin.os.tag != .macos) return;
    var turns: u64 = 0;
    const before = processorTime(std.c.getpid()).?;
    while (processorTime(std.c.getpid()).? - before < 20 * time.ns_per_ms) turns += 1;
    try std.testing.expect(turns != 0);
}

/// What the program says, for a comparison. `env` is all of its environment. Both paths are canonical.
/// With `at_home` it starts in the package, as Cargo starts tests.
pub fn capture(
    a: A,
    io: Io,
    package: S,
    real: S,
    args: []const S,
    at_home: bool,
    env: *const process.Environ.Map,
) !Said {
    if (builtin.os.tag != .macos) return error.GapConfinedRunner;
    const most = 1 << 20;
    var child = try process.spawn(io, .{
        .argv = try wrapped(a, package, real, args),
        .cwd = if (at_home) .{ .path = package } else .inherit,
        .environ_map = env,
        .stdin = .ignore,
        .stdout = .pipe,
        .stderr = .pipe,
    });
    defer child.kill(io);
    var buffer: Io.File.MultiReader.Buffer(2) = undefined;
    var both: Io.File.MultiReader = undefined;
    both.init(a, io, buffer.toStreams(), &.{ child.stdout.?, child.stderr.? });
    defer both.deinit();
    const tick: Io.Timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(Patience.tick) } };
    var patience: Patience = .{};
    const limit: ?Limit = while (true) {
        const said = if (both.fill(4096, tick)) |_| true else |err| switch (err) {
            error.EndOfStream => break null,
            error.Timeout => false,
            else => |e| return e,
        };
        if (@max(both.reader(0).buffered().len, both.reader(1).buffered().len) > most) break .loud;
        // Only a program that ended and was not waited for has no number, and then the streams end.
        if (patience.ends(processorTime(child.id orelse break null) orelse continue, said)) break .slow;
    };
    if (limit == null) try both.checkAnyError();
    return .{
        .end = if (limit) |l| .{ .limit = l } else .{ .term = try child.wait(io) },
        .stdout = try both.toOwnedSlice(0),
        .stderr = try both.toOwnedSlice(1),
    };
}

fn wrapped(a: A, dir: S, real: S, args: []const S) ![]const S {
    const head = [_]S{
        "/usr/bin/sandbox-exec",
        "-D",
        try fmt.allocPrint(a, "PROGRAM={s}", .{real}),
        "-D",
        try fmt.allocPrint(a, "PACKAGE={s}", .{dir}),
        "-p",
        profile ++ no_foreign_rights,
        real,
    };
    return mem.concat(a, S, &.{ &head, args });
}

/// A name for the internet is looked up through a socket that is a file.
const internet =
    \\
    \\(allow system-socket)
    \\(allow network-bind (local ip))
    \\(allow network-inbound (local ip))
    \\(allow network-outbound (remote ip) (literal "/private/var/run/mDNSResponder"))
    \\(allow file-read* (literal "/private/etc/hosts") (literal "/private/etc/resolv.conf") (literal "/private/etc/services")
    \\    (literal "/private/var/run/resolv.conf") (subpath "/private/etc/ssl"))
;

// As in worker/transport, use a local stream so a reader that exits early cannot
// kill the compiler with SIGPIPE. Neither end survives exec except as stdin.
const Input = struct {
    const c = std.c;
    parent: c_int = -1,
    child: c_int = -1,

    fn open(bytes: ?S) !Input {
        if (bytes == null) return .{};
        var pair: [2]c_int = undefined;
        const flags = if (builtin.os.tag == .macos) 0 else c.SOCK.CLOEXEC;
        if (c.socketpair(c.AF.UNIX, c.SOCK.STREAM | flags, 0, &pair) != 0) return error.ConfinedPipe;
        var pipe: Input = .{ .parent = pair[0], .child = pair[1] };
        errdefer pipe.close();
        for (pair) |fd| {
            if (fd <= 2) return error.ClosedStandardStream;
            if (builtin.os.tag == .macos and c.fcntl(fd, c.F.SETFD, @as(c_int, c.FD_CLOEXEC)) != 0) {
                return error.ConfinedPipe;
            }
        }
        return pipe;
    }

    fn close(pipe: *Input) void {
        if (pipe.child >= 0) _ = c.close(pipe.child);
        if (pipe.parent >= 0) _ = c.close(pipe.parent);
        pipe.* = .{};
    }

    fn deliver(pipe: *Input, bytes: ?S) !void {
        var rest = bytes orelse return;
        defer pipe.close();
        // Only the reader in the guest may keep this side alive.
        _ = c.close(pipe.child);
        pipe.child = -1;
        while (rest.len != 0) {
            const n = c.send(pipe.parent, rest.ptr, rest.len, c.MSG.NOSIGNAL);
            if (n < 0 and c.errno(n) == .INTR) continue;
            if (n <= 0) return error.ConfinedInputFailed;
            rest = rest[@intCast(n)..];
        }
    }
};

test "rust.check confined input distinguishes inheritance, EOF and a reader that left" {
    if (builtin.os.tag != .linux and builtin.os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    var inherited = try Input.open(null);
    defer inherited.close();
    try t.expectEqual(-1, inherited.child);
    var gone = try Input.open("x");
    defer gone.close();
    try t.expectError(error.ConfinedInputFailed, gone.deliver("x"));
    for ([_]S{ "", "row\x00data" }) |data| {
        var pipe = try Input.open(data);
        defer pipe.close();
        const reader = std.c.dup(pipe.child);
        try t.expect(reader >= 0);
        defer _ = std.c.close(reader);
        try pipe.deliver(data);
        var buf: [16]u8 = undefined;
        var len: usize = 0;
        while (len < buf.len) {
            const n = std.c.read(reader, buf[len..].ptr, buf.len - len);
            try t.expect(n >= 0);
            if (n == 0) break;
            len += @intCast(n);
        }
        try t.expectEqualStrings(data, buf[0..len]);
    }
}

fn apple(a: A, io: Io, may: May, home: ?S, real: S, args: []const S, env: *const process.Environ.Map) !u8 {
    var pipe = try Input.open(may.input);
    defer pipe.close();
    var child = try spawnApple(
        a,
        io,
        may,
        home,
        real,
        args,
        env,
        if (may.input_file) |f| f.handle else pipe.child,
        false,
    );
    defer child.kill(io);
    try pipe.deliver(may.input);
    if (may.sample_report) |report| report.* = sampleApple(a, io, child.id.?) catch "";
    if (may.deadline) |d| {
        const status = try d.wait(io, child.id.?);
        child.id = null;
        return status;
    }
    return waitApple(&child, io);
}

// Keep the child unreaped so its PID cannot be reused. A short program
// wakes us immediately and never pays for a sampler process.
fn sampleApple(a: A, io: Io, pid: std.c.pid_t) !S {
    const c = std.c;
    const queue = c.kqueue();
    if (queue < 0) return "";
    defer _ = c.close(queue);
    const changes = [_]c.Kevent{.{
        .ident = @intCast(pid),
        .filter = c.EVFILT.PROC,
        .flags = c.EV.ADD | c.EV.ONESHOT,
        .fflags = c.NOTE.EXIT,
        .data = 0,
        .udata = 0,
    }};
    var events: [1]c.Kevent = undefined;
    if (c.kevent(queue, &changes, 1, &events, 1, &.{ .sec = 0, .nsec = 100_000_000 }) != 0) return "";
    const result = try process.run(a, io, .{
        .argv = &.{
            "/usr/bin/sample", try fmt.allocPrint(a, "{d}", .{pid}),
            "1",               "10",
            "-mayDie",         "-file",
            "/dev/stdout",
        },
        .stdout_limit = .limited(8 << 20),
        .stderr_limit = .limited(64 << 10),
        .timeout = .{ .duration = .{ .clock = .awake, .raw = .fromSeconds(4) } },
    });
    if (result.term != .exited or result.term.exited != 0) return "";
    return result.stdout;
}

fn waitApple(child: *process.Child, io: Io) !u8 {
    return switch (try child.wait(io)) {
        .exited => |code| code,
        .signal => |sig| ended(@intCast(@backingInt(sig))),
        .stopped, .unknown => error.AbnormalTermination,
    };
}

fn spawnApple(
    a: A,
    io: Io,
    may: May,
    home: ?S,
    real: S,
    args: []const S,
    env: *const process.Environ.Map,
    input: c_int,
    host: bool,
) !process.Child {
    var policy = Io.Writer.Allocating.init(a);
    var words: ArrayList(S) = .empty;
    // The profile's own package is the program: all folders are given below.
    if (may.deadline) |d| {
        try words.appendSlice(
            a,
            &.{ "/bin/sh", "-c", "ulimit -t \"$0\" && exec \"$@\"", try fmt.allocPrint(a, "{d}", .{d.cpu_s}) },
        );
    }
    try words.appendSlice(
        a,
        &.{
            "/usr/bin/sandbox-exec",
            "-D",
            try fmt.allocPrint(a, "PROGRAM={s}", .{real}),
            "-D",
            try fmt.allocPrint(a, "PACKAGE={s}", .{real}),
        },
    );
    try policy.writer.writeAll(if (may.isolated) isolated_profile else profile);
    // The last rule that fits decides. Nobody but its own package may change a program.
    try policy.writer.writeAll("\n(deny file-write* (literal (param \"PROGRAM\")))");
    try policy.writer.writeAll(no_environments);
    if (may.net) try policy.writer.writeAll(internet);
    if (may.audio) try policy.writer.writeAll(sound);
    if (host) {
        try policy.writer.writeAll(
            "\n(allow process-fork)\n(allow signal process-info-pidinfo (target same-sandbox))" ++
                "\n(allow file-map-executable (literal (param \"PROGRAM\")) (subpath \"/usr/lib\") (subpath \"/System/Library\"))" ++
                "\n(allow mach-lookup (global-name \"blaze.live.host\"))",
        );
        // The client supplies the compiled modules among the read grants.
        for (0..may.read.len) |i| {
            try policy.writer.print("\n(allow file-map-executable (subpath (param \"R{d}\")))", .{i});
        }
    }
    if (may.test_of) |programs| {
        // Each process that it starts has these rules too.
        try policy.writer.writeAll("\n(allow process-fork)\n(allow signal (target same-sandbox))");
        for (programs, 0..) |p, i| {
            try words.appendSlice(a, &.{ "-D", try fmt.allocPrint(a, "S{d}={s}", .{ i, p }) });
            try policy.writer.print("\n(allow process-exec file-read* (literal (param \"S{d}\")))", .{i});
        }
    }
    inline for (.{ .{ may.read, "R", "file-read*" }, .{ may.write, "W", "file-read* file-write*" } }) |kind| {
        for (kind[0], 0..) |p, i| {
            try words.appendSlice(a, &.{ "-D", try fmt.allocPrint(a, kind[1] ++ "{d}={s}", .{ i, p }) });
            try policy.writer.print("\n(allow " ++ kind[2] ++ " (subpath (param \"" ++ kind[1] ++ "{d}\")))", .{i});
        }
    }
    // Package write access must not let a test replace a trusted executable.
    if (may.test_of) |programs| {
        for (programs, 0..) |_, i| {
            try policy.writer.print("\n(deny file-write* (literal (param \"S{d}\")))", .{i});
        }
    }
    try policy.writer.writeAll(no_foreign_rights);
    try words.appendSlice(a, &.{ "-p", policy.written(), real });
    try words.appendSlice(a, args);
    if (may.audio) return spawnOwn(a, may, home, words.items, env, input, "responsibility_spawnattrs_setdisclaim");
    return process.spawn(io, .{
        .stdout = if (may.output) |file| .{ .file = file } else if (may.quiet) .ignore else .inherit,
        .stderr = if (may.errors) |file| .{ .file = file } else if (may.quiet) .ignore else .inherit,
        .stdin = if (input >= 0) .{ .file = .{
            .handle = input,
            .flags = .{ .nonblocking = false },
        } } else .inherit,
        .argv = words.items,
        .cwd = if (home) |p| .{ .path = p } else .inherit,
        .environ_map = env,
    });
}

/// Starts a program that is responsible for itself. macOS asks for some rights by the responsible program, which is
/// otherwise the terminal, and the terminal may have more than this program was granted. Without `call`, which no
/// header of Apple's has, nothing starts.
fn spawnOwn(
    a: A,
    may: May,
    home: ?S,
    words: []const S,
    env: *const process.Environ.Map,
    input: c_int,
    call: [*:0]const u8,
) !process.Child {
    if (builtin.os.tag != .macos) unreachable;
    const c = std.c;
    const failed = error.GapAudioResponsibility;
    const everywhere: *anyopaque = @ptrFromInt(@as(usize, @bitCast(@as(isize, -2)))); // RTLD_DEFAULT
    const Disclaim = *const fn (*c.posix_spawnattr_t, c_int) callconv(.c) c_int;
    const disclaim: Disclaim = @ptrCast(@alignCast(c.dlsym(everywhere, call) orelse return failed));
    var attr: c.posix_spawnattr_t = undefined;
    if (c.posix_spawnattr_init(&attr) != 0) return failed;
    defer _ = c.posix_spawnattr_destroy(&attr);
    if (disclaim(&attr, 1) != 0) return failed;
    if (c.posix_spawnattr_setflags(&attr, .{ .CLOEXEC_DEFAULT = true }) != 0) return failed;

    var actions: c.posix_spawn_file_actions_t = undefined;
    if (c.posix_spawn_file_actions_init(&actions) != 0) return error.ConfinedSpawn;
    defer _ = c.posix_spawn_file_actions_destroy(&actions);
    const streams = [3]?c_int{
        if (input >= 0) input else 0,
        if (may.output) |file| file.handle else if (may.quiet) null else 1,
        if (may.errors) |file| file.handle else if (may.quiet) null else 2,
    };
    for (streams, 0..) |from, i| {
        const to: c_int = @intCast(i);
        const status = if (from) |fd| status: {
            // A stream that is closed here stays closed there.
            if (fd == to and c.fcntl(fd, c.F.GETFD) < 0) continue;
            break :status if (fd == to)
                c.posix_spawn_file_actions_addinherit_np(&actions, fd)
            else
                c.posix_spawn_file_actions_adddup2(&actions, fd, to);
        } else c.posix_spawn_file_actions_addopen(&actions, to, "/dev/null", @bitCast(c.O{ .ACCMODE = .WRONLY }), 0);
        if (status != 0) return error.ConfinedSpawn;
    }
    if (home) |p| {
        if (c.posix_spawn_file_actions_addchdir_np(&actions, try a.dupeSentinel(u8, p, 0)) != 0) {
            return error.ConfinedSpawn;
        }
    }
    const argv = try a.allocSentinel(?[*:0]const u8, words.len, null);
    for (argv, words) |*to, word| to.* = try a.dupeSentinel(u8, word, 0);
    const block = try env.createPosixBlock(a, .{});
    var pid: c.pid_t = undefined;
    if (c.posix_spawn(&pid, argv[0].?, &actions, &attr, argv.ptr, block.slice.ptr) != 0) return error.ConfinedSpawn;
    return .{
        .id = pid,
        .thread_handle = {},
        .stdin = null,
        .stdout = null,
        .stderr = null,
        .request_resource_usage_statistics = false,
    };
}

const rules = @import("../rust/host/linux_rules.zig");
const Rights = rules.Rights;
const Grant = rules.Grant;
const Filter = rules.Filter;
const answers = @import("../rust/host/linux_answers.zig");

/// Every call that a program may make. No list names a socket, a new process, another process, a key,
/// a mount, a trace or a ring of requests, which would go around this filter. What opens a file or changes
/// its mode, owner, times or attributes is in `rules.descriptors`.
const calls =
    \\read write readv writev pread64 pwrite64 preadv pwritev preadv2 pwritev2 close
    \\close_range lseek stat fstat lstat newfstatat statx statfs fstatfs access faccessat faccessat2 readlink
    \\readlinkat getcwd chdir fchdir getdents getdents64 rmdir unlink unlinkat rename renameat
    \\renameat2 link linkat symlink symlinkat truncate ftruncate fallocate fsync fdatasync sync_file_range fadvise64
    \\readahead copy_file_range sendfile splice tee flock dup dup2 dup3 pipe pipe2 umask
    \\fgetxattr getxattr listxattr flistxattr
    \\poll ppoll select pselect6 epoll_create epoll_create1 epoll_ctl epoll_wait epoll_pwait epoll_pwait2 eventfd
    \\eventfd2 timerfd_create timerfd_settime timerfd_gettime signalfd signalfd4 inotify_init inotify_init1
    \\inotify_add_watch inotify_rm_watch
    \\mmap munmap mprotect mremap madvise msync mincore mlock mlock2 munlock brk membarrier get_mempolicy
    \\futex futex_waitv set_robust_list get_robust_list set_tid_address rseq sched_yield sched_getaffinity
    \\sched_getparam sched_getscheduler exit exit_group execve wait4 waitid restart_syscall rt_sigaction
    \\rt_sigprocmask rt_sigreturn rt_sigpending rt_sigsuspend rt_sigtimedwait sigaltstack pause alarm getitimer
    \\setitimer timer_create timer_settime timer_gettime timer_getoverrun timer_delete nanosleep clock_nanosleep
    \\clock_gettime clock_getres gettimeofday time times getrusage getrlimit getpid getppid gettid getpgid getpgrp
    \\getsid getuid geteuid getgid getegid getresuid getresgid getgroups getpriority uname sysinfo getcpu getrandom
    \\prctl arch_prctl
;

/// Whether a process may start others, and whether the kernel keeps their signals among them.
const Starts = enum { none, silent, scoped, host };

/// `pid` is the process that installs it.
fn filter(a: A, pid: u32, may: rules.Reach, starts: Starts) ![]const Filter {
    var out: ArrayList(Filter) = .empty;
    try out.appendSlice(a, &rules.head);
    if (starts == .host) {
        // A private prctl query identifies the host filter even inside a container.
        try out.appendSlice(
            a,
            &.{
                Filter.call(.prctl, 3),
                .argument(0),
                .{ .code = Filter.equal, .no = 1, .value = host_probe },
                Filter.refuse(.NOMSG),
                .{ .code = Filter.load, .value = 0 },
            },
        );
        try rules.each(a, &out, "fork setrlimit", .allow);
    }
    try rules.each(a, &out, calls, .allow);
    if (may.net) {
        // One that is a file, or netlink, would reach other processes and the system.
        try out.appendSlice(
            a,
            &.{
                Filter.call(.socket, 5),
                .argument(0),
                .{ .code = Filter.equal, .yes = 1, .value = linux.AF.INET },
                .{ .code = Filter.equal, .no = 1, .value = linux.AF.INET6 },
                .allow,
                .deny,
            },
        );
        try rules.each(
            a,
            &out,
            "connect accept accept4 bind listen getsockname getpeername getsockopt setsockopt sendto recvfrom sendmsg recvmsg sendmmsg recvmmsg shutdown socketpair",
            .allow,
        );
    }
    try rules.each(a, &out, rules.hidden, Filter.refuse(.NOSYS));
    if (starts == .host) {
        // libc fork can use clone. No shared address space, threads or reparenting.
        try out.appendSlice(
            a,
            &.{
                Filter.call(.clone, 4),
                .argument(0),
                .{
                    .code = Filter.any,
                    .yes = 1,
                    .value = rules.namespaces | linux.CLONE.VM | linux.CLONE.THREAD | linux.CLONE.PARENT,
                },
                .allow,
                .deny,
            },
        );
    } else if (starts == .none) {
        // A thread, not a process.
        try out.appendSlice(
            a,
            &.{
                Filter.call(.clone, 4),
                .argument(0),
                .{ .code = Filter.any, .no = 1, .value = linux.CLONE.THREAD },
                .allow,
                .deny,
            },
        );
    } else {
        try rules.each(a, &out, "fork vfork setpgid setsid", .allow);
        try out.appendSlice(
            a,
            &.{
                Filter.call(.clone, 4),
                .argument(0),
                .{ .code = Filter.any, .yes = 1, .value = rules.namespaces },
                .allow,
                .deny,
            },
        );
    }
    try rules.descriptors(a, &out, may);
    // The limits of 0 are its own, but a signal to 0 reaches the compiler too.
    try out.appendSlice(
        a,
        &.{
            Filter.call(.prlimit64, 5),
            .argument(0),
            .{ .code = Filter.equal, .yes = 1, .value = 0 },
            .{ .code = Filter.equal, .no = 1, .value = pid },
            .allow,
            .deny,
        },
    );
    if (starts == .scoped or starts == .host) {
        try rules.each(a, &out, "kill tgkill", .allow);
    } else inline for (.{ .kill, .tgkill }) |number| {
        try out.appendSlice(
            a,
            &.{ Filter.call(number, 4), .argument(0), .{ .code = Filter.equal, .no = 1, .value = pid }, .allow, .deny },
        );
    }
    try out.append(a, .deny);
    return out.items;
}

/// Where the child failed before it became the program.
const Failure = extern struct { step: Step, number: u32 };
const Step = rules.Step;

fn landlock(a: A, io: Io, may: May, home: ?S, real: S, args: []const S, env: *const process.Environ.Map) !u8 {
    var pipe = try Input.open(may.input);
    defer pipe.close();
    const started = try spawnLinux(
        a,
        io,
        may,
        home,
        real,
        args,
        env,
        if (may.input_file) |f| f.handle else pipe.child,
        false,
    );
    // Always reap the child, even when it closed stdin early.
    const delivery = pipe.deliver(may.input);
    const code = try if (may.deadline) |d| started.waitUntil(io, d) else started.wait();
    try delivery;
    return code;
}

/// The program, and who answers what its filter asks.
const Started = struct {
    pid: linux.pid_t,
    beside: answers.Beside,

    fn wait(s: Started) !u8 {
        defer s.beside.end();
        return waitLinux(s.pid);
    }

    fn waitUntil(s: Started, io: Io, d: *Deadline) !u8 {
        defer s.beside.end();
        return d.wait(io, s.pid);
    }
};

fn spawnLinux(
    a: A,
    io: Io,
    may: May,
    home: ?S,
    real: S,
    args: []const S,
    env: *const process.Environ.Map,
    input: c_int,
    host: bool,
) !Started {
    const argv = try a.allocSentinel(?[*:0]const u8, args.len + 1, null);
    argv[0] = try a.dupeSentinel(u8, real, 0);
    for (argv[1..], args) |*to, from| to.* = try a.dupeSentinel(u8, from, 0);
    var own: Rights = @bitCast(Rights.all);
    own.execute = false;
    own.make_char = false;
    own.make_block = false;
    const device: Rights = .{ .read_file = true, .write_file = true, .truncate = true };
    const loader: [*:0]const u8 = switch (builtin.cpu.arch) {
        .x86_64 => "/lib64/ld-linux-x86-64.so.2",
        .aarch64 => "/lib/ld-linux-aarch64.so.1",
        else => return error.GapConfinedRunner,
    };
    var grants: ArrayList(Grant) = .empty;
    try grants.appendSlice(a, &.{
        .{ .path = argv[0].?, .rights = .{ .execute = true, .read_file = true }, .required = true },
        // The kernel starts it for every program with libraries.
        .{ .path = loader, .rights = .{ .execute = true, .read_file = true } },
        .{ .path = "/lib", .rights = .read },
        .{ .path = "/lib64", .rights = .read },
        .{ .path = "/usr/lib", .rights = .read },
        .{ .path = "/usr/lib64", .rights = .read },
        .{ .path = "/usr/share", .rights = .read },
        .{ .path = "/etc/ld.so.cache", .rights = .{ .read_file = true } },
        .{ .path = "/etc/localtime", .rights = .{ .read_file = true } },
        .{ .path = "/dev/null", .rights = device },
        .{ .path = "/dev/zero", .rights = .{ .read_file = true } },
        .{ .path = "/dev/random", .rights = .{ .read_file = true } },
        .{ .path = "/dev/urandom", .rights = .{ .read_file = true } },
    });
    if (!may.isolated) try grants.append(a, .{ .path = "/dev/tty", .rights = device });
    if (may.net) {
        for ([_][*:0]const u8{
            "/etc/hosts",    "/etc/resolv.conf", "/etc/nsswitch.conf", "/etc/gai.conf",
            "/etc/services", "/etc/ssl",         "/etc/pki",           "/etc/ca-certificates",
        }) |p| {
            try grants.append(a, .{ .path = p, .rights = .read });
        }
    }
    if (may.audio) try speakers(a, io, "/dev/snd", &grants);
    inline for (.{ .{ may.read, Rights.read }, .{ may.write, own } }) |kind| {
        for (kind[0]) |p| {
            try grants.append(a, .{ .path = try a.dupeSentinel(u8, p, 0), .rights = kind[1], .required = true });
        }
    }
    if (may.test_of) |programs| {
        for (programs) |p| {
            try grants.append(a, .{
                .path = try a.dupeSentinel(u8, p, 0),
                .rights = .{ .execute = true, .read_file = true },
                .required = true,
            });
        }
    }
    // Before Linux 6.12 a test cannot end what it starts: the kernel would let it reach every process of the person.
    const starts: Starts = if (host)
        .host
    else if (may.test_of == null)
        .none
    else if (rules.scopes())
        .scoped
    else
        .silent;
    const at: ?[*:0]const u8 = if (home) |p| try a.dupeSentinel(u8, p, 0) else null;
    // The child knows its number, and then writes it over this one.
    const unknown = math.maxInt(u32);
    const whole = try filter(a, unknown, .{ .net = may.net, .audio = may.audio }, starts);
    const asks = try rules.asking(a, whole);
    const program = try rules.refusing(a, whole);
    // The child allocates nothing.
    const environ = try env.createPosixBlock(a, .{});

    var report: [2]linux.fd_t = undefined;
    if (linux.errno(linux.pipe2(&report, .{ .CLOEXEC = true })) != .SUCCESS) return error.ConfinedPipe;
    defer _ = linux.close(report[0]);
    var hand: [2]linux.fd_t = undefined;
    if (linux.errno(linux.socketpair(linux.AF.UNIX, linux.SOCK.STREAM | linux.SOCK.CLOEXEC, 0, &hand)) != .SUCCESS) {
        _ = linux.close(report[1]);
        return error.ConfinedPipe;
    }
    defer _ = linux.close(hand[0]);
    const forked = linux.fork();
    if (forked == 0) {
        if (may.quiet) {
            const nowhere = linux.open("/dev/null", .{ .ACCMODE = .WRONLY }, 0);
            if (linux.errno(nowhere) != .SUCCESS) linux.exit_group(127);
            for ([_]linux.fd_t{ 1, 2 }) |fd| {
                if (linux.errno(linux.dup2(@intCast(nowhere), fd)) != .SUCCESS) linux.exit_group(127);
            }
        }
        if (may.deadline) |d| {
            // The second comes after the first, or the kernel kills it with no word of why.
            const most: linux.rlimit = .{ .cur = d.cpu_s, .max = @as(u64, d.cpu_s) + 1 };
            if (linux.errno(linux.setrlimit(.CPU, &most)) != .SUCCESS) linux.exit_group(127);
        }
        become(
            report[1],
            hand[1],
            input,
            if (may.output) |file| file.handle else -1,
            if (may.errors) |file| file.handle else -1,
            at,
            grants.items,
            starts == .scoped or starts == .host,
            asks,
            program,
            unknown,
            argv,
            environ.slice.ptr,
        );
    }
    _ = linux.close(report[1]);
    _ = linux.close(hand[1]);
    if (linux.errno(forked) != .SUCCESS) return error.ConfinedFork;
    const pid: linux.pid_t = @intCast(forked);

    var failure: Failure = undefined;
    const told = while (true) {
        const n = linux.read(report[0], @ptrCast(&failure), @sizeOf(Failure));
        switch (linux.errno(n)) {
            .SUCCESS => break n,
            .INTR => {},
            else => return error.ConfinedPipe,
        }
    };
    if (told != 0) {
        _ = try waitLinux(pid);
        var buffer: [128]u8 = undefined;
        const text = try fmt.bufPrint(&buffer, "cannot confine the program: {t}: {t}\n", .{
            failure.step,
            @as(linux.E, @fromBackingInt(@intCast(failure.number))),
        });
        try Io.File.stderr().writeStreamingAll(io, text);
        return error.ConfinementFailed;
    }
    // It runs, and at most waits for an answer.
    const beside = answers.Beside.receive(grants.items, hand[0]) catch |err| {
        _ = linux.kill(pid, .KILL);
        _ = try waitLinux(pid);
        return err;
    };
    return .{ .pid = pid, .beside = beside };
}

/// What ALSA opens to play: its settings, the names of the devices, and of each sound card the device that describes it
/// and those that play. Those that record end in `c`. No socket of a sound server, which does more than play
/// (`design/outside.md`).
fn speakers(a: A, io: Io, folder: [:0]const u8, out: *ArrayList(Grant)) !void {
    for ([_][*:0]const u8{ "/etc/alsa", "/etc/asound.conf" }) |p| try out.append(a, .{ .path = p, .rights = .read });
    const dir = Io.Dir.cwd().openDir(io, folder, .{ .iterate = true }) catch |err| switch (err) {
        // No sound card. ALSA says so itself.
        error.FileNotFound => return,
        else => return err,
    };
    defer dir.close(io);
    try out.append(a, .{ .path = folder, .rights = .{ .read_dir = true } });
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (plays(entry.name)) {
            try out.append(a, .{
                .path = try fs.path.joinZ(a, &.{ folder, entry.name }),
                .rights = .{ .read_file = true, .write_file = true },
            });
        }
    }
}

fn plays(name: S) bool {
    if (mem.cutPrefix(u8, name, "controlC")) |card| return digits(card);
    const card, const device = mem.cut(u8, mem.cutPrefix(u8, name, "pcmC") orelse return false, "D") orelse
        return false;
    return digits(card) and digits(mem.cutSuffix(u8, device, "p") orelse return false);
}

fn digits(text: S) bool {
    for (text) |c| if (!std.ascii.isDigit(c)) return false;
    return text.len != 0;
}

test "rust.check the grant of audio opens the devices that play and no other" {
    if (builtin.os.tag != .linux) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const given = [_]S{ "controlC0", "controlC12", "pcmC0D0p", "pcmC12D31p" };
    const kept = [_]S{
        "pcmC0D0c", "hwC0D0",    "midiC0D0",   "umpC0D0",   "seq", "timer", "by-path", "controlC",
        "pcmC0Dp",  "pcmC0D0p0", "controlC0x", "comprC0D0",
    };
    for (given ++ kept) |name| try tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = "" });
    const folder = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var grants: ArrayList(Grant) = .empty;
    try speakers(a, t.io, folder, &grants);
    var found: usize = 0;
    for (grants.items) |g| {
        const path = mem.span(g.path);
        if (mem.eql(u8, path, folder)) try t.expectEqual(Rights{ .read_dir = true }, g.rights);
        const name = mem.cutPrefix(u8, path, folder) orelse continue;
        if (name.len == 0) continue;
        for (given) |want| {
            if (mem.eql(u8, name[1..], want)) break;
        } else return error.OpensMore;
        found += 1;
    }
    try t.expectEqual(given.len, found);
    try t.expectEqual(given.len + 3, grants.items.len);
    // A machine without a sound card gets the two places of the settings.
    grants.clearRetainingCapacity();
    try speakers(a, t.io, try fs.path.joinZ(a, &.{ folder, "none" }), &grants);
    try t.expectEqual(2, grants.items.len);
}

test "rust.check the grant of audio reaches the two services that play, and never the microphone" {
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]bool{ false, true }) |isolated| {
        for ([_]bool{ false, true }) |audio| {
            const p = try prepare(
                a,
                t.io,
                .{ .package = null, .isolated = isolated, .audio = audio, .quiet = true },
                "/bin/sleep",
            );
            defer cleanup(t.io, p.temp);
            var child = try spawnApple(a, t.io, p.whole, p.home, p.real, &.{"60"}, &p.env, -1, false);
            defer child.kill(t.io);
            const pid = child.id.?;
            const no_report = sandbox.SANDBOX_CHECK_NO_REPORT;
            const service = 2 | no_report;
            // The process has its rules from the moment at which a service that nobody has is refused.
            for (0..10_000) |_| {
                if (sandbox.sandbox_check(pid, "mach-lookup", service, "blaze.live.none".ptr) > 0) break;
                try t.io.sleep(.fromMilliseconds(1), .awake);
            } else return error.NotConfined;
            for ([_][:0]const u8{ "com.apple.audio.audiohald", "com.apple.audio.AudioComponentRegistrar" }) |name|
                try t.expectEqual(audio, sandbox.sandbox_check(pid, "mach-lookup", service, name.ptr) == 0);
            for ([_][:0]const u8{
                "com.apple.audio.coreaudiod",    "com.apple.audio.SystemSoundServer-OSX",
                "com.apple.tccd",                "com.apple.pasteboard.1",
                "com.apple.windowserver.active", "com.apple.coreservices.launchservicesd",
            }) |name|
                try t.expect(sandbox.sandbox_check(pid, "mach-lookup", service, name.ptr) > 0);
            for ([_][:0]const u8{ "device-microphone", "device-camera", "iokit-open-user-client" }) |right|
                try t.expect(sandbox.sandbox_check(pid, right.ptr, no_report) > 0);
        }
    }
}

test "rust.check a macOS that cannot make a program responsible for itself starts none with the grant of audio" {
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const env: process.Environ.Map = .init(a);
    try t.expectError(
        error.GapAudioResponsibility,
        spawnOwn(a, .{ .package = null }, null, &.{"/usr/bin/true"}, &env, -1, "blaze_no_such_call"),
    );
}

fn waitLinux(pid: linux.pid_t) !u8 {
    var status: u32 = 0;
    while (true) switch (linux.errno(linux.waitpid(pid, @ptrCast(&status), 0))) {
        .SUCCESS => break,
        .INTR => {},
        else => return error.ConfinedWait,
    };
    if (linux.W.IFEXITED(status)) return linux.W.EXITSTATUS(status);
    return ended(status & 0x7f);
}

/// Only system calls: no other thread of the compiler lives here, and one may have held a lock.
fn become(
    report: linux.fd_t,
    hand: linux.fd_t,
    input: c_int,
    output: c_int,
    errors: c_int,
    home: ?[*:0]const u8,
    grants: []const Grant,
    scoped: bool,
    asks: []const Filter,
    program: []Filter,
    unknown: u32,
    argv: [*:null]const ?[*:0]const u8,
    environ: [*:null]const ?[*:0]const u8,
) noreturn {
    const Report = struct {
        to: linux.fd_t,

        fn check(r: @This(), step: Step, result: usize) usize {
            const e = linux.errno(result);
            if (e == .SUCCESS) return result;
            const failure: Failure = .{ .step = step, .number = @backingInt(e) };
            _ = linux.write(r.to, @ptrCast(&failure), @sizeOf(Failure));
            linux.exit_group(127);
        }
    };
    const r: Report = .{ .to = report };
    if (output >= 0 and output != 1) _ = r.check(.start, linux.dup3(output, 1, 0));
    if (errors >= 0 and errors != 2) _ = r.check(.start, linux.dup3(errors, 2, 0));
    if (input >= 0) _ = r.check(.start, linux.dup3(input, 0, 0));
    if (home) |p| _ = r.check(.path, linux.chdir(p));
    switch (rules.landlock(grants, scoped)) {
        .done => {},
        .failed => |f| _ = r.check(f.step, f.result),
    }
    // What the compiler has open is not the program's.
    _ = r.check(.filter, linux.close_range(3, math.maxInt(linux.fd_t), .{ .UNSHARE = false, .CLOEXEC = true }));
    const pid: u32 = @intCast(linux.getpid());
    for (program) |*f| {
        if (f.code == Filter.equal and f.value == unknown) f.value = pid;
    }
    const Program = extern struct { len: u16, filter: [*]const Filter };
    // The first only asks, and lets this process hand the listener on. The second only refuses.
    // Who holds the listener could answer its own questions: it closes with the start of the program.
    const new_listener = 1 << 3;
    const listener = r.check(
        .filter,
        linux.seccomp(
            linux.SECCOMP.SET_MODE_FILTER,
            new_listener,
            &Program{ .len = @intCast(asks.len), .filter = asks.ptr },
        ),
    );
    _ = r.check(.filter, answers.sendFile(hand, @intCast(listener)));
    _ = r.check(
        .filter,
        linux.seccomp(
            linux.SECCOMP.SET_MODE_FILTER,
            0,
            &Program{ .len = @intCast(program.len), .filter = program.ptr },
        ),
    );
    _ = r.check(.start, linux.execve(argv[0].?, argv, environ));
    unreachable;
}

test "rust.check the filter of a confined program answers each call" {
    const t = std.testing;
    if (builtin.os.tag != .linux) return error.SkipZigTest;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const program = try filter(arena.allocator(), 77, .{}, .none);
    const allow = linux.SECCOMP.RET.ALLOW;
    const refused = Filter.deny.value;
    const ask = Filter.ask.value;
    const unknown = Filter.refuse(.NOTTY).value;
    const asks = try rules.asking(arena.allocator(), program);
    const rest = try rules.refusing(arena.allocator(), program);
    for ([_]struct { linux.SYS, [4]u64, u32 }{
        .{ .read, .{ 0, 0, 0, 0 }, allow },
        .{ .socket, .{ 2, 1, 0, 0 }, refused },
        .{ .ptrace, .{ 0, 0, 0, 0 }, refused },
        .{ .io_uring_setup, .{ 0, 0, 0, 0 }, refused },
        .{ .fchmodat, .{ 0, 0, 0o600, 0 }, ask },
        .{ .fchmodat2, .{ 0, 0, 0o600, 0 }, ask },
        .{ .fchownat, .{ 0, 0, 0, 0 }, ask },
        .{ .setxattr, .{ 0, 0, 0, 0 }, ask },
        .{ .lremovexattr, .{ 0, 0, 0, 0 }, ask },
        .{ .mknodat, .{ 0, 0, 0, 0 }, refused },
        .{ .openat, .{ 0, 0, 0, 0o6755 }, allow }, // Creates nothing, so the last is no mode.
        .{ .openat, .{ 0, 0, 0x41, 0o755 }, allow },
        .{ .openat, .{ 0, 0, 0x41, 0o4755 }, refused },
        .{ .openat, .{ 0, 0, 0x41, 0o2755 }, refused },
        .{ .openat, .{ 0, 0, 0x410001, 0o4755 }, refused }, // O_TMPFILE
        .{ .openat, .{ 0, 0, 0x200000, 0o4755 }, allow }, // O_PATH
        .{ .openat, .{ 0, 0, 0x41, 0o1755 }, refused },
        .{ .mkdirat, .{ 0, 0, 0o777, 0 }, allow },
        .{ .mkdirat, .{ 0, 0, 0o1777, 0 }, refused },
        .{ .mkdirat, .{ 0, 0, 0o2755, 0 }, refused },
        .{ .clone, .{ linux.CLONE.THREAD | linux.CLONE.VM, 0, 0, 0 }, allow },
        .{ .clone, .{ linux.CLONE.VM, 0, 0, 0 }, refused },
        .{ .clone3, .{ 0, 0, 0, 0 }, linux.SECCOMP.RET.ERRNO | 38 },
        .{ .openat2, .{ 0, 0, 0, 24 }, linux.SECCOMP.RET.ERRNO | 38 },
        .{ .ioctl, .{ 0, 0x5401, 0, 0 }, allow },
        .{ .ioctl, .{ 0, 0x40049409, 0, 0 }, allow }, // FICLONE
        .{ .ioctl, .{ 0, 0x5412, 0, 0 }, unknown }, // TIOCSTI
        .{ .ioctl, .{ 0, 0x541C, 0, 0 }, unknown }, // TIOCLINUX
        .{ .ioctl, .{ 0, (1 << 32) | 0x5412, 0, 0 }, unknown },
        .{ .ioctl, .{ 0, 0x40086602, 0, 0 }, unknown }, // FS_IOC_SETFLAGS
        .{ .ioctl, .{ 0, 0x401C5820, 0, 0 }, unknown }, // FS_IOC_FSSETXATTR
        .{ .ioctl, .{ 0, 0x40806685, 0, 0 }, unknown }, // FS_IOC_ENABLE_VERITY
        .{ .fcntl, .{ 0, 2, 0, 0 }, allow },
        .{ .fcntl, .{ 0, 8, 0, 0 }, refused }, // F_SETOWN
        .{ .fcntl, .{ 0, 10, 0, 0 }, refused }, // F_SETSIG
        .{ .fcntl, .{ 0, 15, 0, 0 }, refused }, // F_SETOWN_EX
        .{ .fchmod, .{ 3, 0o600, 0, 0 }, ask },
        .{ .fchown, .{ 3, 0, 0, 0 }, ask },
        .{ .fsetxattr, .{ 3, 0, 0, 0 }, ask },
        .{ .kill, .{ 77, 9, 0, 0 }, allow },
        .{ .kill, .{ 78, 9, 0, 0 }, refused },
        .{ .tgkill, .{ 77, 78, 0, 0 }, allow },
        .{ .kill, .{ 0, 9, 0, 0 }, refused },
        .{ .prlimit64, .{ 0, 0, 0, 0 }, allow },
        .{ .prlimit64, .{ 78, 0, 0, 0 }, refused },
        .{ .utimensat, .{ 3, 0, 0, 0 }, ask },
        .{ .utimensat, .{ 3, 4096, 0, 0 }, ask },
    }) |row| {
        var data: [16]u32 = @splat(0);
        data[0] = @intCast(@backingInt(row[0]));
        data[1] = rules.architecture;
        for (row[1], 0..) |argument, i| {
            data[4 + 2 * i] = @truncate(argument);
            data[5 + 2 * i] = @intCast(argument >> 32);
        }
        const answer = try rules.judge(program, data);
        t.expectEqual(row[2], answer) catch |err| {
            std.debug.print("{t} {any}\n", .{ row[0], row[1] });
            return err;
        };
        // What the first filter hands on is what the whole one asks.
        try t.expectEqual(if (row[2] == ask) ask else allow, try rules.judge(asks, data));
        // Where two filters ask, the kernel takes the one without a listener.
        try t.expectEqual(if (row[2] == ask) allow else row[2], try rules.judge(rest, data));
    }
    // Sound adds the requests that play. Setting a volume, recording and a socket stay refused.
    const audio = try filter(arena.allocator(), 77, .{ .audio = true }, .none);
    for ([_]struct { linux.SYS, u64, u32, u32 }{
        .{ .ioctl, 0xC2604111, unknown, allow }, // PCM_IOCTL_HW_PARAMS
        .{ .ioctl, 0x40184150, unknown, allow }, // PCM_IOCTL_WRITEI_FRAMES
        .{ .ioctl, 0x81785501, unknown, allow }, // CTL_IOCTL_CARD_INFO
        .{ .ioctl, 0x80184151, unknown, unknown }, // PCM_IOCTL_READI_FRAMES
        .{ .ioctl, 0x80184153, unknown, unknown }, // PCM_IOCTL_READN_FRAMES
        .{ .ioctl, 0xC4C85513, unknown, unknown }, // CTL_IOCTL_ELEM_WRITE
        .{ .ioctl, 0xC008551B, unknown, unknown }, // CTL_IOCTL_TLV_WRITE
        .{ .ioctl, 0x40405514, unknown, unknown }, // CTL_IOCTL_ELEM_LOCK
        .{ .ioctl, 0x5412, unknown, unknown }, // TIOCSTI
        .{ .ioctl, 0x5401, allow, allow }, // TCGETS
        .{ .ioctl, 0x8933, unknown, unknown }, // SIOCGIFINDEX
        .{ .socket, linux.AF.UNIX, refused, refused },
        .{ .socket, linux.AF.INET, refused, refused },
        .{ .connect, 0, refused, refused },
        .{ .shmget, 0, refused, refused },
    }) |row| {
        for ([_][]const Filter{ program, audio }, [_]u32{ row[2], row[3] }) |rows, want| {
            var data: [16]u32 = @splat(0);
            data[0] = @intCast(@backingInt(row[0]));
            data[1] = rules.architecture;
            const at: usize = if (row[0] == .ioctl) 6 else 4;
            data[at] = @truncate(row[1]);
            try t.expectEqual(want, try rules.judge(rows, data));
        }
    }
    const host = try filter(arena.allocator(), 77, .{}, .host);
    var query: [16]u32 = @splat(0);
    query[1] = rules.architecture;
    query[0] = @intCast(@backingInt(linux.SYS.prctl));
    query[4] = host_probe;
    try t.expectEqual(Filter.refuse(.NOMSG).value, try rules.judge(host, query));
    try t.expectEqual(allow, try rules.judge(program, query));
    query[0] = @intCast(@backingInt(linux.SYS.clone));
    query[4] = 17; // SIGCHLD
    try t.expectEqual(allow, try rules.judge(host, query));
    try t.expectEqual(refused, try rules.judge(program, query));
    query[4] = linux.CLONE.VM | linux.CLONE.THREAD;
    try t.expectEqual(refused, try rules.judge(host, query));
    for ([_]Starts{ .silent, .scoped }) |starts| {
        const tests = try filter(arena.allocator(), 77, .{}, starts);
        for ([_]struct { linux.SYS, u64, u32 }{
            .{ .clone, linux.CLONE.VM | linux.CLONE.VFORK, allow },
            .{ .clone, linux.CLONE.NEWUSER, refused },
            .{ .clone, linux.CLONE.VM | linux.CLONE.NEWNET, refused },
            .{ .kill, 77, allow },
            .{ .kill, 78, if (starts == .scoped) allow else refused },
            .{ .socket, 2, refused },
            .{ .ptrace, 0, refused },
        }) |row| {
            var data: [16]u32 = @splat(0);
            data[0] = @intCast(@backingInt(row[0]));
            data[1] = rules.architecture;
            data[4] = @truncate(row[1]);
            try t.expectEqual(row[2], try rules.judge(tests, data));
        }
    }
}
