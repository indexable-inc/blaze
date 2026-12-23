//! Which tests of a program need no run: each passed before with all that it can reach as it is now, and reaches nothing
//! outside the program (`mono/footprint.zig`). One file beside the test program, `NAME.passed`, with the tests of that
//! very program and the keys that passed, also of earlier ones, so a change that is taken back runs nothing.
//! Losing the file costs one run of the tests.
//! For `zig build test -Dfilter="rust.check tests run again"`, point BLAZE_STD at the pinned or edited library.
//! Use at least two cores and unset RUST_BACKTRACE, RUST_LIB_BACKTRACE and RUST_TEST_THREADS or reuse turns off.
const std = @import("std");
const builtin = @import("builtin");
const footprint = @import("../rust/mono/footprint.zig");
const Goal = @import("../rust/mono/native.zig").Goal;
const publication = @import("../store/publication.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const Key = footprint.Key;

const answers = @import("answers.zig");
const Pass = struct { key: [32]u8, inputs: []const answers.Question };

const Record = struct {
    /// Of the program that `tests` are in.
    program: Stamp = .{},
    tests: []Row = &.{},
    /// The newest come first.
    passed: []const Pass = &.{},

    const Row = struct {
        path: S,
        key: [32]u8,
        fixed: bool,
        outside: ?S = null,
        group: ?u32 = null,
        watchdog: bool = false,
        streams: bool = true,

        fn stalled(t: *Row) void {
            t.fixed = false;
            t.outside = "the fixed scheduler could not safely switch threads, so this test needs the system scheduler";
            t.watchdog = true;
        }
    };

    /// By test, whether it and all of its group are in `these`.
    fn whole(r: Record, a: A, these: []const bool) ![]const bool {
        var broken: std.AutoHashMapUnmanaged(u32, void) = .empty;
        for (r.tests, these) |t, in| if (!in) if (t.group) |g| try broken.put(a, g, {});
        const out = try a.alloc(bool, these.len);
        for (out, r.tests, these) |*to, t, in| to.* = in and (t.group == null or !broken.contains(t.group.?));
        return out;
    }
};
const Stamp = struct { size: u64 = 0, mtime: i64 = 0, inode: u64 = 0 };

/// Keys of earlier programs that stay, for each test and at least.
const kept = .{ .each = 8, .least = 4096 };

fn path(a: A, program: S) !S {
    return std.mem.concat(a, u8, &.{ program, ".passed" });
}
fn stamp(io: Io, program: S) !Stamp {
    const s = try Io.Dir.cwd().statFile(io, program, .{});
    return .{ .size = s.size, .mtime = @truncate(s.mtime.nanoseconds), .inode = @intCast(s.inode) };
}
/// A record that nobody can read is none.
fn read(a: A, io: Io, program: S) !Record {
    const text = Io.Dir.cwd().readFileAlloc(io, try path(a, program), a, .limited(256 << 20)) catch |err| return if (err == error.OutOfMemory) err else .{};
    return std.json.parseFromSliceLeaky(Record, a, text, .{}) catch |err| if (err == error.OutOfMemory) err else .{};
}
fn write(a: A, io: Io, program: S, r: Record) !void {
    var out: Io.Writer.Allocating = .init(a);
    try std.json.Stringify.value(r, .{}, &out.writer);
    try publication.write(io, Io.Dir.cwd(), try path(a, program), &.{out.written()}, .{ .kind = .data });
}

pub fn explainProgram(a: A, io: Io, program: S, w: *Io.Writer) !void {
    const record = try read(a, io, program);
    if (record.tests.len != 1 or !std.meta.eql(record.program, try stamp(io, program))) return;
    if (record.tests[0].outside) |why|
        try w.print("tests that start {s} run every time because {s}\n", .{ std.fs.path.basename(program), why });
}

/// After a build wrote `program`.
pub fn note(a: A, io: Io, program: S, tests: []const footprint.Test) !void {
    const old = try read(a, io, program);
    var stalled: std.AutoHashMapUnmanaged([32]u8, void) = .empty;
    for (old.tests) |t| if (t.watchdog) try stalled.put(a, t.key, {});
    const rows = try a.alloc(Record.Row, tests.len);
    for (rows, tests) |*to, t| {
        to.* = .{ .path = t.path, .key = std.fmt.bytesToHex(t.key, .lower), .fixed = t.fixed, .outside = t.outside, .group = t.group, .streams = t.streams };
        if (t.fixed and stalled.contains(to.key)) to.stalled();
    }
    try write(a, io, program, .{ .program = try stamp(io, program), .tests = rows, .passed = old.passed });
}

/// The words after `--`, if a test does the same with them as without. Others may give two tests one thread or show what they print.
const Filter = struct {
    words: []const S,
    exact: bool,

    fn of(a: A, args: []const S) !?Filter {
        var words: std.ArrayList(S) = .empty;
        var exact = false;
        for (args) |arg| {
            if (std.mem.eql(u8, arg, "--exact")) exact = true else if (std.mem.startsWith(u8, arg, "-")) return null else try words.append(a, arg);
        }
        return .{ .words = words.items, .exact = exact };
    }
    /// As `filter_tests` of the library's `test`.
    fn takes(f: Filter, name: S) bool {
        if (f.words.len == 0) return true;
        for (f.words) |w| if (if (f.exact) std.mem.eql(u8, w, name) else std.mem.find(u8, name, w) != null) return true;
        return false;
    }
};

pub const Plan = struct {
    record: Record,
    programs: answers.Programs = .empty,
    inspects_streams: std.StringHashMapUnmanaged(void) = .empty,
    why: ?*Io.Writer = null,
    /// What every key of this run is made with besides the test's own.
    salt: [16]u8,
    /// By test of the record.
    leave: []const bool,
    /// By test, whether the filter takes it.
    takes: []const bool,
    left: usize = 0,
    /// Tests that the filter takes and that have to run.
    rest: usize = 0,

    fn salted(p: *const Plan, key: [32]u8) [32]u8 {
        var h: std.crypto.hash.Blake3 = .init(.{});
        h.update(&p.salt);
        h.update(&key);
        var out: [16]u8 = undefined;
        h.final(&out);
        return std.fmt.bytesToHex(out, .lower);
    }
};

/// A cached harness needs its footprint even when every test runs.
pub fn ready(a: A, io: Io, programs: []const S) !bool {
    for (programs) |program| if (!std.meta.eql((try read(a, io, program)).program, try stamp(io, program))) return false;
    return true;
}

/// Null where every test runs and nobody keeps what passed.
pub fn plan(a: A, io: Io, program: S, args: []const S, env: *const std.process.Environ.Map, rerun: bool, package: S, goal: Goal) !?Plan {
    // `outside` cannot name that system's version, and no footprint was tried against its functions: every test runs.
    if (builtin.os.tag == .windows) return null;
    const filter = try Filter.of(a, args) orelse return null;
    // One thread for all tests has one copy of each thread-local for all of them.
    // With a backtrace the text of an error has the names and places of functions.
    if (env.get("RUST_BACKTRACE") != null or env.get("RUST_LIB_BACKTRACE") != null) return null;
    if (env.get("RUST_TEST_THREADS") != null or (std.Thread.getCpuCount() catch 1) == 1) return null;
    const r = try read(a, io, program);
    if (!std.meta.eql(r.program, try stamp(io, program))) return null;
    var p: Plan = .{ .record = r, .salt = try outside(a, io, env, program, goal), .leave = &.{}, .takes = &.{} };
    var had: std.AutoHashMapUnmanaged([32]u8, void) = .empty;
    var replay: answers.Replay = .{ .a = a, .io = io, .root = try Io.Dir.cwd().realPathFileAlloc(io, package, a) };
    var programs = env.iterator();
    while (programs.next()) |entry| {
        if (!std.mem.startsWith(u8, entry.key_ptr.*, @import("../rust/package/units.zig").program_env)) continue;
        // An unreadable program prevents reuse of just the tests that started it.
        const child = try read(a, io, entry.value_ptr.*);
        if (child.tests.len != 1 or !child.tests[0].fixed or !std.meta.eql(child.program, stamp(io, entry.value_ptr.*) catch continue)) continue;
        if (child.tests[0].streams) try p.inspects_streams.put(a, entry.value_ptr.*, {});
        replay.program(entry.value_ptr.*) catch |err| if (err == error.OutOfMemory) return err;
    }
    p.programs = replay.programs;
    for (r.passed) |pass| {
        for (pass.inputs) |q| {
            if (!replay.matches(q)) break;
        } else try had.put(a, pass.key, {});
    }
    const before = try a.alloc(bool, r.tests.len);
    for (before, r.tests) |*to, t| to.* = t.outside == null and had.contains(p.salted(t.key));
    const leave = try a.alloc(bool, r.tests.len);
    const all = try a.alloc(bool, r.tests.len);
    for (leave, all, r.tests, try r.whole(a, before)) |*to, *in, t, known| {
        const takes = filter.takes(t.path);
        in.* = takes;
        to.* = !rerun and takes and known;
        p.left += @intFromBool(to.*);
        p.rest += @intFromBool(takes and !to.*);
    }
    p.leave = leave;
    p.takes = all;
    return p;
}

// Use the same four-byte buffer and failure result as Darwin's std_detect.
fn darwinFeature(h: *std.crypto.hash.Blake3, name: [:0]const u8) void {
    var value: i32 = 0;
    var len: usize = @sizeOf(i32);
    const enabled = std.c.sysctlbyname(name, &value, &len, null, 0) == 0 and value != 0;
    h.update(&.{@intFromBool(enabled)});
}

fn darwinMachine(h: *std.crypto.hash.Blake3) !void {
    var hostname: [256]u8 = undefined;
    if (std.c.gethostname(&hostname, hostname.len) != 0) return error.HostNameUnavailable;
    h.update(std.mem.sliceTo(&hostname, 0));
    h.update("\x00");
    // Darwin _SC_NPROCESSORS_CONF and _SC_NPROCESSORS_ONLN, distinct from
    // the number of workers the compiler can use.
    for ([_]c_int{ 57, 58, 72 }) |query| h.update(std.mem.asBytes(&std.c.sysconf(query)));
    if (builtin.cpu.arch != .aarch64) return;
    for ([_][:0]const u8{ "hw.optional.floatingpoint", "hw.optional.AdvSIMD", "hw.optional.arm.AdvSIMD", "hw.optional.armv8_crc32" }) |name| darwinFeature(h, name);
    // All feature probes in std_detect/src/detect/os/darwin/aarch64.rs.
    const features = "AES BF16 BTI CRC32 CSSC DIT DotProd DPB DPB2 ECV FCMA FHM FlagM FlagM2 FP16 FRINTTS HBC I8MM JSCVT " ++
        "LRCPC LRCPC2 LSE LSE2 MTE MTE2 PAuth PMULL RDM SB SHA1 SHA256 SHA3 SHA512 SME SME2 SME2p1 SME_B16B16 " ++
        "SME_F16F16 SME_F64F64 SME_I16I64 SSBS SVE_B16B16 WFxT";
    var it = std.mem.tokenizeScalar(u8, features, ' ');
    while (it.next()) |feature| {
        var buf: [64]u8 = undefined;
        darwinFeature(h, try std.fmt.bufPrintSentinel(&buf, "hw.optional.arm.FEAT_{s}", .{feature}, 0));
    }
}

/// What a test can depend on without naming it: the compiler, the system with its C library, the processor and the settings of Rust's runtime.
fn outside(a: A, io: Io, env: *const std.process.Environ.Map, program: S, goal: Goal) ![16]u8 {
    var h: std.crypto.hash.Blake3 = .init(.{});
    h.update(try Io.Dir.cwd().realPathFileAlloc(io, program, a));
    h.update("\x00");
    const own = try std.process.executablePathAlloc(io, a);
    h.update(@import("sources").version);
    h.update(std.mem.asBytes(&(try Io.Dir.cwd().statFile(io, own, .{})).size));
    h.update(std.mem.asBytes(&(try Io.Dir.cwd().statFile(io, own, .{})).mtime.nanoseconds));
    const u = std.posix.uname();
    inline for (.{ "sysname", "release", "version", "machine" }) |name| h.update(std.mem.sliceTo(&@field(u, name), 0));
    const cpu = @import("builtin").cpu;
    h.update(cpu.model.name);
    h.update(std.mem.asBytes(&@as(u64, std.heap.pageSize())));
    if (builtin.os.tag == .macos) try darwinMachine(&h);
    h.update(std.mem.asBytes(&@as(u64, std.Thread.getCpuCount() catch 0)));
    var it = env.iterator();
    var sum: [16]u8 = @splat(0);
    // The order of a map says nothing.
    while (it.next()) |e| if (std.mem.startsWith(u8, e.key_ptr.*, "RUST") or std.mem.startsWith(u8, e.key_ptr.*, "CARGO_")) {
        var one: std.crypto.hash.Blake3 = .init(.{});
        one.update(e.key_ptr.*);
        one.update("=");
        one.update(e.value_ptr.*);
        var part: [16]u8 = undefined;
        one.final(&part);
        for (&sum, part) |*x, y| x.* ^= y;
    };
    h.update(&sum);
    // Footprints describe the program before native optimization.
    if (goal != .build) h.update(@tagName(goal));
    var out: [16]u8 = undefined;
    h.final(&out);
    return out;
}

/// The name of the folder that a harness is told by: `library/test/src/unchanged.rs` reads `leave` there and writes `log`.
pub const variable = "BLAZE_TESTS";

/// Flags can disable learning without changing the world of a test.
pub fn tell(a: A, io: Io, program: S, selection: ?Plan, folder: S, retries: *const Retries) !void {
    const r = if (selection) |p| p.record else try read(a, io, program);
    if (!std.meta.eql(r.program, try stamp(io, program))) return error.MissingTestFootprint;
    var out: std.ArrayList(u8) = .empty;
    // The std of Windows gives a test no world of its own.
    if (builtin.os.tag != .windows) for (r.tests) |t| if (t.fixed) try out.print(a, "{s}\n", .{t.path});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = try std.fs.path.join(a, &.{ folder, "fixed" }), .data = out.items });
    out.clearRetainingCapacity();
    // A wait on shared memory (e.g. a static OnceLock) can otherwise need
    // a wake from a different world. Include real tests in the same group.
    var groups: std.AutoHashMapUnmanaged(u32, void) = .empty;
    for (r.tests) |t| if (t.fixed) if (t.group) |g| try groups.put(a, g, {});
    for (r.tests) |t| if (t.group) |g| {
        if (groups.contains(g)) try out.print(a, "{d} {s}\n", .{ g, t.path });
    };
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = try std.fs.path.join(a, &.{ folder, "groups" }), .data = out.items });
    out.clearRetainingCapacity();
    if (selection) |p| for (r.tests, p.leave) |t, leave| if (leave) try out.print(a, "{s}\n", .{t.path});
    if (retries.done.count() != 0) for (r.tests) |t| {
        if (retries.done.contains(t.path)) try out.print(a, "{s}\n", .{t.path});
    };
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = try std.fs.path.join(a, &.{ folder, "leave" }), .data = out.items });
}

/// After a run that nobody can read the results of, and that failed.
pub fn forget(a: A, io: Io, program: S) !void {
    var r = try read(a, io, program);
    r.passed = &.{};
    try write(a, io, program, r);
}

const Results = struct {
    ok: std.StringHashMapUnmanaged(void) = .empty,
    failed: bool = false,
};

fn results(a: A, io: Io, folder: S) !Results {
    const log = Io.Dir.cwd().readFileAlloc(io, try std.fs.path.join(a, &.{ folder, "log" }), a, .limited(256 << 20)) catch |err| if (err == error.FileNotFound) "" else return err;
    var out: Results = .{};
    var lines = std.mem.splitScalar(u8, log, '\n');
    // Text without an end of line may be half a name.
    while (lines.next()) |line| if (lines.index != null) {
        if (std.mem.startsWith(u8, line, "ok ")) try out.ok.put(a, line["ok ".len..], {});
        if (std.mem.startsWith(u8, line, "failed")) out.failed = true;
    };
    return out;
}

pub const Retries = struct {
    done: std.StringHashMapUnmanaged(void) = .empty,
    remaining: ?usize = null,
    failed: bool = false,

    /// Only the watchdog writes this name and exits 86. Each retry removes one
    /// fixed test. Its group cannot pass as a whole any more (Record.whole).
    pub fn retry(self: *Retries, a: A, io: Io, program: S, selection: ?Plan, folder: S) !?S {
        const name = Io.Dir.cwd().readFileAlloc(io, try std.fs.path.join(a, &.{ folder, "retry" }), a, .limited(1 << 20)) catch |err| return if (err == error.FileNotFound) null else err;
        const r = if (selection) |p| p.record else try read(a, io, program);
        if (!std.meta.eql(r.program, try stamp(io, program))) return error.MissingTestFootprint;
        const left = self.remaining orelse r.tests.len;
        if (left == 0) return null;
        for (r.tests, 0..) |*t, i| {
            if (!t.fixed or !std.mem.eql(u8, t.path, name)) continue;
            if (selection) |p| if (p.leave[i] or !p.takes[i]) return null;
            const ran = try results(a, io, folder);
            self.failed = self.failed or ran.failed;
            // Do not repeat completed independent side effects. No interrupted
            // attempt contributes a pass to the next invocation.
            if (selection != null) for (r.tests) |other| {
                if (!other.fixed and other.group == null and ran.ok.contains(other.path))
                    try self.done.put(a, other.path, {});
            };
            t.stalled();
            try write(a, io, program, r);
            self.remaining = left - 1;
            return name;
        }
        return null;
    }
};

/// Keeps what passed, also where another test failed or ended the program.
pub fn learn(a: A, io: Io, program: S, p: *const Plan, folder: S) !void {
    const ok = (try results(a, io, folder)).ok;
    var passed: std.array_hash_map.Auto([32]u8, Pass) = .empty;
    var hashes: std.StringHashMapUnmanaged(Snapshot) = .empty;
    const fresh = try a.alloc([]const answers.Question, p.leave.len);
    var index: usize = 0;
    @memset(fresh, &.{});
    const now = try a.alloc(bool, p.leave.len);
    for (now, p.record.tests, p.leave, fresh) |*to, t, leave, *inputs| {
        to.* = leave;
        if (!t.fixed) continue;
        defer index += 1;
        if (leave or t.outside != null or !ok.contains(t.path)) continue;
        inputs.* = observations(a, io, folder, index, &hashes, p) catch |err| {
            if (p.why) |w| {
                const reason: S = switch (err) {
                    error.UnknownProgram => "a program it started has no reusable footprint",
                    error.InheritedStream => "the program can inspect an inherited output stream",
                    error.FileNotFound => "the test world did not finish recording its threads, children or inputs",
                    else => @errorName(err),
                };
                try w.print("{s} runs again because {s}\n", .{ t.path, reason });
            }
            continue;
        };
        to.* = true;
    }
    // A part of a group says nothing: the others may be what makes it pass.
    for (p.record.tests, try p.record.whole(a, now), p.leave, fresh) |t, all, left, inputs| {
        if (all and !left) {
            const key = p.salted(t.key);
            try passed.put(a, key, .{ .key = key, .inputs = inputs });
        }
    }
    // One that passed before and now does not, with nothing changed, fails at times: it runs until it passes again.
    var failed: std.AutoHashMapUnmanaged([32]u8, void) = .empty;
    for (p.record.tests, p.takes, now) |t, ran, passes| if (ran and !passes) try failed.put(a, p.salted(t.key), {});
    const most = @max(kept.least, kept.each * p.record.tests.len);
    for (p.record.passed) |old| if (passed.count() < most and !failed.contains(old.key) and !passed.contains(old.key)) try passed.put(a, old.key, old);
    var r = p.record;
    r.passed = passed.values();
    try write(a, io, program, r);
}

test "rust.reuse a test program has a plan of what to leave out, but on Windows every test runs" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "program", .data = "x" });
    const file = try tmp.dir.realPathFileAlloc(t.io, "program", a);
    const tests = &[_]footprint.Test{.{ .path = "one", .key = @splat(1), .outside = null }};
    try note(a, t.io, file, tests);
    const env: std.process.Environ.Map = .init(a);
    const all = builtin.os.tag == .windows or try std.Thread.getCpuCount() == 1;
    const first = try plan(a, t.io, file, &.{}, &env, false, ".", .build);
    try t.expectEqual(all, first == null);
    const initial = first orelse return;
    var record = initial.record;
    record.passed = &.{.{ .key = initial.salted(record.tests[0].key), .inputs = &.{} }};
    try write(a, t.io, file, record);
    for ([_]Goal{ .speed, .size, .build }) |goal| {
        try note(a, t.io, file, tests);
        const next = (try plan(a, t.io, file, &.{}, &env, false, ".", goal)).?;
        try t.expectEqual(@intFromBool(goal == .build), next.left);
    }
}

// Serialize identical harnesses. A fresh directory beside the executable keeps
// temp_dir stable, including across filtered runs and changes in test order.
pub fn lock(a: A, io: Io, file: S) !Io.File {
    return Io.Dir.cwd().createFile(io, try std.mem.concat(a, u8, &.{ file, ".lock" }), .{ .truncate = false, .lock = .exclusive });
}

/// Windows gives a folder the rights of the one that it is in.
const private: Io.File.Permissions = if (builtin.os.tag == .windows) .default_dir else .fromMode(0o700);

pub fn room(a: A, io: Io, file: S) !S {
    const cwd = Io.Dir.cwd();
    const folder = try std.mem.concat(a, u8, &.{ file, ".world" });
    cwd.createDir(io, folder, private) catch |err| {
        if (err != error.PathAlreadyExists) return err;
        // Preserve any interrupted run, never adopt its inputs or temp files.
        var suffix: [16]u8 = undefined;
        io.random(&suffix);
        const stale = try std.fmt.allocPrint(a, "{s}.{s}", .{ folder, std.fmt.bytesToHex(suffix, .lower) });
        try cwd.rename(folder, cwd, stale, io);
        try cwd.createDir(io, folder, private);
    };
    return folder;
}

const Snapshot = struct { bytes: S, digest: [64]u8 };
fn field(r: *Io.Reader) !S {
    if (r.bufferedLen() < 4) return error.InvalidLog;
    const n = try r.takeInt(u32, .little);
    if (n > r.bufferedLen()) return error.InvalidLog;
    return r.take(n);
}

fn observations(a: A, io: Io, folder: S, index: usize, hashes: *std.StringHashMapUnmanaged(Snapshot), plan_: *const Plan) ![]const answers.Question {
    const name = try std.fmt.allocPrint(a, "{s}/inputs-{d}", .{ folder, index });
    const data = try Io.Dir.cwd().readFileAlloc(io, name, a, .limited(100 << 20));
    if (data.len == 0) return error.InvalidLog;
    var r = Io.Reader.fixed(data);
    var out: std.ArrayList(answers.Question) = .empty;
    while (true) {
        const kind = try r.takeByte();
        if (kind == 0) {
            if (r.seek != data.len) return error.InvalidLog;
            return out.items;
        }
        const missing = switch (try r.takeByte()) {
            0 => false,
            1 => true,
            else => return error.InvalidLog,
        };
        const given = try field(&r);
        const absolute = try field(&r);
        const bytes = try field(&r);
        if (!std.unicode.utf8ValidateSlice(given) or !std.unicode.utf8ValidateSlice(absolute)) return error.InvalidPath;
        var digest: [64]u8 = undefined;
        if (kind == 'i') {
            // The matching program question verifies the binary on replay.
            if (missing or bytes.len != 0 or !std.mem.eql(u8, given, absolute) or !plan_.programs.contains(absolute)) return error.UnknownProgram;
            if (plan_.inspects_streams.contains(absolute)) return error.InheritedStream;
            continue;
        }
        if (kind == 'p') {
            if (missing or bytes.len != 0 or !std.mem.eql(u8, given, absolute)) return error.InvalidLog;
            digest = plan_.programs.get(absolute) orelse return error.UnknownProgram;
        } else if (kind == 'f' and !missing) {
            const entry = try hashes.getOrPut(a, absolute);
            if (!entry.found_existing) entry.value_ptr.* = .{ .bytes = bytes, .digest = hash(bytes) };
            if (!std.mem.eql(u8, entry.value_ptr.bytes, bytes)) return error.ChangedFile;
            digest = entry.value_ptr.digest;
        } else digest = hash(bytes);
        try out.append(a, .{ .kind = kind, .given = given, .absolute = absolute, .missing = missing, .digest = digest });
    }
}

fn hash(bytes: S) [64]u8 {
    var digest: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
    return std.fmt.bytesToHex(digest, .lower);
}
