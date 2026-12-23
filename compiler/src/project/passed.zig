//! Which tests of a program need no run: each passed before with all that it can reach as it is now, and reaches nothing
//! outside the program (`mono/footprint.zig`). One file beside the test program, `NAME.passed`, with the tests of that
//! very program and the keys that passed, also of earlier ones, so a change that is taken back runs nothing.
//! Losing the file costs one run of the tests.
const std = @import("std");
const builtin = @import("builtin");
const footprint = @import("../rust/mono/footprint.zig");
const publication = @import("../store/publication.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const Key = footprint.Key;

const Record = struct {
    /// Of the program that `tests` are in.
    program: Stamp = .{},
    tests: []const Row = &.{},
    /// The newest come first.
    passed: []const [32]u8 = &.{},

    const Row = struct { path: S, key: [32]u8, outside: ?S = null, group: ?u32 = null };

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
    const text = Io.Dir.cwd().readFileAlloc(io, try path(a, program), a, .limited(256 << 20)) catch |err| return if (err == error.FileNotFound) .{} else err;
    return std.json.parseFromSliceLeaky(Record, a, text, .{}) catch |err| if (err == error.OutOfMemory) err else .{};
}
fn write(a: A, io: Io, program: S, r: Record) !void {
    var out: Io.Writer.Allocating = .init(a);
    try std.json.Stringify.value(r, .{}, &out.writer);
    try publication.write(io, Io.Dir.cwd(), try path(a, program), &.{out.written()}, .{ .kind = .data });
}

/// After a build wrote `program`.
pub fn note(a: A, io: Io, program: S, tests: []const footprint.Test) !void {
    const rows = try a.alloc(Record.Row, tests.len);
    for (rows, tests) |*to, t| to.* = .{ .path = t.path, .key = std.fmt.bytesToHex(t.key, .lower), .outside = t.outside, .group = t.group };
    try write(a, io, program, .{ .program = try stamp(io, program), .tests = rows, .passed = (try read(a, io, program)).passed });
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

/// Null where every test runs and nobody keeps what passed.
pub fn plan(a: A, io: Io, program: S, args: []const S, env: *const std.process.Environ.Map, rerun: bool) !?Plan {
    // `outside` cannot name that system's version, and no footprint was tried against its functions: every test runs.
    if (builtin.os.tag == .windows) return null;
    const filter = try Filter.of(a, args) orelse return null;
    // One thread for all tests has one copy of each thread-local for all of them.
    // With a backtrace the text of an error has the names and places of functions.
    if (env.get("RUST_BACKTRACE") != null or env.get("RUST_LIB_BACKTRACE") != null) return null;
    if (env.get("RUST_TEST_THREADS") != null or (std.Thread.getCpuCount() catch 1) == 1) return null;
    const r = try read(a, io, program);
    if (!std.meta.eql(r.program, try stamp(io, program))) return null;
    var p: Plan = .{ .record = r, .salt = try outside(a, io, env), .leave = &.{}, .takes = &.{} };
    var had: std.AutoHashMapUnmanaged([32]u8, void) = .empty;
    for (r.passed) |k| try had.put(a, k, {});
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

/// What a test can depend on without naming it: the compiler, the system with its C library, the processor and the settings of Rust's runtime.
fn outside(a: A, io: Io, env: *const std.process.Environ.Map) ![16]u8 {
    var h: std.crypto.hash.Blake3 = .init(.{});
    const own = try std.process.executablePathAlloc(io, a);
    h.update(@import("sources").version);
    h.update(std.mem.asBytes(&(try Io.Dir.cwd().statFile(io, own, .{})).size));
    h.update(std.mem.asBytes(&(try Io.Dir.cwd().statFile(io, own, .{})).mtime.nanoseconds));
    const u = std.posix.uname();
    inline for (.{ "sysname", "release", "version", "machine" }) |name| h.update(std.mem.sliceTo(&@field(u, name), 0));
    const cpu = @import("builtin").cpu;
    h.update(cpu.model.name);
    h.update(std.mem.asBytes(&@as(u64, std.Thread.getCpuCount() catch 0)));
    var it = env.iterator();
    var sum: [16]u8 = @splat(0);
    // The order of a map says nothing.
    while (it.next()) |e| if (std.mem.startsWith(u8, e.key_ptr.*, "RUST")) {
        var one: std.crypto.hash.Blake3 = .init(.{});
        one.update(e.key_ptr.*);
        one.update("=");
        one.update(e.value_ptr.*);
        var part: [16]u8 = undefined;
        one.final(&part);
        for (&sum, part) |*x, y| x.* ^= y;
    };
    h.update(&sum);
    var out: [16]u8 = undefined;
    h.final(&out);
    return out;
}

/// The name of the folder that a harness is told by: `library/test/src/unchanged.rs` reads `leave` there and writes `log`.
pub const variable = "BLAZE_TESTS";

/// Tells the harness in `folder` what to leave out.
pub fn tell(a: A, io: Io, p: *const Plan, folder: S) !void {
    var out: std.ArrayList(u8) = .empty;
    for (p.record.tests, p.leave) |t, leave| if (leave) try out.print(a, "{s}\n", .{t.path});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = try std.fs.path.join(a, &.{ folder, "leave" }), .data = out.items });
}

/// After a run that nobody can read the results of, and that failed.
pub fn forget(a: A, io: Io, program: S) !void {
    var r = try read(a, io, program);
    r.passed = &.{};
    try write(a, io, program, r);
}

/// Keeps what passed, also where another test failed or ended the program.
pub fn learn(a: A, io: Io, program: S, p: *const Plan, folder: S) !void {
    const log = Io.Dir.cwd().readFileAlloc(io, try std.fs.path.join(a, &.{ folder, "log" }), a, .limited(256 << 20)) catch |err| if (err == error.FileNotFound) "" else return err;
    var ok: std.StringHashMapUnmanaged(void) = .empty;
    var lines = std.mem.splitScalar(u8, log, '\n');
    // Text without an end of line may be half a name.
    while (lines.next()) |line| if (lines.index != null and std.mem.startsWith(u8, line, "ok ")) try ok.put(a, line["ok ".len..], {});
    var passed: std.array_hash_map.Auto([32]u8, void) = .empty;
    const now = try a.alloc(bool, p.leave.len);
    for (now, p.record.tests, p.leave) |*to, t, leave| to.* = t.outside == null and (leave or ok.contains(t.path));
    // A part of a group says nothing: the others may be what makes it pass.
    for (p.record.tests, try p.record.whole(a, now)) |t, all| if (all) try passed.put(a, p.salted(t.key), {});
    // One that passed before and now does not, with nothing changed, fails at times: it runs until it passes again.
    var failed: std.AutoHashMapUnmanaged([32]u8, void) = .empty;
    for (p.record.tests, p.takes, now) |t, ran, passes| if (ran and !passes) try failed.put(a, p.salted(t.key), {});
    const most = @max(kept.least, kept.each * p.record.tests.len);
    for (p.record.passed) |k| if (passed.count() < most and !failed.contains(k)) try passed.put(a, k, {});
    var r = p.record;
    r.passed = passed.keys();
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
    try note(a, t.io, file, &.{});
    const env: std.process.Environ.Map = .init(a);
    const all = builtin.os.tag == .windows or try std.Thread.getCpuCount() == 1;
    try t.expectEqual(all, try plan(a, t.io, file, &.{}, &env, false) == null);
}
