//! Which tests of a program need no run: each passed before with all that it can reach as it is now, and reaches
//! nothing outside the program (`mono/footprint.zig`). One file beside the test program, `NAME.passed`, with the tests
//! of that very program and the keys that passed, also of earlier ones, so a change that is taken back runs nothing.
//! Losing the file costs one run of the tests. For `zig build test -Dfilter="rust.check tests run again"`, point
//! BLAZE_STD at the pinned or edited library. Use at least two cores and unset RUST_BACKTRACE, RUST_LIB_BACKTRACE and
//! RUST_TEST_THREADS or reuse turns off.
const std = @import("std");
const builtin = @import("builtin");
const footprint = @import("../rust/mono/footprint.zig");
const Goal = @import("../codegen/native.zig").Goal;
const publication = @import("../store/publication.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const Key = footprint.Key;

const answers = @import("answers.zig");
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const StringHashMapUnmanaged = std.StringHashMapUnmanaged;
const crypto = std.crypto;
const fmt = std.fmt;
const fs = std.fs;
const json = std.json;
const mem = std.mem;
const meta = std.meta;
const process = std.process;
const crate = @import("../rust/names/crate.zig");
const Pass = struct { key: [32]u8, inputs: []const answers.Question };

const Record = struct {
    /// Of the program that `tests` are in.
    program: Stamp = .{},
    tests: []Row = &.{},
    /// The newest come first.
    passed: []const Pass = &.{},

    const Row = struct {
        path: S,
        ignored: ?bool = null,
        key: [32]u8,
        fixed: bool,
        outside: ?S = null,
        group: ?u32 = null,
        watchdog: bool = false,
        streams: bool = true,
        unread: bool = false,

        fn stalled(t: *Row) void {
            t.fixed = false;
            t.outside = "the fixed scheduler could not safely switch threads, so this test needs the system scheduler";
            t.watchdog = true;
        }
    };

    /// By test, whether it and all of its group are in `these`.
    fn whole(r: Record, a: A, these: []const bool) ![]const bool {
        var broken: AutoHashMapUnmanaged(u32, void) = .empty;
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
    return mem.concat(a, u8, &.{ program, ".passed" });
}

fn stamp(io: Io, program: S) !Stamp {
    const s = try Io.Dir.cwd().statFile(io, program, .{});
    return .{ .size = s.size, .mtime = @truncate(s.mtime.nanoseconds), .inode = @intCast(s.inode) };
}

/// A record that nobody can read is none.
fn read(a: A, io: Io, program: S) !Record {
    const text = try publication.read(io, Io.Dir.cwd(), try path(a, program), a, .@"1") orelse return .{};
    return json.parseFromSliceLeaky(Record, a, text, .{}) catch |err| if (err == error.OutOfMemory) err else .{};
}

fn write(a: A, io: Io, program: S, r: Record) !void {
    var out: Io.Writer.Allocating = .init(a);
    try json.Stringify.value(r, .{}, &out.writer);
    try publication.write(io, Io.Dir.cwd(), try path(a, program), &.{out.written()}, .{ .kind = .data });
}

pub fn explainProgram(a: A, io: Io, program: S, w: *Io.Writer) !void {
    const record = try read(a, io, program);
    if (record.tests.len != 1 or !meta.eql(record.program, try stamp(io, program))) return;
    if (record.tests[0].outside) |why|
        try w.print("tests that start {s} run every time because {s}\n", .{ fs.path.basename(program), why });
}

fn rowsOf(
    a: A,
    old: Record,
    tests: []const footprint.Test,
    cases: ?[]const crate.Case,
) ![]Record.Row {
    var stalled: AutoHashMapUnmanaged([32]u8, void) = .empty;
    for (old.tests) |t| if (t.watchdog) try stalled.put(a, t.key, {});
    var before: StringHashMapUnmanaged(Record.Row) = .empty;
    for (old.tests) |t| if (t.watchdog) try before.put(a, t.path, t);
    const rows = try a.alloc(Record.Row, tests.len);
    if (cases) |all| if (all.len != tests.len) return error.MissingTestFootprint;
    for (rows, tests, 0..) |*to, t, i| {
        to.* = .{
            .path = t.path,
            .key = fmt.bytesToHex(t.key, .lower),
            .fixed = t.fixed,
            .outside = t.outside,
            .group = t.group,
            .streams = t.streams,
            .unread = t.unread,
        };
        // The next one who reads it still has to know that it stalled.
        if (t.unread) {
            if (before.get(t.path)) |row| {
                to.key = row.key;
                to.watchdog = true;
            }
        }
        if (cases) |all| {
            if (!mem.eql(u8, all[i].path, t.path)) return error.MissingTestFootprint;
            to.ignored = all[i].ignored;
        }
        if (t.fixed and stalled.contains(to.key)) to.stalled();
    }
    return rows;
}

/// After a build wrote `program`.
pub fn note(
    a: A,
    io: Io,
    program: S,
    tests: []const footprint.Test,
    cases: ?[]const crate.Case,
) !void {
    const old = try read(a, io, program);
    const rows = try rowsOf(a, old, tests, cases);
    try write(a, io, program, .{ .program = try stamp(io, program), .tests = rows, .passed = old.passed });
}

/// The words after `--`, if a test does the same with them as without. Others may give two tests one thread or show
/// what they print.
pub const Filter = struct {
    words: []const S,
    exact: bool,

    pub fn of(a: A, args: []const S) !?Filter {
        var words: std.ArrayList(S) = .empty;
        var exact = false;
        for (args) |arg| {
            if (mem.eql(u8, arg, "--exact")) {
                exact = true;
            } else if (mem.startsWith(u8, arg, "-")) {
                return null;
            } else {
                try words.append(a, arg);
            }
        }
        return .{ .words = words.items, .exact = exact };
    }

    /// As `filter_tests` of the library's `test`.
    pub fn takes(f: Filter, name: S) bool {
        if (f.words.len == 0) return true;
        for (f.words) |w| if (if (f.exact) mem.eql(u8, w, name) else mem.find(u8, name, w) != null) return true;
        return false;
    }
};

pub const Plan = struct {
    record: Record,
    programs: answers.Programs = .empty,
    inspects_streams: StringHashMapUnmanaged(void) = .empty,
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
        var h: crypto.hash.Blake3 = .init(.{});
        h.update(&p.salt);
        h.update(&key);
        var out: [16]u8 = undefined;
        h.final(&out);
        return fmt.bytesToHex(out, .lower);
    }
};

/// A cached harness needs its footprint even when every test runs. `select`: the tests that are to run, or null for
/// all.
pub fn ready(a: A, io: Io, programs: []const S, select: ?Filter) !bool {
    for (programs) |program| {
        const r = try read(a, io, program);
        if (!meta.eql(r.program, try stamp(io, program))) return false;
        for (r.tests) |t| {
            if (t.ignored == null or t.unread and (select == null or select.?.takes(t.path))) return false;
        }
    }
    return true;
}

fn reusableEnv(env: *const process.Environ.Map) bool {
    // One thread for all tests has one copy of each thread-local for all of them.
    // With a backtrace the text of an error has the names and places of functions.
    if (env.get("RUST_BACKTRACE") != null or env.get("RUST_LIB_BACKTRACE") != null) return false;
    if (env.get("RUST_TEST_THREADS") != null or (std.Thread.getCpuCount() catch 1) == 1) return false;
    return true;
}

fn touchesPath(candidate: S, target: S, is_dir: bool) bool {
    if (!mem.startsWith(u8, candidate, target)) return false;
    if (candidate.len == target.len) return true;
    return if (is_dir)
        candidate[target.len] == '/' or candidate[target.len] == '\\'
    else
        candidate[target.len] == '.';
}

fn planRecord(
    a: A,
    io: Io,
    program: S,
    r: Record,
    filter: Filter,
    env: *const process.Environ.Map,
    rerun: bool,
    package: S,
    goal: Goal,
    allow_inputs: bool,
    exclude_program: ?S,
    exclude_dir: ?S,
) !Plan {
    var p: Plan = .{ .record = r, .salt = try outside(a, io, env, program, goal), .leave = &.{}, .takes = &.{} };
    var had: AutoHashMapUnmanaged([32]u8, void) = .empty;
    var replay: answers.Replay = .{ .a = a, .io = io, .root = try Io.Dir.cwd().realPathFileAlloc(io, package, a) };
    var programs = env.iterator();
    while (programs.next()) |entry| {
        if (!mem.startsWith(u8, entry.key_ptr.*, @import("../rust/package/units.zig").program_env)) continue;
        // An unreadable program prevents reuse of just the tests that started it.
        const child = try read(a, io, entry.value_ptr.*);
        if (child.tests.len != 1 or
            !child.tests[0].fixed or
            !meta.eql(child.program, stamp(io, entry.value_ptr.*) catch continue))
        {
            continue;
        }
        if (child.tests[0].streams) try p.inspects_streams.put(a, entry.value_ptr.*, {});
        replay.program(entry.value_ptr.*) catch |err| if (err == error.OutOfMemory) return err;
    }
    p.programs = replay.programs;
    for (r.passed) |pass| {
        if (!allow_inputs and pass.inputs.len != 0) continue;
        for (pass.inputs) |q| {
            if (exclude_program) |skip_path| if (touchesPath(q.absolute, skip_path, false)) break;
            if (exclude_dir) |skip_dir| if (touchesPath(q.absolute, skip_dir, true)) break;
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

/// Before native codegen and linking: the count of matched tests when at least one matches and every matched test has
/// a valid cached pass for its fresh footprint, or null when the harness must be built and run. Does not mutate disk.
/// When `allow_inputs` is false (an earlier suite will run and may mutate files), only pure passes with no recorded
/// inputs are accepted. Passes whose recorded inputs touch `program` or `exclude_dir` (e.g. sibling harnesses in
/// `target/blaze/.../deps`) are never short-circuited.
pub fn unchanged(
    a: A,
    io: Io,
    program: S,
    tests: []const footprint.Test,
    cases: []const crate.Case,
    filter: Filter,
    env: *const process.Environ.Map,
    package: S,
    goal: Goal,
    allow_inputs: bool,
    exclude_dir: ?S,
) !?usize {
    // `outside` cannot name that system's version, and no footprint was tried against its functions: every test runs.
    if (comptime builtin.os.tag == .windows) return null;
    if (!reusableEnv(env)) return null;
    const guard = try lock(a, io, program);
    defer guard.close(io);
    const old = try read(a, io, program);
    if (old.passed.len == 0) return null;
    const real_program = Io.Dir.cwd().realPathFileAlloc(io, program, a) catch |err|
        return if (err == error.FileNotFound) null else err;
    const real_exclude_dir: ?S = if (exclude_dir) |dir|
        Io.Dir.cwd().realPathFileAlloc(io, dir, a) catch |err|
            if (err == error.FileNotFound) null else return err
    else
        null;
    const rows = try rowsOf(a, old, tests, cases);
    const p = try planRecord(
        a,
        io,
        program,
        .{ .tests = rows, .passed = old.passed },
        filter,
        env,
        false,
        package,
        goal,
        allow_inputs,
        real_program,
        real_exclude_dir,
    );
    return if (p.left != 0 and p.rest == 0) p.left else null;
}

/// Null where every test runs and nobody keeps what passed.
pub fn plan(
    a: A,
    io: Io,
    program: S,
    args: []const S,
    env: *const process.Environ.Map,
    rerun: bool,
    package: S,
    goal: Goal,
) !?Plan {
    // `outside` cannot name that system's version, and no footprint was tried against its functions: every test runs.
    if (comptime builtin.os.tag == .windows) return null;
    if (!reusableEnv(env)) return null;
    const filter = try Filter.of(a, args) orelse return null;
    const r = try read(a, io, program);
    if (!meta.eql(r.program, try stamp(io, program))) return null;
    return try planRecord(a, io, program, r, filter, env, rerun, package, goal, true, null, null);
}

// Use the same four-byte buffer and failure result as Darwin's std_detect.
fn darwinFeature(h: *crypto.hash.Blake3, name: [:0]const u8) void {
    var value: i32 = 0;
    var len: usize = @sizeOf(i32);
    const enabled = std.c.sysctlbyname(name, &value, &len, null, 0) == 0 and value != 0;
    h.update(&.{@intFromBool(enabled)});
}

fn darwinMachine(h: *crypto.hash.Blake3) !void {
    var hostname: [256]u8 = undefined;
    if (std.c.gethostname(&hostname, hostname.len) != 0) return error.HostNameUnavailable;
    h.update(mem.sliceTo(&hostname, 0));
    h.update("\x00");
    // Darwin _SC_NPROCESSORS_CONF and _SC_NPROCESSORS_ONLN, distinct from
    // the number of workers the compiler can use.
    for ([_]c_int{ 57, 58, 72 }) |query| h.update(mem.asBytes(&std.c.sysconf(query)));
    if (builtin.cpu.arch != .aarch64) return;
    for ([_][:0]const u8{
        "hw.optional.floatingpoint", "hw.optional.AdvSIMD", "hw.optional.arm.AdvSIMD",
        "hw.optional.armv8_crc32",
    }) |name| {
        darwinFeature(h, name);
    }
    // All feature probes in std_detect/src/detect/os/darwin/aarch64.rs.
    const features =
        "AES BF16 BTI CRC32 CSSC DIT DotProd DPB DPB2 ECV FCMA FHM FlagM FlagM2 FP16 FRINTTS HBC I8MM JSCVT " ++
        "LRCPC LRCPC2 LSE LSE2 MTE MTE2 PAuth PMULL RDM SB SHA1 SHA256 SHA3 SHA512 SME SME2 SME2p1 SME_B16B16 " ++
        "SME_F16F16 SME_F64F64 SME_I16I64 SSBS SVE_B16B16 WFxT";
    var it = mem.tokenizeScalar(u8, features, ' ');
    while (it.next()) |feature| {
        var buf: [64]u8 = undefined;
        darwinFeature(h, try fmt.bufPrintSentinel(&buf, "hw.optional.arm.FEAT_{s}", .{feature}, 0));
    }
}

/// What a test can depend on without naming it: the compiler, the system with its C library, the processor and the
/// settings of Rust's runtime.
fn outside(a: A, io: Io, env: *const process.Environ.Map, program: S, goal: Goal) ![16]u8 {
    var h: crypto.hash.Blake3 = .init(.{});
    h.update(try Io.Dir.cwd().realPathFileAlloc(io, program, a));
    h.update("\x00");
    const own = try process.executablePathAlloc(io, a);
    h.update(@import("sources").version);
    h.update(mem.asBytes(&(try Io.Dir.cwd().statFile(io, own, .{})).size));
    h.update(mem.asBytes(&(try Io.Dir.cwd().statFile(io, own, .{})).mtime.nanoseconds));
    const u = std.posix.uname();
    inline for (.{ "sysname", "release", "version", "machine" }) |name| h.update(mem.sliceTo(&@field(u, name), 0));
    const cpu = builtin.cpu;
    h.update(cpu.model.name);
    h.update(mem.asBytes(&@as(u64, std.heap.pageSize())));
    if (builtin.os.tag == .macos) try darwinMachine(&h);
    h.update(mem.asBytes(&@as(u64, std.Thread.getCpuCount() catch 0)));
    var it = env.iterator();
    var sum: [16]u8 = @splat(0);
    // The order of a map says nothing.
    while (it.next()) |e| {
        if (mem.startsWith(u8, e.key_ptr.*, "RUST") or mem.startsWith(u8, e.key_ptr.*, "CARGO_")) {
            var one: crypto.hash.Blake3 = .init(.{});
            one.update(e.key_ptr.*);
            one.update("=");
            one.update(e.value_ptr.*);
            var part: [16]u8 = undefined;
            one.final(&part);
            for (&sum, part) |*x, y| x.* ^= y;
        }
    }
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
    if (!meta.eql(r.program, try stamp(io, program))) return error.MissingTestFootprint;
    var out: std.ArrayList(u8) = .empty;
    // The std of Windows gives a test no world of its own.
    if (builtin.os.tag != .windows) for (r.tests) |t| if (t.fixed) try out.print(a, "{s}\n", .{t.path});
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = try fs.path.join(a, &.{ folder, "fixed" }), .data = out.items });
    out.clearRetainingCapacity();
    // A wait on shared memory (e.g. a static OnceLock) can otherwise need
    // a wake from a different world. Include real tests in the same group.
    var groups: AutoHashMapUnmanaged(u32, void) = .empty;
    for (r.tests) |t| if (t.fixed) if (t.group) |g| try groups.put(a, g, {});
    for (r.tests) |t| {
        if (t.group) |g| {
            if (groups.contains(g)) try out.print(a, "{d} {s}\n", .{ g, t.path });
        }
    }
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = try fs.path.join(a, &.{ folder, "groups" }), .data = out.items });
    out.clearRetainingCapacity();
    if (selection) |p| for (r.tests, p.leave) |t, leave| if (leave) try out.print(a, "{s}\n", .{t.path});
    if (retries.done.count() != 0) {
        for (r.tests) |t| {
            if (retries.done.contains(t.path)) try out.print(a, "{s}\n", .{t.path});
        }
    }
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = try fs.path.join(a, &.{ folder, "leave" }), .data = out.items });
}

/// After a run that nobody can read the results of, and that failed.
pub fn forget(a: A, io: Io, program: S) !void {
    var r = try read(a, io, program);
    r.passed = &.{};
    try write(a, io, program, r);
}

const Results = struct {
    ok: StringHashMapUnmanaged(void) = .empty,
    failed: bool = false,
};

fn readLog(a: A, io: Io, folder: S) !S {
    return Io.Dir.cwd().readFileAlloc(io, try fs.path.join(a, &.{ folder, "log" }), a, .limited(256 << 20)) catch |err|
        if (err == error.FileNotFound) "" else return err;
}

fn results(a: A, io: Io, folder: S) !Results {
    const log = try readLog(a, io, folder);
    var out: Results = .{};
    var lines = mem.splitScalar(u8, log, '\n');
    // Text without an end of line may be half a name.
    while (lines.next()) |line| {
        if (lines.index != null) {
            if (mem.startsWith(u8, line, "ok ")) try out.ok.put(a, line["ok ".len..], {});
            if (mem.startsWith(u8, line, "failed")) out.failed = true;
        }
    }
    return out;
}

/// One inventory of the selected native harnesses. A listed_summary proves
/// discovery only. Consumers need a final finished event with complete=true.
pub const Inventory = struct {
    out: *Io.Writer,
    suites: []const Record,
    filter: Filter,
    complete: bool = true,
    listed: usize = 0,
    reported: usize = 0,

    fn emit(self: *const Inventory, row: anytype) !void {
        try json.Stringify.value(row, .{}, self.out);
        try self.out.writeByte('\n');
    }

    pub fn open(a: A, io: Io, files: []const S, args: []const S, out: *Io.Writer, list: bool) !Inventory {
        const filter = try Filter.of(a, args) orelse return error.InventoryRequiresNameFilters;
        const suites = try a.alloc(Record, files.len);
        var inv: Inventory = .{ .out = out, .filter = filter, .suites = suites };
        try inv.emit(.{ .event = "inventory", .version = 1, .list_only = list });
        for (files, suites, 0..) |file, *r, i| {
            r.* = try read(a, io, file);
            try inv.verify(io, file, i);
            const before = inv.listed;
            for (r.tests) |t| {
                if (!filter.takes(t.path)) continue;
                const ignored = t.ignored orelse return error.MissingTestFootprint;
                try inv.emit(.{ .event = "listed", .suite = file, .name = t.path, .ignored = ignored });
                inv.listed += 1;
            }
            if (before == inv.listed) try inv.emit(.{ .event = "empty_suite", .suite = file, .filtered = r.tests.len });
        }
        try inv.emit(.{ .event = "listed_summary", .suites = files.len, .tests = inv.listed });
        try out.flush();
        return inv;
    }

    pub fn verify(self: *const Inventory, io: Io, file: S, i: usize) !void {
        if (!meta.eql(self.suites[i].program, try stamp(io, file))) return error.MissingTestFootprint;
    }

    const Outcome = enum { ok, failed, ignored, kept };

    /// Use only complete harness log lines. A process exit alone cannot
    /// supply a verdict for an individual test.
    pub fn report(self: *Inventory, a: A, io: Io, file: S, i: usize, selection: ?Plan, folder: ?S, verdict: u8) !void {
        try self.verify(io, file, i);
        const tests = self.suites[i].tests;
        if (selection) |p| {
            if (p.leave.len != tests.len) return error.MissingTestFootprint;
            for (p.record.tests, tests) |ran, listed| {
                if (!mem.eql(u8, ran.path, listed.path)) return error.MissingTestFootprint;
            }
        }
        var observed: StringHashMapUnmanaged(Outcome) = .empty;
        if (folder) |dir| {
            var lines = mem.splitScalar(u8, try readLog(a, io, dir), '\n');
            while (lines.next()) |line| {
                if (lines.index == null) {
                    if (line.len != 0) self.complete = false;
                    break;
                }
                const split = mem.findScalarLast(u8, line, ' ') orelse {
                    self.complete = false;
                    continue;
                };
                const label = line[0..split];
                const outcome: Outcome = if (mem.eql(u8, label, "ok"))
                    .ok
                else if (mem.eql(u8, label, "failed") or mem.startsWith(u8, label, "failed: "))
                    .failed
                else if (mem.eql(u8, label, "ignored") or mem.startsWith(u8, label, "ignored: "))
                    .ignored
                else {
                    self.complete = false;
                    continue;
                };
                const prior = try observed.fetchPut(a, line[split + 1 ..], outcome);
                if (prior != null) self.complete = false;
            }
        }
        var failed = false;
        for (tests, 0..) |t, index| {
            if (!self.filter.takes(t.path)) continue;
            const outcome: Outcome = if (selection != null and selection.?.leave[index])
                .kept
            else
                (observed.fetchRemove(t.path) orelse continue).value;
            if ((outcome == .ignored) != t.ignored.?) self.complete = false;
            failed = failed or outcome == .failed;
            try self.emit(.{ .event = "result", .suite = file, .name = t.path, .outcome = @tagName(outcome) });
            self.reported += 1;
        }
        if (observed.count() != 0 or verdict != (if (failed) @as(u8, 101) else 0)) self.complete = false;
        try self.emit(.{ .event = "suite_finished", .suite = file, .status = verdict });
        try self.out.flush();
    }

    pub fn finish(self: *const Inventory, status: u8, list: bool) !void {
        const complete = self.complete and (list or self.reported == self.listed);
        try self.emit(.{ .event = "finished", .status = status, .results = self.reported, .complete = complete });
        try self.out.flush();
    }
};

test "rust.check test inventory keeps selection, ignored and cached tests and detects interruptions" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const files = [_]S{ try fs.path.join(a, &.{ dir, "empty" }), try fs.path.join(a, &.{ dir, "integration" }) };
    for (files) |file| try Io.Dir.cwd().writeFile(t.io, .{ .sub_path = file, .data = "a" });
    try note(a, t.io, files[0], &.{}, &.{});
    try note(a, t.io, files[1], &.{
        .{ .path = "old", .key = @splat(1), .outside = null },
        .{ .path = "pending", .key = @splat(2), .outside = null },
        .{ .path = "fresh", .key = @splat(3), .outside = null },
    }, &.{
        .{ .path = "old", .how = "", .ignored = false },
        .{ .path = "pending", .how = "", .ignored = true },
        .{ .path = "fresh", .how = "", .ignored = false },
    });
    var listing: Io.Writer.Allocating = .init(a);
    const alone = try Inventory.open(a, t.io, &files, &.{}, &listing.writer, true);
    try alone.finish(0, true);
    try t.expectEqual(3, alone.listed);
    try t.expect(mem.find(u8, listing.written(), "\"empty_suite\"") != null);
    try t.expect(mem.find(u8, listing.written(), "\"ignored\":true") != null);
    var filtered: Io.Writer.Allocating = .init(a);
    try t.expectEqual(1, (try Inventory.open(a, t.io, &files, &.{ "--exact", "old" }, &filtered.writer, true)).listed);
    try t.expectError(
        error.InventoryRequiresNameFilters,
        Inventory.open(a, t.io, &files, &.{"--skip"}, &filtered.writer, true),
    );
    for ([_]S{
        "ok fresh\n",
        "failed fresh\n",
        "ok fresh",
    }, [_]u8{ 0, 101, 0 }, [_]bool{ true, true, false }) |last, code, complete| {
        var out: Io.Writer.Allocating = .init(a);
        var inv = try Inventory.open(a, t.io, &files, &.{}, &out.writer, false);
        var listed = mem.tokenizeScalar(u8, listing.written(), '\n');
        var combined = mem.tokenizeScalar(u8, out.written(), '\n');
        _ = listed.next();
        _ = combined.next();
        while (combined.next()) |line| try t.expectEqualStrings(listed.next().?, line);
        try t.expect(mem.find(u8, out.written(), "\"finished\"") == null);
        const selected: Plan = .{
            .record = inv.suites[1],
            .salt = @splat(0),
            .leave = &.{ true, false, false },
            .takes = &.{ true, true, true },
        };
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "log",
            .data = try mem.concat(a, u8, &.{ "ignored: pending fix pending\n", last }),
        });
        try inv.report(a, t.io, files[0], 0, null, null, 0);
        try inv.report(a, t.io, files[1], 1, selected, dir, code);
        try inv.finish(code, false);
        try t.expect(mem.find(u8, out.written(), "\"kept\"") != null);
        try t.expectEqual(@as(usize, if (complete) 3 else 2), inv.reported);
        var lines = mem.tokenizeScalar(u8, out.written(), '\n');
        var finished = false;
        while (lines.next()) |line| {
            const row = try json.parseFromSliceLeaky(json.Value, a, line, .{});
            if (!mem.eql(u8, row.object.get("event").?.string, "finished")) continue;
            try t.expectEqual(complete, row.object.get("complete").?.bool);
            try t.expectEqual(@as(i64, code), row.object.get("status").?.integer);
            finished = true;
        }
        try t.expect(finished);
    }
    try tmp.dir.writeFile(t.io, .{ .sub_path = "integration", .data = "changed" });
    try t.expectError(error.MissingTestFootprint, alone.verify(t.io, files[1], 1));
}

pub const Retries = struct {
    done: StringHashMapUnmanaged(void) = .empty,
    remaining: ?usize = null,
    failed: bool = false,

    /// Only the watchdog writes this name and exits 86. Each retry removes one
    /// fixed test. Its group cannot pass as a whole any more (Record.whole).
    pub fn retry(self: *Retries, a: A, io: Io, program: S, selection: ?Plan, folder: S) !?S {
        const name = Io.Dir.cwd().readFileAlloc(
            io,
            try fs.path.join(a, &.{ folder, "retry" }),
            a,
            .limited(1 << 20),
        ) catch |err| return if (err == error.FileNotFound) null else err;
        const r = if (selection) |p| p.record else try read(a, io, program);
        if (!meta.eql(r.program, try stamp(io, program))) return error.MissingTestFootprint;
        const left = self.remaining orelse r.tests.len;
        if (left == 0) return null;
        for (r.tests, 0..) |*t, i| {
            if (!t.fixed or !mem.eql(u8, t.path, name)) continue;
            if (selection) |p| if (p.leave[i] or !p.takes[i]) return null;
            const ran = try results(a, io, folder);
            self.failed = self.failed or ran.failed;
            // Do not repeat completed independent side effects. No interrupted
            // attempt contributes a pass to the next invocation.
            if (selection != null) {
                for (r.tests) |other| {
                    if (!other.fixed and other.group == null and ran.ok.contains(other.path))
                        try self.done.put(a, other.path, {});
                }
            }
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
    var hashes: StringHashMapUnmanaged(Snapshot) = .empty;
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
    var failed: AutoHashMapUnmanaged([32]u8, void) = .empty;
    for (p.record.tests, p.takes, now) |t, ran, passes| if (ran and !passes) try failed.put(a, p.salted(t.key), {});
    const most = @max(kept.least, kept.each * p.record.tests.len);
    for (p.record.passed) |old| {
        if (passed.count() < most and !failed.contains(old.key) and !passed.contains(old.key)) {
            try passed.put(a, old.key, old);
        }
    }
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
    try note(a, t.io, file, tests, null);
    const env: process.Environ.Map = .init(a);
    const all = builtin.os.tag == .windows or try std.Thread.getCpuCount() == 1;
    const first = try plan(a, t.io, file, &.{}, &env, false, ".", .build);
    try t.expectEqual(all, first == null);
    const initial = first orelse return;
    var record = initial.record;
    record.passed = &.{.{ .key = initial.salted(record.tests[0].key), .inputs = &.{} }};
    try write(a, t.io, file, record);
    for ([_]Goal{ .speed, .size, .build }) |goal| {
        try note(a, t.io, file, tests, null);
        const next = (try plan(a, t.io, file, &.{}, &env, false, ".", goal)).?;
        try t.expectEqual(@intFromBool(goal == .build), next.left);
    }
    // `unchanged` proves reuse directly from fresh footprints without mutating disk.
    const two_tests = &[_]footprint.Test{
        .{ .path = "one", .key = @splat(1), .outside = null, .fixed = true },
        .{ .path = "two", .key = @splat(2), .outside = null, .fixed = true },
    };
    const two_cases = &[_]crate.Case{
        .{ .path = "one", .how = "", .ignored = false },
        .{ .path = "two", .how = "", .ignored = false },
    };
    try note(a, t.io, file, two_tests, two_cases);
    const before_stamp = try stamp(t.io, file);
    const before_passed = try Io.Dir.cwd().readFileAlloc(t.io, try path(a, file), a, .limited(1 << 20));
    // `two` changed footprint, `one` did not.
    const edited = &[_]footprint.Test{
        .{ .path = "one", .key = @splat(1), .outside = null, .fixed = true },
        .{ .path = "two", .key = @splat(9), .outside = null, .fixed = true },
    };
    const only_one: Filter = .{ .words = &.{"one"}, .exact = true };
    const only_two: Filter = .{ .words = &.{"two"}, .exact = true };
    const none: Filter = .{ .words = &.{"missing"}, .exact = true };
    try t.expectEqual(
        @as(?usize, 1),
        try unchanged(a, t.io, file, edited, two_cases, only_one, &env, ".", .build, true, null),
    );
    try t.expectEqual(
        @as(?usize, 1),
        try unchanged(a, t.io, file, edited, two_cases, only_one, &env, ".", .build, false, null),
    );
    try t.expectEqual(
        @as(?usize, null),
        try unchanged(a, t.io, file, edited, two_cases, only_two, &env, ".", .build, true, null),
    );
    try t.expectEqual(
        @as(?usize, null),
        try unchanged(a, t.io, file, edited, two_cases, none, &env, ".", .build, true, null),
    );
    try t.expectEqual(
        @as(?usize, null),
        try unchanged(a, t.io, file, edited, two_cases, only_one, &env, ".", .speed, true, null),
    );
    // Outside effect prevents short-circuiting.
    const impure = &[_]footprint.Test{
        .{ .path = "one", .key = @splat(1), .outside = "it reads the clock", .fixed = false },
        .{ .path = "two", .key = @splat(9), .outside = null, .fixed = true },
    };
    try t.expectEqual(
        @as(?usize, null),
        try unchanged(a, t.io, file, impure, two_cases, only_one, &env, ".", .build, true, null),
    );
    try t.expectEqualDeep(before_stamp, try stamp(t.io, file));
    try t.expectEqualStrings(
        before_passed,
        try Io.Dir.cwd().readFileAlloc(t.io, try path(a, file), a, .limited(1 << 20)),
    );
    // Passes with recorded file inputs cannot short-circuit when an earlier suite runs or when they observe any
    // harness in `exclude_dir` (or `program` itself).
    try tmp.dir.createDirPath(t.io, "deps");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "deps/other", .data = "bin" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "fixture", .data = "ok" });
    const deps_dir = try tmp.dir.realPathFileAlloc(t.io, "deps", a);
    const other_bin = try tmp.dir.realPathFileAlloc(t.io, "deps/other", a);
    const fixture = try tmp.dir.realPathFileAlloc(t.io, "fixture", a);
    const dir_path = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var with_fixture = try read(a, t.io, file);
    with_fixture.passed = &.{.{
        .key = initial.salted(with_fixture.tests[0].key),
        .inputs = &.{.{ .kind = 'f', .given = "fixture", .absolute = fixture, .missing = false, .digest = hash("ok") }},
    }};
    try write(a, t.io, file, with_fixture);
    try t.expectEqual(
        @as(?usize, 1),
        try unchanged(a, t.io, file, edited, two_cases, only_one, &env, dir_path, .build, true, deps_dir),
    );
    try t.expectEqual(
        @as(?usize, null),
        try unchanged(a, t.io, file, edited, two_cases, only_one, &env, dir_path, .build, false, deps_dir),
    );
    with_fixture.passed = &.{.{
        .key = initial.salted(with_fixture.tests[0].key),
        .inputs = &.{.{
            .kind = 'f',
            .given = "deps/other",
            .absolute = other_bin,
            .missing = false,
            .digest = hash("bin"),
        }},
    }};
    try write(a, t.io, file, with_fixture);
    try t.expectEqual(
        @as(?usize, null),
        try unchanged(a, t.io, file, edited, two_cases, only_one, &env, dir_path, .build, true, deps_dir),
    );
    with_fixture.passed = &.{.{
        .key = initial.salted(with_fixture.tests[0].key),
        .inputs = &.{.{ .kind = 'f', .given = "program", .absolute = file, .missing = false, .digest = hash("x") }},
    }};
    try write(a, t.io, file, with_fixture);
    try t.expectEqual(
        @as(?usize, null),
        try unchanged(a, t.io, file, edited, two_cases, only_one, &env, dir_path, .build, true, deps_dir),
    );
}

// Serialize identical harnesses. A fresh directory beside the executable keeps
// temp_dir stable, including across filtered runs and changes in test order.
pub fn lock(a: A, io: Io, file: S) !Io.File {
    return Io.Dir.cwd().createFile(io, try mem.concat(a, u8, &.{ file, ".lock" }), .{
        .truncate = false,
        .lock = .exclusive,
    });
}

/// Windows gives a folder the rights of the one that it is in.
const private: Io.File.Permissions = if (builtin.os.tag == .windows) .default_dir else .fromMode(0o700);

pub fn room(a: A, io: Io, file: S) !S {
    const cwd = Io.Dir.cwd();
    const folder = try mem.concat(a, u8, &.{ file, ".world" });
    cwd.createDir(io, folder, private) catch |err| {
        if (err != error.PathAlreadyExists) return err;
        // Preserve any interrupted run, never adopt its inputs or temp files.
        var suffix: [16]u8 = undefined;
        io.random(&suffix);
        const stale = try fmt.allocPrint(a, "{s}.{s}", .{ folder, fmt.bytesToHex(suffix, .lower) });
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

fn observations(
    a: A,
    io: Io,
    folder: S,
    index: usize,
    hashes: *StringHashMapUnmanaged(Snapshot),
    plan_: *const Plan,
) ![]const answers.Question {
    const name = try fmt.allocPrint(a, "{s}/inputs-{d}", .{ folder, index });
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
            if (missing or bytes.len != 0 or !mem.eql(u8, given, absolute) or !plan_.programs.contains(absolute)) {
                return error.UnknownProgram;
            }
            if (plan_.inspects_streams.contains(absolute)) return error.InheritedStream;
            continue;
        }
        if (kind == 'p') {
            if (missing or bytes.len != 0 or !mem.eql(u8, given, absolute)) return error.InvalidLog;
            digest = plan_.programs.get(absolute) orelse return error.UnknownProgram;
        } else if (kind == 'f' and !missing) {
            const entry = try hashes.getOrPut(a, absolute);
            if (!entry.found_existing) entry.value_ptr.* = .{ .bytes = bytes, .digest = hash(bytes) };
            if (!mem.eql(u8, entry.value_ptr.bytes, bytes)) return error.ChangedFile;
            digest = entry.value_ptr.digest;
        } else digest = hash(bytes);
        try out.append(a, .{
            .kind = kind,
            .given = given,
            .absolute = absolute,
            .missing = missing,
            .digest = digest,
        });
    }
}

fn hash(bytes: S) [64]u8 {
    var digest: [32]u8 = undefined;
    crypto.hash.sha2.Sha256.hash(bytes, &digest, .{});
    return fmt.bytesToHex(digest, .lower);
}
