//! Programs that rustc refuses, from its own UI tests: do we refuse them, with the same code on the same line?
//! A corpus of crates that compile cannot show a check that is missing. Here an accepted error is unsound.
//!
//! The files are data: no script, build script or macro of theirs runs. What rustc said is in the
//! recorded `.stderr` beside each test. Each case is checked in a forked child, since these programs are made to
//! break compilers; a child that dies or hangs costs one case, never the score.
const std = @import("std");
const meter = @import("../fast/meter.zig");
const builtin = @import("builtin");
const rust = @import("../rust/mod.zig");
const ladder = @import("mod.zig");
const ledger = @import("ledger.zig");
const names = @import("names.zig");
const bodies = @import("bodies.zig");
const sources = @import("../project/files.zig");
const Library = @import("../project/library.zig").Library;
const Edition = rust.ids.Edition;
const State = rust.state.State;
const now = @import("../accel/platform.zig").now;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const posix = std.posix;

const tests_folder = "tests";

/// rustc gives this error no number: "lifetime may not live long enough".
const lifetime = 1;

/// One error that rustc reports.
const Want = struct { code: u16, line: u32, text: S };

const Case = struct {
    file: S,
    /// Relative to tests/ui, with its revision: the case's name from one score to the next.
    name: S,
    edition: Edition,
    cfgs: []const S,
    program: bool,
    wants: []const Want,
};

/// Why a test is not a case, which is counted and never hidden.
const Skip = enum {
    /// Its errors have no number: lints, syntax and internal dumps.
    uncoded,
    /// Another crate, a macro crate or a small core of its own.
    other_crates,
    /// Compiler flags that change what is an error.
    flags,
    /// Another target or tool.
    target,
    /// rustc finds the error only while it makes code.
    codegen,
    /// rustc's own tests say that the recorded answer is wrong.
    known_bug,
    /// Only rustc's unfinished solver gives this answer; stable Rust may accept the program.
    next_solver,
    /// Listed in `decided`: we accept it on purpose.
    decided,
};

/// Programs that rustc refuses and we accept on purpose, each with the reason.
const decided = std.StaticStringMap(S).initComptime([_]struct { S, S }{
    .{ "dropck/dropck-only-error.rs", sound_drop },
    .{ "dropck/dropck-only-error-async.rs", sound_drop },
    .{ "dropck/dropck-only-error-gat.rs", sound_drop },
    .{ "dropck/dropck-only-error-ambiguity.rs", sound_drop },
    .{ "did_you_mean/recursion_limit.rs", twice_as_deep },
    .{ "traits/closure-capture-overflow-no-query-cycle.rs", twice_as_deep },
    .{ "traits/next-solver/cycles/cycle-requires-resolving-regions.rs", new_solver },
});
const twice_as_deep =
    "the recorded E0275 is that of the old solver: the pinned rustc goes twice as deep as `recursion_limit` and only warns past it";
const new_solver =
    "only the old solver refuses it: the test itself says that the new one, which the pinned rustc uses, accepts it";
const sound_drop =
    "sound: the bound that a drop needs is implied by the item or has two proofs, and only rustc's drop check cannot see it";
/// More such programs, which no test of rustc's has. Each is also a row of the test named.
const untested = [_]struct { program: S, reason: S, row: S }{
    .{
        .program = "const fn f(mut x: S, c: bool) -> S { if c { let _r = &mut x; } x }",
        .reason = "sound: `x` was moved out, so no destructor runs. rustc says E0493 if a block that borrows `x` is the second to reach the end of the `if`, and accepts the same program with `change(&mut x)`",
        .row = "rust.flow a constant runs no destructor of its own and keeps no borrow that can change",
    },
};

const Fault = struct {
    state: State,
    /// What rustc could call it. Empty when only the text says what is wrong.
    codes: []const u16,
    /// 0 outside the case's own file.
    line: u32,
    reason: S,
};

const Verdict = enum {
    right,
    /// The right code on another line.
    line,
    /// Refused on the right line with another code: the check for this error may be missing.
    code,
    /// Refused for another reason elsewhere, or for one that has no code.
    other,
    /// Refused, only for errors that rustc has too, and this one was not seen.
    missed,
    accepted,
    gap,
};

fn rank(want: Want, f: Fault) u2 {
    return if (f.line != want.line) 0 else if (f.codes.len == 0) 1 else 2;
}

fn judge(want: Want, all: []const Want, faults: []const Fault) struct { verdict: Verdict, because: ?Fault } {
    var gap: ?Fault = null;
    var elsewhere: ?Fault = null;
    var foreign: ?Fault = null;
    var refused = false;
    for (faults) |f| switch (f.state) {
        .gap, .blocked => gap = gap orelse f,
        .wrong => {
            refused = true;
            const same = mem.indexOfScalar(u16, f.codes, want.code) != null;
            if (same and f.line == want.line) return .{ .verdict = .right, .because = f };
            for (all) |w| {
                if (w.line == f.line and mem.indexOfScalar(u16, f.codes, w.code) != null) break;
            } else {
                if (same) elsewhere = elsewhere orelse f;
                // The reason on the line says more than one far away.
                if (foreign == null or rank(want, f) > rank(want, foreign.?)) foreign = f;
            }
        },
    };
    if (gap) |f| return .{ .verdict = .gap, .because = f };
    if (elsewhere) |f| return .{ .verdict = .line, .because = f };
    if (foreign) |f| {
        return .{ .verdict = if (f.line == want.line and f.codes.len != 0) .code else .other, .because = f };
    }
    return .{ .verdict = if (refused) .missed else .accepted, .because = null };
}

fn parseLine(text: S, file: S) ?u32 {
    const at = mem.indexOf(u8, text, "--> $DIR/") orelse return null;
    const rest = text[at + "--> $DIR/".len ..];
    if (!mem.startsWith(u8, rest, file) or rest.len == file.len or rest[file.len] != ':') return null;
    var parts = mem.splitScalar(u8, rest[file.len + 1 ..], ':');
    return fmt.parseUnsigned(u32, parts.next().?, 10) catch null;
}

/// The numbered errors of a recorded answer that lie in `file` itself.
fn wants(a: A, stderr: S, file: S) ![]const Want {
    var out: ArrayList(Want) = .empty;
    var lines = mem.splitScalar(u8, stderr, '\n');
    while (lines.next()) |text| {
        const rest = if (mem.startsWith(u8, text, "error")) text["error".len..] else continue;
        const code: u16 = if (mem.startsWith(u8, rest, "[E") and rest.len > 7 and rest[6] == ']')
            fmt.parseUnsigned(u16, rest[2..6], 10) catch continue
        else if (mem.startsWith(u8, rest, ": lifetime may not live long enough")) lifetime else continue;
        const colon = mem.indexOf(u8, text, ": ") orelse continue;
        // A message can have several lines before its place.
        while (lines.peek()) |next| {
            if (mem.startsWith(u8, next, "error")) break;
            _ = lines.next();
            if (mem.indexOf(u8, next, "--> ") == null) continue;
            const line = parseLine(next, file) orelse break;
            for (out.items) |w| {
                if (w.code == code and w.line == line) break;
            } else try out.append(a, .{ .code = code, .line = line, .text = text[colon + 2 ..] });
            break;
        }
    }
    return out.items;
}

const Directives = struct {
    revisions: []const S = &.{},
    edition: Edition = .rust2015,
    cfgs: ArrayList(S) = .empty,
    /// Nobody runs it, so it needs no `main`.
    library: bool = false,
    skip: ?Skip = null,

    fn apply(d: *Directives, a: A, key: S, value: S) !void {
        const eql = mem.eql;
        const starts = mem.startsWith;
        if (eql(u8, key, "revisions")) {
            var out: ArrayList(S) = .empty;
            var it = mem.tokenizeAny(u8, value, " \t");
            while (it.next()) |r| try out.append(a, r);
            d.revisions = out.items;
        } else if (eql(u8, key, "edition")) {
            const first = value[0 .. mem.indexOf(u8, value, "..") orelse value.len];
            for (std.enums.values(Edition)) |e| {
                if (!e.isBlaze() and eql(u8, e.name(), mem.trim(u8, first, " "))) {
                    d.edition = e;
                    return;
                }
            }
            d.skip = .flags;
        } else if (eql(u8, key, "compile-flags")) {
            var it = mem.tokenizeAny(u8, value, " \t");
            while (it.next()) |flag| {
                if (eql(u8, flag, "--cfg") or starts(u8, flag, "--cfg=")) {
                    const v = if (flag.len > 5) flag[6..] else it.next() orelse "";
                    if (mem.indexOfAny(u8, v, "\"'=") != null or v.len == 0) {
                        d.skip = .flags;
                    } else {
                        try d.cfgs.append(a, v);
                    }
                } else if (eql(u8, flag, "--crate-type") or starts(u8, flag, "--crate-type=")) {
                    d.library = !eql(
                        u8,
                        if (flag.len > "--crate-type".len) flag["--crate-type=".len..] else it.next() orelse "",
                        "bin",
                    );
                } else if (eql(u8, flag, "-C") or eql(u8, flag, "--crate-name") or eql(u8, flag, "--check-cfg")) {
                    _ = it.next();
                } else if (eql(u8, flag, "--target") or starts(u8, flag, "--target=")) {
                    d.skip = .target;
                    return;
                } else if (eql(u8, flag, "-Znext-solver") or eql(u8, flag, "-Znext-solver=globally")) {
                    d.skip = .next_solver;
                } else for ([_]S{
                    "-C",                         "-A",                        "-O",
                    "-g",                         "--crate-name=",             "--check-cfg=",
                    "-Znext-solver",              "-Zdeduplicate-diagnostics", "-Zverbose-internals",
                    "-Zwrite-long-types-to-disk", "-Zui-testing",              "-Zunstable-options",
                }) |known| {
                    if (starts(u8, flag, known)) break;
                } else d.skip = .flags;
            }
        } else if (starts(u8, key, "aux-") or
            starts(u8, key, "proc-macro") or
            eql(u8, key, "add-minicore") or
            eql(u8, key, "add-core-stubs"))
        {
            d.skip = .other_crates;
        } else if (starts(u8, key, "only-") or
            starts(u8, key, "needs-llvm-components") or
            starts(u8, key, "needs-asm-support"))
        {
            d.skip = .target;
        } else if (eql(u8, key, "build-fail")) {
            d.skip = .codegen;
        } else if (eql(u8, key, "known-bug")) {
            d.skip = .known_bug;
        }
    }

    /// Those without a revision, and those of `revision`.
    fn read(a: A, source: S, revision: ?S) !Directives {
        var d: Directives = .{};
        if (revision) |r| try d.cfgs.append(a, r);
        var lines = mem.splitScalar(u8, source, '\n');
        while (lines.next()) |line| {
            if (mem.startsWith(u8, line, "#![crate_type")) d.library = mem.indexOf(u8, line, "\"bin\"") == null;
            if (!mem.startsWith(u8, line, "//@")) continue;
            var text = mem.trim(u8, line[3..], " \t\r");
            if (text.len != 0 and text[0] == '[') {
                const end = mem.indexOfScalar(u8, text, ']') orelse continue;
                var of = mem.tokenizeAny(u8, text[1..end], ", ");
                const mine = while (of.next()) |r| {
                    if (revision != null and mem.eql(u8, r, revision.?)) break true;
                } else false;
                if (!mine) continue;
                text = mem.trimStart(u8, text[end + 1 ..], " ");
            }
            const end = mem.indexOfAny(u8, text, ": ") orelse text.len;
            try d.apply(a, text[0..end], if (end == text.len) "" else mem.trim(u8, text[end + 1 ..], " \t"));
        }
        return d;
    }
};

const Corpus = struct {
    cases: ArrayList(Case) = .empty,
    skipped: std.EnumArray(Skip, usize) = .initFill(0),

    fn add(c: *Corpus, a: A, io: Io, file: S) !void {
        const cwd = Io.Dir.cwd();
        const marker = fs.path.sep_str ++ "ui" ++ fs.path.sep_str;
        const root = mem.indexOf(u8, file, tests_folder ++ marker) orelse return error.ExpectedRustcUiTests;
        const name = file[root + tests_folder.len + marker.len ..];
        if (decided.has(name)) {
            c.skipped.getPtr(.decided).* += 1;
            return;
        }
        const stem = file[0 .. file.len - ".rs".len];
        const source = try cwd.readFileAlloc(io, file, a, .limited(16 << 20));
        const top = try Directives.read(a, source, null);
        const revisions: []const ?S = if (top.revisions.len == 0) &.{null} else blk: {
            const out = try a.alloc(?S, top.revisions.len);
            for (out, top.revisions) |*to, r| to.* = r;
            break :blk out;
        };
        for (revisions) |revision| {
            // A test without a recorded answer compiles.
            const answer = if (revision) |r|
                try fmt.allocPrint(a, "{s}.{s}.stderr", .{ stem, r })
            else
                try fmt.allocPrint(a, "{s}.stderr", .{stem});
            const stderr = cwd.readFileAlloc(io, answer, a, .limited(16 << 20)) catch |err| switch (err) {
                error.FileNotFound => continue,
                else => return err,
            };
            if (mem.indexOf(u8, stderr, "\nerror") == null and !mem.startsWith(u8, stderr, "error")) continue;
            const d = try Directives.read(a, source, revision);
            const found = try wants(a, stderr, fs.path.basename(file));
            if (d.skip orelse if (found.len == 0) Skip.uncoded else null) |why| {
                c.skipped.getPtr(why).* += 1;
                continue;
            }
            try c.cases.append(a, .{
                .file = file,
                .name = if (revision) |r| try fmt.allocPrint(a, "{s}#{s}", .{ name, r }) else name,
                .edition = d.edition,
                .program = !d.library,
                .cfgs = d.cfgs.items,
                .wants = found,
            });
        }
    }

    fn collect(c: *Corpus, a: A, io: Io, given: S) !void {
        const cwd = Io.Dir.cwd();
        const root = try cwd.realPathFileAlloc(io, given, a);
        if (mem.endsWith(u8, root, ".rs")) return c.add(a, io, root);
        var files: ArrayList(S) = .empty;
        var dir = try cwd.openDir(io, root, .{ .iterate = true });
        defer dir.close(io);
        var walk = try dir.walk(a);
        while (try walk.next(io)) |entry| {
            if (entry.kind != .file or !mem.endsWith(u8, entry.path, ".rs")) continue;
            if (mem.indexOf(u8, entry.path, "auxiliary") != null) continue;
            try files.append(a, try fs.path.join(a, &.{ root, entry.path }));
        }
        mem.sortUnstable(S, files.items, {}, struct {
            fn before(_: void, x: S, y: S) bool {
                return mem.lessThan(u8, x, y);
            }
        }.before);
        for (files.items) |file| try c.add(a, io, file);
        c.skipped.getPtr(.decided).* += untested.len;
    }
};

const Checker = struct {
    a: A,
    out: ArrayList(Fault) = .empty,
    root: ?*const rust.names.Crate = null,

    fn put(c: *Checker, state: State, codes: []const u16, reason: S, at: ?rust.defs.Place, token: ?u32) !void {
        var line: u32 = 0;
        if (at) |place| {
            if (c.root) |root| {
                const x = try bodies.excerpt(root, place, token, .{});
                if (mem.eql(u8, x.path, root.options.file)) line = x.line;
            }
        }
        try c.out.append(c.a, .{ .state = state, .codes = codes, .line = line, .reason = try c.a.dupe(u8, reason) });
    }

    fn failed(c: *Checker, err: anyerror, at: ?rust.defs.Place) !void {
        if (err == error.OutOfMemory) return err;
        try c.put(.of(err), &.{}, @errorName(err), at, null);
    }

    /// Every fault of one program. Later stages do not run over names that did not resolve.
    fn check(c: *Checker, library: *const Library, case: Case) !void {
        const a = c.a;
        const target = @import("../rust/names/cfg.zig").appleSilicon;
        var front = try library.program(a, heap.smp_allocator);
        defer front.lane.deinit();
        const root = front.add(.{
            .symbols = front.symbols,
            .id = @fromBackingInt(@as(u32, @intCast(front.crates.items.len))),
            .name = "case",
            .file = case.file,
            .read = sources.Reader.read,
            .edition = case.edition,
            .program = case.program,
            .libraries = library.front.crates.items,
            .cfg = .{ .flags = try mem.concat(a, S, &.{ target.flags, case.cfgs }), .values = target.values },
        }) catch |err| return c.failed(err, null);
        c.root = root;
        var db = front.queries(1) catch |err| return c.failed(err, null);
        const report = rust.check.program(a, a, &db, &.{.{ .crate = root }}, .{}, null, .flow, null) catch |err|
            return c.failed(err, null);
        for (report.faults) |f| {
            if (f.cause == .cut) continue;
            const own = if (f.at) |at| at.crate == root else false;
            try c.put(f.state, f.codes, f.reason, if (own) f.at.?.place else null, if (own) f.at.?.token else null);
        }
        // What was not checked is not accepted. Without a reason here it lies in the library.
        if (c.out.items.len == 0 and report.status() != 0) try c.put(.gap, &.{}, "uses a refused item", null, null);
    }
};

fn writeFaults(w: *Io.Writer, faults: []const Fault) !void {
    try w.writeInt(u32, @intCast(faults.len), .little);
    for (faults) |f| {
        try w.writeByte(@backingInt(f.state));
        try w.writeInt(u32, f.line, .little);
        try w.writeByte(@intCast(f.codes.len));
        for (f.codes) |code| try w.writeInt(u16, code, .little);
        const reason = f.reason[0..@min(f.reason.len, 200)];
        try w.writeByte(@intCast(reason.len));
        try w.writeAll(reason);
    }
}

fn readFaults(a: A, bytes: S) ![]const Fault {
    var r = Io.Reader.fixed(bytes);
    const out = try a.alloc(Fault, try r.takeInt(u32, .little));
    for (out) |*f| {
        f.state = std.enums.fromInt(State, try r.takeByte()) orelse return error.InvalidAnswer;
        f.line = try r.takeInt(u32, .little);
        const codes = try a.alloc(u16, try r.takeByte());
        for (codes) |*code| code.* = try r.takeInt(u16, .little);
        f.codes = codes;
        f.reason = try a.dupe(u8, try r.take(try r.takeByte()));
    }
    return out;
}

/// The children, one per lane. Lane `i` of `n` checks the cases i, i + n, i + 2n and answers in that order,
/// so when it dies the first case without an answer is the one that killed it.
const Lane = struct {
    /// The case it works on; past the end when it is done.
    next: usize,
    pid: c_int = 0,
    fd: c_int = -1,
    since: u64 = 0,
    /// The instructions of the child at that time.
    spent: u64 = 0,
    bytes: ArrayList(u8) = .empty,

    fn start(l: *Lane, library: *const Library, io: Io, base: S, cases: []const Case, step: usize) !void {
        var pipe: [2]c_int = undefined;
        if (std.c.pipe(&pipe) != 0) return error.PipeFailed;
        const pid = @import("../codegen/executable_memory.zig").fork();
        if (pid == 0) {
            _ = std.c.close(pipe[0]);
            // A crash is a row; its trace appears when that one case runs alone.
            if (cases.len > 1) _ = std.c.close(2);
            work(pipe[1], library, io, base, cases, l.next, step) catch std.c._exit(3);
            std.c._exit(0);
        }
        _ = std.c.close(pipe[1]);
        if (pid < 0) return error.ForkFailed;
        l.pid = pid;
        l.fd = pipe[0];
        l.begin();
        l.bytes.clearRetainingCapacity();
    }

    fn work(fd: c_int, library: *const Library, io: Io, base: S, cases: []const Case, first: usize, step: usize) !void {
        _ = sources.enter(.{ .io = io, .roots = &.{base} });
        var arena = heap.ArenaAllocator.init(heap.smp_allocator);
        var i = first;
        while (i < cases.len) : (i += step) {
            _ = arena.reset(.{ .retain_with_limit = 64 << 20 });
            const a = arena.allocator();
            var c: Checker = .{ .a = a };
            try c.check(library, cases[i]);
            var out = Io.Writer.Allocating.init(a);
            try out.writer.writeInt(u32, 0, .little);
            try writeFaults(&out.writer, c.out.items);
            const bytes = out.written();
            mem.writeInt(u32, bytes[0..4], @intCast(bytes.len - 4), .little);
            var sent: usize = 0;
            while (sent < bytes.len) {
                const n = std.c.write(fd, bytes[sent..].ptr, bytes.len - sent);
                if (n < 0 and posix.errno(n) == .INTR) continue;
                if (n <= 0) return error.WriteFailed;
                sent += @intCast(n);
            }
        }
    }

    fn begin(l: *Lane) void {
        l.since = now();
        l.spent = meter.retired(l.pid) orelse 0;
    }

    /// Whether the child has had enough for one case. On a loaded Mac time says little, so it is far more there.
    fn overdue(l: *const Lane) bool {
        const waited = now() - l.since;
        if (waited <= patience) return false;
        const spent = meter.retired(l.pid) orelse return true;
        return spent -| l.spent > enough or waited > 20 * patience;
    }

    /// Ends the child, which has closed its pipe or used up its time.
    fn stop(l: *Lane) !c_int {
        _ = std.c.close(l.fd);
        l.fd = -1;
        var status: c_int = 0;
        while (std.c.waitpid(l.pid, &status, 0) < 0) if (posix.errno(-1) != .INTR) return error.WaitFailed;
        return status;
    }
};

const patience = 10 * std.time.ns_per_s;
/// What a core that has nothing else to do retires in that time. A debug build takes about eight times as much for a
/// case.
const enough = if (builtin.mode == .debug) 320_000_000_000 else 40_000_000_000;

/// `answers[i]`: every fault of case i.
fn checkAll(
    a: A,
    library: *const Library,
    io: Io,
    base: S,
    cases: []const Case,
    answers: [][]const Fault,
    jobs: usize,
) !void {
    if (builtin.os.tag == .windows) return error.RejectNeedsFork;
    const lanes = try a.alloc(Lane, @min(jobs, cases.len));
    const polls = try a.alloc(posix.pollfd, lanes.len);
    for (lanes, 0..) |*l, i| {
        l.* = .{ .next = i };
        try l.start(library, io, base, cases, lanes.len);
    }
    while (true) {
        var live = false;
        for (lanes, polls) |*l, *p| {
            p.* = .{ .fd = l.fd, .events = posix.POLL.IN, .revents = 0 };
            live = live or l.fd >= 0;
        }
        if (!live) return;
        _ = try posix.poll(polls, 200);
        for (lanes, polls) |*l, *p| {
            if (l.fd < 0) continue;
            var ended = false;
            var why: S = "crash";
            if (p.revents != 0) {
                try l.bytes.ensureUnusedCapacity(a, 1 << 16);
                const n = std.c.read(l.fd, l.bytes.unusedCapacitySlice().ptr, 1 << 16);
                if (n < 0 and posix.errno(n) == .INTR) continue;
                if (n <= 0) ended = true else l.bytes.items.len += @intCast(n);
                var at: usize = 0;
                while (l.bytes.items.len - at >= 4) {
                    const len = mem.readInt(u32, l.bytes.items[at..][0..4], .little);
                    if (l.bytes.items.len - at - 4 < len) break;
                    if (l.next >= cases.len) return error.InvalidAnswer;
                    answers[l.next] = try readFaults(a, l.bytes.items[at + 4 ..][0..len]);
                    l.next += lanes.len;
                    l.begin();
                    at += 4 + len;
                }
                mem.copyForwards(u8, l.bytes.items, l.bytes.items[at..]);
                l.bytes.items.len -= at;
            } else if (l.overdue()) {
                _ = std.c.kill(l.pid, .KILL);
                ended = true;
                why = "no answer in 10 s";
            }
            if (!ended) continue;
            const status = try l.stop();
            if (l.next >= cases.len) {
                if (status != 0) return error.WorkerFailed;
                continue;
            }
            // A program that stops the compiler is not refused.
            answers[l.next] = try a.dupe(
                Fault,
                &.{.{ .state = .wrong, .codes = &.{}, .line = std.math.maxInt(u32), .reason = why }},
            );
            l.next += lanes.len;
            if (l.next < cases.len) try l.start(library, io, base, cases, lanes.len);
        }
    }
}

fn stopped(faults: []const Fault) bool {
    return faults.len == 1 and faults[0].line == std.math.maxInt(u32);
}

fn codeName(a: A, code: u16) !S {
    return if (code == lifetime) "lifetime" else fmt.allocPrint(a, "E{d:0>4}", .{code});
}

const Tally = struct {
    code: u16,
    verdicts: std.EnumArray(Verdict, usize) = .initFill(0),
    stopped: usize = 0,

    fn total(t: *const Tally) usize {
        var n = t.stopped;
        for (t.verdicts.values) |v| n += v;
        return n;
    }

    fn before(_: void, x: Tally, y: Tally) bool {
        const m = x.verdicts.get(.accepted);
        const n = y.verdicts.get(.accepted);
        return if (m != n) m > n else x.code < y.code;
    }

    fn print(t: *const Tally, w: *Io.Writer, name: S) !void {
        try w.print("{s:<9}{d:>7}{d:>7}{d:>7}{d:>7}{d:>7}{d:>10}{d:>7}{d:>9}{d:>8}\n", .{
            name,                   t.verdicts.get(.right),  t.verdicts.get(.line),     t.verdicts.get(.code),
            t.verdicts.get(.other), t.verdicts.get(.missed), t.verdicts.get(.accepted), t.verdicts.get(.gap),
            t.stopped,              t.total(),
        });
    }
};

/// How many errors of rustc's each of our reasons stands for, by verdict.
/// The places of each pair of rustc's code and our reason.
const Places = std.StringArrayHashMapUnmanaged(ArrayList(S));
const Clusters = std.EnumArray(Verdict, Places);

/// Errors of ours on lines where rustc has none, by reason.
fn unasked(a: A, case: Case, faults: []const Fault, places: *Places) !void {
    if (stopped(faults)) return;
    for (faults) |f| {
        if (f.state == .wrong and f.line != 0) {
            for (case.wants) |w| {
                if (w.line == f.line) break;
            } else {
                const e = try places.getOrPut(a, f.reason);
                if (!e.found_existing) e.value_ptr.* = .empty;
                try e.value_ptr.append(a, try fmt.allocPrint(a, "{s}:{d}", .{ case.name, f.line }));
            }
        }
    }
}

/// A row per error of rustc's. Ok is refused, for whatever reason: only an accepted error is a lie.
fn record(
    a: A,
    table: *ledger.Table,
    tallies: *std.AutoArrayHashMapUnmanaged(u16, Tally),
    case: Case,
    faults: []const Fault,
    clusters: *Clusters,
) !void {
    const roots = table.getPtr(.corpus);
    const top = case.name[0 .. mem.indexOfScalar(u8, case.name, fs.path.sep) orelse 0];
    const end = mem.lastIndexOf(
        u8,
        case.file,
        case.name[0 .. mem.indexOfScalar(u8, case.name, '#') orelse case.name.len],
    ).?;
    const slot = try roots.getOrPut(a, if (top.len == 0) "ui" else top);
    if (!slot.found_existing) {
        slot.value_ptr.* = .{ .dir = case.file[0..if (top.len == 0) end - 1 else end + top.len] };
        slot.value_ptr.cells.getPtr(.names).measured = true;
        slot.value_ptr.cells.getPtr(.reject).measured = true;
    }
    const root = slot.value_ptr;
    const cell = root.cells.getPtr(.reject);
    for (case.wants) |want| {
        const name = try codeName(a, want.code);
        const tally = try tallies.getOrPut(a, want.code);
        if (!tally.found_existing) tally.value_ptr.* = .{ .code = want.code };
        const key = std.hash.Wyhash.hash(@as(u64, want.code) << 32 | want.line, case.name);
        var row: ledger.Row = .{
            .key = key,
            .rung = .reject,
            .mark = .wrong,
            .path = case.name,
            .reason = "",
            .file = case.file[root.dir.len + 1 ..],
            .line = want.line,
            .detail = want.text,
        };
        cell.total += 1;
        if (stopped(faults)) {
            tally.value_ptr.stopped += 1;
            row.reason = faults[0].reason;
            try root.rows.bad.append(a, row);
            continue;
        }
        const answer = judge(want, case.wants, faults);
        tally.value_ptr.verdicts.getPtr(answer.verdict).* += 1;
        switch (answer.verdict) {
            .right => {},
            .line, .code, .other, .missed => {
                const f = answer.because orelse Fault{ .state = .wrong, .codes = &.{}, .line = 0, .reason = "nothing" };
                const text = try fmt.allocPrint(a, "{s}: {s}", .{ name, f.reason });
                const e = try clusters.getPtr(answer.verdict).getOrPut(a, text);
                if (!e.found_existing) e.value_ptr.* = .empty;
                try e.value_ptr.append(
                    a,
                    try fmt.allocPrint(a, "{s}:{d} ({d}) {s}", .{ case.name, want.line, f.line, want.text }),
                );
            },
            .accepted => row.reason = try fmt.allocPrint(a, "accepts {s}", .{name}),
            .gap => {
                row.mark = .gap;
                row.reason = answer.because.?.reason;
            },
        }
        if (row.reason.len != 0) try root.rows.bad.append(a, row) else {
            try root.rows.ok.getPtr(.reject).append(a, key);
            cell.done += 1;
        }
    }
}

/// `opts.failures` adds the gaps to the accepted errors, the cases of each cluster (our line in parentheses), and
/// every fault when it is one case.
pub fn run(a: A, io: Io, roots: []const S, opts: ladder.Options, output: ?S, w: *Io.Writer) !u8 {
    if (opts.all_files or opts.oracle or opts.unlocked or opts.names_root != null) return error.UnknownFlag;
    const start = now();
    var corpus: Corpus = .{};
    for (roots) |root| try corpus.collect(a, io, root);
    const cases = corpus.cases.items;
    if (cases.len == 0) return error.EmptyCorpus;
    const library = try Library.load(a, a, io, .own, null);
    const base = cases[0].file[0 .. mem.indexOf(u8, cases[0].file, tests_folder).? + tests_folder.len];
    const answers = try a.alloc([]const Fault, cases.len);
    @memset(answers, &.{});
    try checkAll(a, &library, io, base, cases, answers, if (opts.jobs == 0) 4 else opts.jobs);
    var table: ledger.Table = .initFill(.empty);
    var tallies: std.AutoArrayHashMapUnmanaged(u16, Tally) = .empty;
    var clusters: Clusters = .initFill(.empty);
    var extra: Places = .empty;
    for (cases, answers) |case, faults| {
        try record(a, &table, &tallies, case, faults, &clusters);
        try unasked(a, case, faults, &extra);
    }

    try w.print(
        "{t}  {d} programs that rustc refuses  {d:.2} s wall. ACCEPTED is unsound: we report nothing at all.\n",
        .{ builtin.mode, cases.len, @as(f64, @floatFromInt(now() - start)) / std.time.ns_per_s },
    );
    try w.writeAll("not scored:");
    for (std.enums.values(Skip)) |s| try w.print(" {t} {d}", .{ s, corpus.skipped.get(s) });
    try w.print("\n{s:<9}{s:>7}{s:>7}{s:>7}{s:>7}{s:>7}{s:>10}{s:>7}{s:>9}{s:>8}\n", .{
        "code",  "right", "line", "wrong", "other", "missed", "ACCEPTED", "gap", "stopped",
        "total",
    });
    var sum: Tally = .{ .code = 0 };
    for (tallies.values()) |*t| {
        sum.stopped += t.stopped;
        for (&sum.verdicts.values, t.verdicts.values) |*to, n| to.* += n;
    }
    try sum.print(w, "all");
    mem.sortUnstable(Tally, tallies.values(), {}, Tally.before);
    for (tallies.values()) |*t| try t.print(w, try codeName(a, t.code));
    for ([_]struct { *const Places, S }{
        .{ &extra, "Ours, on a line where rustc has no error" },
        .{ clusters.getPtr(.code), "Refused on the right line with another code (rustc's code: ours)" },
        .{ clusters.getPtr(.line), "The right code on another line" },
        .{ clusters.getPtr(.other), "Refused for another reason elsewhere, or for one without a code" },
        .{ clusters.getPtr(.missed), "Not seen, in a program that we refuse for its other errors" },
    }) |x| {
        const Count = struct {
            text: S,
            places: []const S,

            fn before(_: void, l: @This(), r: @This()) bool {
                return if (l.places.len != r.places.len)
                    l.places.len > r.places.len
                else
                    mem.lessThan(u8, l.text, r.text);
            }
        };
        const found = x[0];
        const counts = try a.alloc(Count, found.count());
        for (counts, found.keys(), found.values()) |*c, text, places| c.* = .{ .text = text, .places = places.items };
        mem.sortUnstable(Count, counts, {}, Count.before);
        var total: usize = 0;
        for (counts) |c| total += c.places.len;
        try w.print("{s}: {d}\n", .{ x[1], total });
        for (counts[0..@min(opts.top, counts.len)]) |c| {
            try w.print("  {d} {s}\n", .{ c.places.len, c.text });
            if (opts.failures) for (c.places) |place| try w.print("    {s}\n", .{place});
        }
    }
    for (table.getPtr(.corpus).values()) |*root| {
        try root.rows.settle(a);
        for (root.rows.bad.items) |row| if (row.mark == .wrong or opts.failures) try row.print(w);
    }
    if (opts.failures and cases.len == 1) {
        for (answers[0]) |f| {
            try w.print("{t} {s} at line {d}\n", .{ f.state, f.reason, f.line });
        }
    }
    if (output) |file| {
        try ledger.save(a, io, file, &table, ledger.own_builds, "");
        try w.print("saved {s}\n", .{file});
    }
    return @intFromBool(sum.verdicts.get(.accepted) + sum.stopped != 0);
}

test "ladder.reject reads rustc's recorded errors and its tests' directives" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const found = try wants(a,
        \\error: unused variable
        \\  --> $DIR/x.rs:1:1
        \\error[E0502]: cannot borrow
        \\ again
        \\  --> $DIR/x.rs:24:16
        \\LL |     let _w = &v;
        \\error[E0502]: cannot borrow
        \\  --> $DIR/x.rs:24:30
        \\error[E0277]: elsewhere
        \\  --> $DIR/auxiliary/y.rs:3:1
        \\error: lifetime may not live long enough
        \\  --> $DIR/x.rs:9:5
        \\error: aborting due to 5 previous errors
        \\
    , "x.rs");
    try t.expectEqual(2, found.len);
    try t.expectEqualDeep(Want{ .code = 502, .line = 24, .text = "cannot borrow" }, found[0]);
    try t.expectEqualDeep(Want{ .code = lifetime, .line = 9, .text = "lifetime may not live long enough" }, found[1]);
    const source =
        "//@ revisions: old new\n//@[new] edition: 2024\n//@ edition:2018..2021\n//@ compile-flags: -Znext-solver=coherence --cfg fast\n//@[old] compile-flags: -Zpolonius\nfn main() {}\n";
    const new = try Directives.read(a, "//@ edition:2018..2021\n" ++ source[0..], "new");
    try t.expectEqual(null, new.skip);
    try t.expectEqual(Edition.rust2018, new.edition);
    try t.expectEqual(2, new.cfgs.items.len);
    try t.expectEqual(Skip.flags, (try Directives.read(a, source, "old")).skip.?);
    try t.expectEqual(2, (try Directives.read(a, source, null)).revisions.len);
    try t.expectEqual(
        Skip.next_solver,
        (try Directives.read(a, "//@[next] compile-flags: -Znext-solver\n", "next")).skip.?,
    );
}

test "ladder.reject only a program without any fault is accepted" {
    const t = std.testing;
    const all = [_]Want{ .{ .code = 502, .line = 4, .text = "" }, .{ .code = 308, .line = 9, .text = "" } };
    const right: Fault = .{ .state = .wrong, .codes = &.{502}, .line = 4, .reason = "conflict" };
    const same: Fault = .{ .state = .wrong, .codes = &.{308}, .line = 7, .reason = "mismatched_types" };
    const other: Fault = .{ .state = .wrong, .codes = &.{277}, .line = 9, .reason = "unsatisfied_bound" };
    const vague: Fault = .{ .state = .wrong, .codes = &.{}, .line = 9, .reason = "InvalidCrateRoot" };
    const far: Fault = .{ .state = .wrong, .codes = &.{282}, .line = 1, .reason = "type_annotations_needed" };
    const gap: Fault = .{ .state = .gap, .codes = &.{}, .line = 2, .reason = "GapAsm" };
    for ([_]struct { []const Fault, Verdict, Verdict }{
        .{ &.{}, .accepted, .accepted },
        .{ &.{right}, .right, .missed },
        .{ &.{ right, same }, .right, .line },
        .{ &.{ right, other }, .right, .code },
        .{ &.{ right, vague }, .right, .other },
        .{ &.{ far, vague, other }, .other, .code },
        .{ &.{ gap, right }, .right, .gap },
        .{ &.{ gap, other }, .gap, .gap },
    }) |x| {
        try t.expectEqual(x[1], judge(all[0], &all, x[0]).verdict);
        try t.expectEqual(x[2], judge(all[1], &all, x[0]).verdict);
    }
    var out = Io.Writer.Allocating.init(t.allocator);
    defer out.deinit();
    try writeFaults(&out.writer, &.{ right, gap });
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    try t.expectEqualDeep(@as([]const Fault, &.{ right, gap }), try readFaults(arena.allocator(), out.written()));
}
