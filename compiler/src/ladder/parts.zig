//! Scores in a process of its own, so that a crate that crashes the scorer or never ends costs its own verdict and
//! no other. The parent hands out names and starts the worker again, without the culprit, until every name has one.
//! They share a directory: `todo` (what to score), `journal` (a ledger per finished crate, each after its length)
//! and `slots` (what each lane does now, mapped, so that it outlives the worker).
const std = @import("std");
const ledger = @import("ledger.zig");
const Rung = @import("mod.zig").Rung;
const Work = @import("../fast/meter.zig").Work;
const Budget = @import("../fast/budget.zig").Budget;
const now = @import("../accel/platform.zig").now;
const processor = @import("../accel/platform.zig").processor;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const Wait = @import("../project/shared.zig").Shared.Wait;
const path = std.fs.path;
const carry = @import("carry.zig");
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const process = std.process;

const answers_name = "answers";

pub const Slot = extern struct {
    /// Place in `todo` plus one, or one of the two below.
    crate: u32 align(64) = idle,
    rung: u32 = 0,
    /// 1: it did twice the work of the limit. 2: the worker died here. 3: it is over the limit and gets no memory.
    over: u32 = 0,
    /// For crates that other lanes build.
    wait: Wait = .{},
    /// On all crates of this worker, with the waits.
    busy_ns: u64 = 0,
    since: u64 = 0,
    /// Processor time, with that of the crate which it scores now taken off at its start.
    ran_ns: u64 = 0,
    /// Bodies and graphs that it made, and that a store had.
    made: u64 = 0,
    read: u64 = 0,
    /// Instances on the code rung: taken over from an earlier score, and made.
    carried: u64 = 0,
    /// Instructions that the ones taken over cost the earlier score.
    saved: u64 = 0,
    instances: u64 = 0,
    /// How often `watch` looked, and how often the lane waited for something other than a core.
    looks: u32 = 0,
    blocked: u32 = 0,
    /// What the lane had done when it began.
    from: u64 = 0,
    work: u64 = 0,

    const idle = 0;
    const sysroot = std.math.maxInt(u32);

    fn begin(s: *Slot, crate: u32) void {
        const work = Work.current();
        s.work = @bitCast(work);
        s.from = work.done();
        s.over = 0;
        mine = s;
        s.since = now();
        s.ran_ns -%= Work.time();
        s.enter(.graph);
        @atomicStore(u32, &s.crate, crate, .release);
    }

    pub fn beginSysroot(s: *Slot) void {
        s.begin(sysroot);
    }

    pub fn beginCrate(s: *Slot, i: usize) void {
        s.begin(@intCast(i + 1));
    }

    pub fn enter(s: *Slot, rung: Rung) void {
        @atomicStore(u32, &s.rung, @backingInt(rung), .monotonic);
    }

    pub fn at(s: *const Slot) Rung {
        return @fromBackingInt(@intCast(@atomicLoad(u32, &s.rung, .monotonic)));
    }

    pub fn late(s: *const Slot) bool {
        return @atomicLoad(u32, &s.over, .monotonic) == 3;
    }

    pub fn end(s: *Slot) void {
        if (s.doing() != idle) {
            s.busy_ns += now() - s.since;
            s.ran_ns +%= Work.time();
        }
        @atomicStore(u32, &s.crate, idle, .release);
    }

    fn doing(s: *const Slot) u32 {
        return @atomicLoad(u32, &s.crate, .acquire);
    }

    fn isCrate(crate: u32) bool {
        return crate != idle and crate != sysroot;
    }
};

/// The slot of the lane on this thread.
threadlocal var mine: ?*Slot = null;

/// The program is about to end because this thread failed. Without this call, as when a stack overflows, the crates
/// in flight are tried alone.
pub fn died() void {
    if (mine) |s| @atomicStore(u32, &s.over, 2, .release);
}

const max_lanes = 64;
const slots_size = max_lanes * @sizeOf(Slot);
/// A worker that stopped because a crate went over the limit.
const over_exit = 75;

/// The worker's side.
pub const Part = struct {
    io: Io,
    stage: @import("names.zig").Stage,
    names: []const S,
    /// By name: the inputs with which it need not run again, or 0.
    unless: []const u64,
    sysroot: bool,
    slots: *[max_lanes]Slot,
    /// By lane. Set before the first crate begins.
    budgets: []Budget = &.{},
    map: Io.File.MemoryMap,
    journal: Io.File,
    end: u64 = 0,
    lock: Io.Mutex = .init,
    /// Take no new crate: one does not end, and the others may still finish.
    drain: std.atomic.Value(bool) = .init(false),
    finished: std.atomic.Value(bool) = .init(false),
    failed: ?anyerror = null,
    /// In instructions, for one crate.
    limit: u64,
    /// Where what the code rung was told goes, when this score keeps that.
    answers_at: ?S,
    answers: ?*carry.Answers = null,

    /// Parses `todo`: a line for the limit in G instructions, whether to score the library and whether to keep answers,
    /// then names, each with the inputs of the last score where that still counts.
    pub fn open(a: A, io: Io, dir: S, stage: @import("names.zig").Stage) !Part {
        const text = try Io.Dir.cwd().readFileAlloc(io, try path.join(a, &.{ dir, "todo" }), a, .limited(16 << 20));
        var lines = mem.tokenizeScalar(u8, text, '\n');
        var head = mem.splitScalar(u8, lines.next() orelse return error.InvalidTodo, ' ');
        const giga = try fmt.parseInt(u32, head.first(), 10);
        const sysroot = mem.eql(u8, head.next() orelse return error.InvalidTodo, "sysroot");
        const answers = mem.eql(u8, head.next() orelse return error.InvalidTodo, answers_name);
        var names: ArrayList(S) = .empty;
        var unless: ArrayList(u64) = .empty;
        while (lines.next()) |line| {
            var parts = mem.splitScalar(u8, line, ' ');
            try names.append(a, parts.first());
            try unless.append(a, try fmt.parseInt(u64, parts.next() orelse return error.InvalidTodo, 16));
        }
        const file = try Io.Dir.cwd().openFile(io, try path.join(a, &.{ dir, "slots" }), .{ .mode = .read_write });
        const journal = try Io.Dir.cwd().openFile(io, try path.join(a, &.{ dir, "journal" }), .{ .mode = .write_only });
        const map = try file.createMemoryMap(io, .{ .len = slots_size });
        return .{
            .io = io,
            .stage = stage,
            .names = names.items,
            .unless = unless.items,
            .sysroot = sysroot,
            .map = map,
            .slots = @ptrCast(@alignCast(map.memory.ptr)),
            .journal = journal,
            .end = try journal.length(io),
            .limit = @as(u64, giga) * 1_000_000_000,
            .answers_at = if (answers) try path.join(a, &.{ dir, answers_name }) else null,
        };
    }

    /// Appends one root. It is settled here, on the lane that has it.
    pub fn record(p: *Part, group: ledger.Group, root: *ledger.Root) !void {
        var arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const name = path.basename(root.dir);
        if (name.len == 0) return error.InvalidRoot;
        for (name) |ch| if (ch < 32 or ch == 127) return error.InvalidRoot;
        for (root.cells.values) |c| if (c.done > c.total) return error.InvalidRungCount;
        try root.rows.settle(a);
        var table: ledger.Table = .initFill(.empty);
        try table.getPtr(group).put(a, name, root.*);
        var out = Io.Writer.Allocating.init(a);
        try out.writer.writeInt(u64, 0, .little);
        try ledger.write(a, &out.writer, &table);
        const bytes = out.written();
        mem.writeInt(u64, bytes[0..8], bytes.len - 8, .little);
        try p.lock.lock(p.io);
        defer p.lock.unlock(p.io);
        try p.journal.writePositionalAll(p.io, bytes, p.end);
        p.end += bytes.len;
    }

    pub fn fail(p: *Part, err: anyerror) void {
        p.lock.lockUncancelable(p.io);
        defer p.lock.unlock(p.io);
        if (p.failed == null) p.failed = err;
        p.drain.store(true, .monotonic);
    }

    /// Runs beside the lanes. A crate over the limit gets no more memory, which ends it, and the lane goes on. One that
    /// asks for none cannot be stopped alone, so once every other lane is idle the process ends with it.
    pub fn watch(p: *Part) void {
        const parent = parentId();
        while (!p.finished.load(.acquire)) {
            p.io.sleep(.fromMilliseconds(50), .awake) catch return;
            // Nobody reads the journal of a worker whose parent is gone.
            if (parentId() != parent) process.exit(1);
            p.mark();
            if (p.stuck()) {
                p.map.write(p.io) catch process.exit(1);
                process.exit(over_exit);
            }
        }
    }

    fn mark(p: *Part) void {
        for (p.slots, 0..) |*s, lane| {
            const crate = s.doing();
            if (crate != Slot.idle) {
                if (@as(Work, @bitCast(s.work)).blocked()) |yes| {
                    s.looks += 1;
                    s.blocked += @intFromBool(yes);
                }
            }
            if (!Slot.isCrate(crate) or s.over == 1) continue;
            const work: Work = @bitCast(s.work);
            const spent = work.done() -| s.from;
            // The lane may have moved on while we read.
            if (s.doing() != crate or spent <= p.limit) continue;
            if (spent <= 2 * p.limit) {
                s.over = 3;
                p.budgets[lane].stop(crate);
                continue;
            }
            s.over = 1;
            p.drain.store(true, .monotonic);
        }
    }

    fn stuck(p: *const Part) bool {
        var any = false;
        for (p.slots) |*s| {
            if (s.doing() == Slot.idle or @atomicLoad(u32, &s.wait.on, .acquire) != 0) continue;
            if (s.over != 1) return false;
            any = true;
        }
        return any;
    }
};

fn parentId() i32 {
    return if (@import("builtin").os.tag == .windows) 0 else std.posix.system.getppid();
}

/// How one worker ended, and what it left.
pub const End = struct { how: enum { finished, over, crashed }, journal: S, slots: [max_lanes]Slot };

/// The parent's side: starts this program again as a worker.
pub const Workers = struct {
    a: A,
    io: Io,
    /// The corpus that the worker reads.
    corpus: S,
    dir: S,
    stage: @import("names.zig").Stage,
    /// The triple that the crates are scored for.
    target: S = @import("mod.zig").here,
    /// See `score.Options`.
    bodies: ?S = null,
    seed_only: bool = false,
    together: ?S = null,
    /// See `carry.zig`.
    answers: bool = false,
    from: ?S = null,
    forms: ?S = null,
    /// In G instructions.
    limit: u32,
    w: *Io.Writer,
    /// How many crates to score in all, for the lines of progress.
    total: usize,
    /// Crates that passed, by the inputs with which they did.
    unless: std.StringHashMapUnmanaged(u64) = .empty,
    started: u64,
    journal: Io.File,
    /// What of the journal is read.
    end: u64 = 0,
    crates: usize = 0,
    spent: Spent = .{},
    /// When the last line of progress was printed.
    said: u64,

    pub fn init(
        a: A,
        io: Io,
        corpus: S,
        dir: S,
        stage: @import("names.zig").Stage,
        limit: u32,
        total: usize,
        w: *Io.Writer,
    ) !Workers {
        const cwd = Io.Dir.cwd();
        try cwd.createDirPath(io, dir);
        cwd.deleteFile(io, try path.join(a, &.{ dir, answers_name })) catch |err|
            if (err != error.FileNotFound) return err;
        return .{
            .a = a,
            .io = io,
            .corpus = corpus,
            .dir = dir,
            .stage = stage,
            .limit = limit,
            .total = total,
            .w = w,
            .started = now(),
            .said = now(),
            .journal = try cwd.createFile(io, try path.join(a, &.{ dir, "journal" }), .{ .read = true }),
        };
    }

    /// Prints a line each 30 s while the worker is at work. Its caller does not write meanwhile.
    const Progress = struct {
        p: *Workers,
        finished: std.atomic.Value(bool) = .init(false),
        at: u64,
        n: usize,

        const every = 30 * std.time.ns_per_s;

        fn run(g: *Progress) void {
            while (!g.finished.load(.acquire)) {
                g.p.io.sleep(.fromMilliseconds(100), .awake) catch return;
                if (now() - g.p.said < every) continue;
                g.p.said = now();
                g.line() catch return;
            }
        }

        fn line(g: *Progress) !void {
            const p = g.p;
            var arena = heap.ArenaAllocator.init(heap.smp_allocator);
            defer arena.deinit();
            var fresh: ledger.Table = .initFill(.empty);
            const journal = try p.unread(arena.allocator(), g.at);
            try ledger.join(arena.allocator(), journal, &fresh);
            g.at += journal.len;
            g.n += fresh.getPtr(.corpus).count();
            const s = @as(f64, @floatFromInt(now() - p.started)) / std.time.ns_per_s;
            try p.w.print("{d} of {d} crates, {d:.0} s, {d:.1} crates/s\n", .{
                g.n,                              p.total, s,
                @as(f64, @floatFromInt(g.n)) / s,
            });
            try p.w.flush();
        }
    };

    /// The finished ledgers from `at` on.
    fn unread(p: *const Workers, a: A, at: u64) !S {
        const written = try a.alloc(u8, @intCast(try p.journal.length(p.io) - at));
        if (try p.journal.readPositionalAll(p.io, written, at) != written.len) return error.TruncatedJournal;
        return written[0..ledger.whole(written)];
    }

    pub fn run(p: *Workers, names: []const S, sysroot: bool, jobs: u32) !End {
        const cwd = Io.Dir.cwd();
        var todo = Io.Writer.Allocating.init(p.a);
        try todo.writer.print("{d} {s} {s}\n", .{
            p.limit,
            if (sysroot) "sysroot" else "-",
            if (p.answers) answers_name else "-",
        });
        for (names) |name| try todo.writer.print("{s} {x}\n", .{ name, p.unless.get(name) orelse 0 });
        const files = [_]S{ "todo", "slots" };
        var paths: [files.len]S = undefined;
        for (files, &paths, [_]S{ todo.written(), &@as([slots_size]u8, @splat(0)) }) |name, *at, text| {
            at.* = try path.join(p.a, &.{ p.dir, name });
            try cwd.writeFile(p.io, .{ .sub_path = at.*, .data = text });
        }
        const start = now();
        var argv: ArrayList(S) = .empty;
        try argv.appendSlice(p.a, &.{
            try process.executablePathAlloc(p.io, p.a),
            try fmt.allocPrint(p.a, "--part={s}", .{p.dir}),
            try fmt.allocPrint(p.a, "--stage={t}", .{p.stage}),
            try fmt.allocPrint(p.a, "--target={s}", .{p.target}),
            try fmt.allocPrint(p.a, "--jobs={d}", .{jobs}),
            p.corpus,
        });
        if (p.bodies) |at| try argv.append(p.a, try fmt.allocPrint(p.a, "--bodies={s}", .{at}));
        if (p.seed_only) try argv.append(p.a, "--seed-only");
        if (p.from) |at| try argv.append(p.a, try fmt.allocPrint(p.a, "--from={s}", .{at}));
        if (@import("mod.zig").second_file) |at| try argv.append(p.a, try fmt.allocPrint(p.a, "--second={s}", .{at}));
        if (p.forms) |at| try argv.append(p.a, try fmt.allocPrint(p.a, "--forms={s}", .{at}));
        if (p.together) |at| try argv.append(p.a, try fmt.allocPrint(p.a, "--together={s}", .{at}));
        var child = try process.spawn(p.io, .{ .stdin = .ignore, .stdout = .ignore, .argv = argv.items });
        var progress: Progress = .{ .p = p, .at = p.end, .n = p.crates };
        const thread = try std.Thread.spawn(.{}, Progress.run, .{&progress});
        const term = blk: {
            defer {
                progress.finished.store(true, .release);
                thread.join();
            }
            break :blk try child.wait(p.io);
        };
        const journal = try p.unread(p.a, p.end);
        p.end += journal.len;
        // The next worker appends.
        try p.journal.setLength(p.io, p.end);
        var end: End = .{
            .how = switch (term) {
                .exited => |code| switch (code) {
                    0 => .finished,
                    over_exit => .over,
                    // It said why on its error stream, and would say so again.
                    1 => return error.ScorerFailed,
                    else => .crashed,
                },
                .signal, .stopped, .unknown => .crashed,
            },
            .journal = journal,
            .slots = undefined,
        };
        const slots = try cwd.readFileAlloc(p.io, paths[1], p.a, .limited(slots_size + 1));
        if (slots.len != slots_size) return error.InvalidSlots;
        @memcpy(mem.asBytes(&end.slots), slots);
        p.spent.add(&end.slots, start, jobs);
        return end;
    }

    /// What the workers were told, for the ledger. Empty when they kept nothing.
    pub fn kept(p: *Workers) !S {
        if (!p.answers) return "";
        return Io.Dir.cwd().readFileAlloc(
            p.io,
            try path.join(p.a, &.{ p.dir, answers_name }),
            p.a,
            .limited(4 << 30),
        ) catch |err| if (err == error.FileNotFound) "" else err;
    }

    /// Not after an error: the journal has what was scored.
    pub fn remove(p: *Workers) void {
        p.journal.close(p.io);
        Io.Dir.cwd().deleteTree(p.io, p.dir) catch {};
    }
};

/// Where the time of the lanes went. A score takes long because of its work, because lanes stand still, because it
/// began again, or because other programs had the processors, and only this tells which.
const Spent = struct {
    workers: usize = 0,
    lanes_ns: u64 = 0,
    busy_ns: u64 = 0,
    waited_ns: u64 = 0,
    /// Without the crates that a worker had not finished when it died.
    ran_ns: u64 = 0,
    blocked_ns: u64 = 0,
    made: u64 = 0,
    read: u64 = 0,
    carried: u64 = 0,
    /// Instructions that the ones taken over cost the earlier score.
    saved: u64 = 0,
    instances: u64 = 0,

    fn add(s: *Spent, slots: []const Slot, start: u64, lanes: u32) void {
        const end = now();
        s.workers += 1;
        s.lanes_ns += (end - start) * lanes;
        for (slots) |*slot| {
            const busy = slot.busy_ns + if (slot.doing() == Slot.idle) 0 else end -| slot.since;
            s.busy_ns += busy;
            if (slot.doing() == Slot.idle) s.ran_ns += slot.ran_ns;
            if (slot.looks != 0) {
                s.blocked_ns += @trunc(@as(f64, @floatFromInt(busy)) * @as(
                    f64,
                    @floatFromInt(slot.blocked),
                ) / @as(f64, @floatFromInt(slot.looks)));
            }
            s.waited_ns += slot.wait.ns;
            s.made += slot.made;
            s.read += slot.read;
            s.carried += slot.carried;
            s.saved += slot.saved;
            s.instances += slot.instances;
        }
    }

    pub fn print(s: Spent, w: *Io.Writer) !void {
        const f = struct {
            fn seconds(ns: u64) f64 {
                return @as(f64, @floatFromInt(ns)) / std.time.ns_per_s;
            }
        }.seconds;
        try w.print(
            "{d} workers, lanes {d:.0} s: {d:.0} with a crate, which is {d:.0} running, {d:.0} blocked ({d:.0} of that for another lane's crate) and the rest without a core; processors in all {d:.0} s\n",
            .{
                s.workers,                        f(s.lanes_ns),   f(s.busy_ns),
                f(s.ran_ns),                      f(s.blocked_ns), f(s.waited_ns),
                f(processor(.children) orelse 0),
            },
        );
        if (s.made + s.read != 0) {
            try w.print("{d} checked bodies and graphs were made, and {d} read from the store\n", .{ s.made, s.read });
        }
        if (s.carried != 0) {
            try w.print(
                "code rung: {d} instances were taken over and {d} were made, which saved {d:.1} G instructions that the table counts as the earlier score did\n",
                .{ s.carried, s.instances, @as(f64, @floatFromInt(s.saved)) / 1e9 },
            );
        }
    }
};

/// Puts a root for each name and for the library into `table`. `workers.run(names, sysroot, jobs)` starts one worker.
pub fn score(
    a: A,
    workers: anytype,
    src: S,
    all: []const S,
    jobs: u32,
    limit: u32,
    w: *Io.Writer,
    table: *ledger.Table,
) !void {
    const corpus = table.getPtr(.corpus);
    const units = table.getPtr(.sysroot);
    var left = try a.dupe(S, all);
    // A crash says only which crates were in flight. Alone, one of them is the culprit.
    var alone: []const S = &.{};
    while (left.len != 0 or units.count() == 0) {
        const before = corpus.count();
        const library = units.count() == 0;
        const part = if (alone.len != 0) alone else left;
        const width = if (alone.len != 0) 1 else jobs;
        const end = try workers.run(part, library, width);
        try ledger.join(a, end.journal, table);
        workers.crates = corpus.count();
        for (corpus.keys()[before..], corpus.values()[before..]) |name, *root| {
            for (root.rows.bad.items) |row| {
                if (mem.eql(u8, row.reason, late)) try tell(w, name, root.dir, row);
            }
        }
        if (units.count() == 0) {
            const rung = std.enums.fromInt(Rung, end.slots[0].rung) orelse return error.InvalidSlots;
            try w.print("CRASH the library in {t}\n", .{rung});
            return error.LibraryNotScored;
        }
        var flight: ArrayList(S) = .empty;
        var known = false;
        for (&end.slots) |*slot| {
            if (!Slot.isCrate(slot.crate)) continue;
            if (slot.crate > part.len) return error.InvalidSlots;
            const name = part[slot.crate - 1];
            // It ended between its last row and the end of the process.
            if (corpus.contains(name)) continue;
            if (end.how == .over and slot.over == 1) {
                try convict(a, w, corpus, src, name, slot, limit);
            } else if (end.how == .crashed and slot.over == 2) {
                try convict(a, w, corpus, src, name, slot, null);
                known = true;
            } else try flight.append(a, name);
        }
        if (known) flight.clearRetainingCapacity();
        if (end.how == .crashed and !known and (width == 1 or flight.items.len == 1)) {
            for (&end.slots) |*slot| {
                if (Slot.isCrate(slot.crate) and !corpus.contains(part[slot.crate - 1])) {
                    try convict(a, w, corpus, src, part[slot.crate - 1], slot, null);
                }
            }
            flight.clearRetainingCapacity();
        }
        var kept: usize = 0;
        for (left) |name| {
            if (!corpus.contains(name)) {
                left[kept] = name;
                kept += 1;
            }
        }
        left = left[0..kept];
        if (end.how == .crashed and flight.items.len > 1) {
            alone = flight.items;
            continue;
        }
        var still: ArrayList(S) = .empty;
        for (alone) |name| if (!corpus.contains(name)) try still.append(a, name);
        alone = still.items;
        if (left.len != 0 and corpus.count() == before) return error.ScorerMadeNoProgress;
    }
}

/// A crash is our bug, and more time than the limit is something that we do not do yet.
fn convict(a: A, w: *Io.Writer, corpus: *ledger.Roots, src: S, name: S, slot: *const Slot, limit: ?u32) !void {
    const rung = std.enums.fromInt(Rung, slot.rung) orelse return error.InvalidSlots;
    const reason: S = "crash";
    const row: ledger.Row = if (limit) |s|
        try overtime(a, rung, s)
    else
        .{
            .key = std.hash.Wyhash.hash(0, reason),
            .rung = rung,
            .mark = .wrong,
            .reason = reason,
            .detail = "the scorer died here",
        };
    var root: ledger.Root = .{ .dir = try path.join(a, &.{ src, name }) };
    try root.rows.bad.append(a, row);
    try corpus.put(a, name, root);
    try tell(w, name, root.dir, row);
}

const late: S = "time";

pub fn overtime(a: A, rung: Rung, limit: u64) !ledger.Row {
    return .{
        .key = std.hash.Wyhash.hash(0, late),
        .rung = rung,
        .mark = .gap,
        .reason = late,
        .detail = try fmt.allocPrint(a, "more than {d} G instructions", .{limit}),
    };
}

fn tell(w: *Io.Writer, name: S, dir: S, row: ledger.Row) !void {
    try w.print("{s} {s} in {t}: {s}; alone: zig-out/bin/blaze-ladder {s} --rung={t}\n", .{
        if (row.mark == .wrong) "CRASH" else "TIME",
        name,
        row.rung,
        row.detail,
        dir,
        row.rung,
    });
    try w.flush();
}

test "rust.session a crate that crashes the scorer or never ends costs only its own verdict" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Behaves like a worker with `jobs` lanes that take the names in order.
    const Fake = struct {
        a: A,
        runs: usize = 0,
        crates: usize = 0,
        scored: usize = 0,

        fn put(f: *@This(), out: *Io.Writer, group: ledger.Group, name: S) !void {
            var table: ledger.Table = .initFill(.empty);
            try table.getPtr(group).put(f.a, name, .{ .dir = name });
            var one = Io.Writer.Allocating.init(f.a);
            try ledger.write(f.a, &one.writer, &table);
            try out.writeInt(u64, one.written().len, .little);
            try out.writeAll(one.written());
            f.scored += 1;
        }

        pub fn run(f: *@This(), names: []const S, sysroot: bool, jobs: u32) !End {
            f.runs += 1;
            var out = Io.Writer.Allocating.init(f.a);
            var end: End = .{ .how = .finished, .journal = "", .slots = @splat(.{}) };
            if (sysroot) try f.put(&out.writer, .sysroot, "core");
            var next: usize = 0;
            while (next < names.len and end.how == .finished) {
                const batch = names[next..@min(names.len, next + jobs)];
                for (batch, 0..) |name, lane| {
                    end.slots[lane] = .{ .crate = @intCast(next + lane + 1), .rung = @backingInt(Rung.bodies) };
                    if (mem.startsWith(u8, name, "bad")) end.how = .crashed;
                    if (mem.startsWith(u8, name, "slow") and end.how != .crashed) end.how = .over;
                }
                if (end.how == .crashed) break;
                for (batch, 0..) |name, lane| {
                    if (mem.startsWith(u8, name, "slow")) {
                        end.slots[lane].over = 1;
                    } else {
                        end.slots[lane].crate = Slot.idle;
                        try f.put(&out.writer, .corpus, name);
                    }
                }
                next += batch.len;
            }
            // What a worker that died was writing.
            if (end.how == .crashed) try out.writer.writeAll("\xff\x00\x00\x00\x00\x00\x00\x00blaze");
            end.journal = out.written()[0..ledger.whole(out.written())];
            return end;
        }
    };
    const names = [_]S{ "a", "bad1", "b", "c", "slow", "d", "bad2", "bad3", "e" };
    for ([_]u32{ 1, 2, 3, 9 }) |jobs| {
        var fake: Fake = .{ .a = a };
        var table: ledger.Table = .initFill(.empty);
        var out = Io.Writer.Allocating.init(a);
        errdefer std.debug.print("{d} jobs:\n{s}", .{ jobs, out.written() });
        try score(a, &fake, "/src", &names, jobs, 100, &out.writer, &table);
        try t.expectEqual(names.len, table.getPtr(.corpus).count());
        try t.expectEqual(6, fake.scored);
        for (table.getPtr(.corpus).keys(), table.getPtr(.corpus).values()) |name, root| {
            const bad = mem.startsWith(u8, name, "bad");
            const slow = mem.startsWith(u8, name, "slow");
            try t.expectEqual(@as(usize, @intFromBool(bad or slow)), root.rows.bad.items.len);
            if (bad) try t.expectEqualStrings("crash", root.rows.bad.items[0].reason);
            if (slow) try t.expectEqualStrings("time", root.rows.bad.items[0].reason);
        }
        for ([_]S{
            "CRASH bad1 in bodies",
            "CRASH bad3 in bodies",
            "TIME slow in bodies: more than 100 G instructions; alone: zig-out/bin/blaze-ladder /src" ++
                path.sep_str ++
                "slow --rung=bodies",
        }) |text|
            try t.expect(mem.indexOf(u8, out.written(), text) != null);
    }
}
