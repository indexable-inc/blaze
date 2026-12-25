//! Where two programs spend their time: how much each needs, measured in turns, and samples of where it goes.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const samples = @import("asm_samples.zig");
const versus = @import("versus.zig");
const Dev = r.Dev;
const S = []const u8;
const fmt = std.fmt;
const mem = std.mem;

/// Fewer samples say too little about where the time goes, so a short program runs again.
const samples_enough = 4000;
const sample_runs_max = 12;
/// Shares differ from run to run by more than chance alone explains, and one run cannot show by how much.
const sample_runs_min = 3;

pub const Counters = struct { cycles: u64 = 0, instructions: u64 = 0, wall_ms: u64 = 0 };

pub const Time = struct {
    /// The median of each by itself.
    middle: Counters,
    /// How far the middle half of the runs is apart. A single slow run on a busy machine does not count.
    low: Counters,
    high: Counters,
    where: []const samples.Samples,
};

pub const Job = struct {
    exe: S,
    args: []const S,
    cwd: S,
    /// A file that is its input.
    reads: ?S = null,
    locale: S = "C",
};

/// Runs A and B in turns, `runs` times each, and then with the sampler inside.
pub fn measure(d: *Dev, jobs: [2]Job, runs: usize) ![2]Time {
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.RequiresAppleSilicon;
    const work = try d.scratch();
    defer d.discard(work);
    var all: [2][]Counters = undefined;
    for (&all) |*list| list.* = try d.a.alloc(Counters, runs);
    for (0..runs) |round| {
        for (0..2) |slot| {
            const side = slot ^ (round % 2);
            all[side][round] = try once(d, work, jobs[side], null);
        }
    }
    const where = try sampled(d, work, jobs, runs);
    var out: [2]Time = undefined;
    for (&out, all, where) |*time, list, one| {
        time.* = .{
            .middle = pick(list, list.len / 2),
            .low = pick(list, list.len / 4),
            .high = pick(list, list.len - 1 - list.len / 4),
            .where = one,
        };
    }
    return out;
}

/// The one at this place when each counter is sorted.
fn pick(list: []const Counters, at: usize) Counters {
    var out: Counters = .{};
    inline for (@typeInfo(Counters).@"struct".field_names) |name| {
        var sorted: [64]u64 = undefined;
        for (list, sorted[0..list.len]) |one, *to| to.* = @field(one, name);
        mem.sort(u64, sorted[0..list.len], {}, std.sort.asc(u64));
        @field(out, name) = sorted[at];
    }
    return out;
}

/// Counters are read inside the sandbox, so its own start is not in them.
fn once(d: *Dev, work: S, job: Job, sampler: ?S) !Counters {
    const log = try d.path(&.{ work, "time" });
    const errors = try d.path(&.{ work, "log" });
    const head = [_]S{
        "/usr/bin/sandbox-exec", "-D",           try d.fmt("MAY={s}", .{work}),
        "-p",                    versus.profile, "/usr/bin/time",
        "-l",                    "-o",           log,
    };
    // The system takes these from its own programs, so they are given at the last moment.
    const with: []const S = if (sampler) |library| &.{
        "/usr/bin/env",
        try d.fmt("DYLD_INSERT_LIBRARIES={s}", .{library}),
        try d.fmt("{s}={s}", .{ samples.variable, try d.path(&.{ work, "samples" }) }),
    } else &.{};
    const code = d.runFor(.{
        .cwd = job.cwd,
        .env = &.{ .{ "LC_ALL", job.locale }, .{ "TMPDIR", work } },
        .reads = job.reads,
        .argv = try mem.concat(d.a, S, &.{ &head, with, &.{job.exe}, job.args }),
        .answer = "/dev/null",
        .log = errors,
        .tail = 8,
    }, &.{ 0, 1 }) catch |err| {
        try d.note("asm-diff: {s} does not run with these arguments\n", .{job.exe});
        return err;
    };
    _ = code;
    const text = try d.read(log);
    return .{
        .cycles = try versus.counter(text, "cycles elapsed"),
        .instructions = try versus.counter(text, "instructions retired"),
        .wall_ms = 10 * try versus.hundredths(text),
    };
}

/// In turns too: other work on the machine moves the time from one place in a program to another.
fn sampled(d: *Dev, work: S, jobs: [2]Job, runs: usize) ![2][]const samples.Samples {
    const library = try d.path(&.{ d.compiler, "tools", "bin", "libdev-sampler.dylib" });
    if (!try d.exists(library)) {
        try d.note("asm-diff: {s} is missing: `zig build dev` in compiler/ makes it\n", .{library});
        return error.Refused;
    }
    var out: [2]std.ArrayList(samples.Samples) = .{ .empty, .empty };
    var count: [2]usize = .{ 0, 0 };
    for (0..@max(sample_runs_max, runs)) |round| {
        if (round >= @max(sample_runs_min, runs) and @min(count[0], count[1]) >= samples_enough) break;
        for (0..2) |slot| {
            const side = slot ^ (round % 2);
            const got = try sampledOnce(d, work, jobs[side], library);
            try out[side].append(d.a, got);
            count[side] += got.list.len;
        }
    }
    if (@min(count[0], count[1]) == 0) return error.NoSamples;
    return .{ out[0].items, out[1].items };
}

fn sampledOnce(d: *Dev, work: S, job: Job, library: S) !samples.Samples {
    const file = try d.path(&.{ work, "samples" });
    {
        const empty = try std.Io.Dir.cwd().createFile(d.io, file, .{});
        defer empty.close(d.io);
        try empty.setLength(d.io, samples.file_size);
    }
    _ = try once(d, work, job, library);
    const tmp = std.heap.page_allocator;
    const bytes = try std.Io.Dir.cwd().readFileAlloc(d.io, file, tmp, .limited(samples.file_size + 1));
    defer tmp.free(bytes);
    return samples.read(d.a, bytes) catch |err| {
        if (err != error.SamplerDidNotStart) return err;
        try d.note("asm-diff: {s} refuses the sampler. A hardened program must be signed anew.\n", .{job.exe});
        return error.Refused;
    };
}
