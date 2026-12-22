//! What a branch must pass before it lands.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const mains = @import("mains.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev gate                      `zig build gate`: tests, format, type checks for Linux and Windows
    \\  On an Apple Silicon Mac at the same time the same tests as an x86-64 program under Rosetta, because the native
    \\  suite executes no x86 code.
    \\
;

const rosetta = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 0) return error.Usage;
    try mains.wait(d);
    const logs = try d.scratch();
    const both = [_]r.Step{
        .{ .argv = try d.self(&.{ "zig", "build", "gate", "--summary", "all" }), .cwd = d.compiler, .log = try d.path(&.{ logs, "gate" }) },
        .{ .argv = try d.self(&.{ "fast", "test", "gate" }), .log = try d.path(&.{ logs, "x86-64" }) },
    };
    const steps = both[0..if (rosetta) 2 else 1];
    const ok = try d.each(steps);
    for (steps, ok) |step, one| if (!one) try failures(d, step.log.?);
    // The logs stay.
    if (std.mem.findScalar(bool, ok, false) != null) return .fail;
    defer d.discard(logs);
    const native = try d.read(both[0].log.?);
    try d.say("{s}\n", .{try passed(native)});
    if (rosetta) {
        const other = try d.read(both[1].log.?);
        // Skipped only there: the test needs an aarch64 host.
        const count = (try r.without(d.a, try skipped(d, other), try skipped(d, native))).len;
        try d.say("x86-64 under Rosetta: {s}; {d} of the skipped need aarch64\n", .{ try passed(other), count });
    }
    return .ok;
}

/// A suite that did not say how many passed has not run.
fn passed(log: S) !S {
    var lines = r.lines(log);
    while (lines.next()) |line| if (r.has(line, " passed, ")) return line;
    return error.NoTestsRan;
}

fn skipped(d: *Dev, log: S) ![]S {
    var list: std.ArrayList(S) = .empty;
    var lines = r.lines(log);
    while (lines.next()) |line| if (r.starts(line, "SKIP ")) try list.append(d.a, line);
    return r.sorted(list.items);
}

fn failures(d: *Dev, log: S) !void {
    const text = try d.read(log);
    var lines = r.lines(text);
    var count: usize = 0;
    while (lines.next()) |line| {
        if (count == 40) return;
        const told = r.starts(line, "FAIL") or r.starts(line, "dev") or r.has(line, "error:") or r.has(line, " passed, ") or r.has(line, "no test has");
        if (!told) continue;
        try d.note("{s}\n", .{line});
        count += 1;
    }
    if (count == 0) try d.note("{s}\n", .{r.tail(text, 20)});
}
