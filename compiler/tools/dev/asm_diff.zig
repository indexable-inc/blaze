//! `dev asm-diff`: where two programs that do the same differ in the quality of their machine code. The program as
//! graphs is asm_flow.zig, the partners asm_match.zig, the cost of code asm_cost.zig, the time asm_time.zig, and what
//! is worth saying asm_findings.zig.
const std = @import("std");
const r = @import("run.zig");
const findings = @import("asm_findings.zig");
const flow = @import("asm_flow.zig");
const images = @import("asm_image.zig");
const timing = @import("asm_time.zig");
const weighing = @import("asm_weight.zig");
const Writer = @import("asm_text.zig").Writer;
const Dev = r.Dev;
const S = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;

pub const usage =
    \\dev asm-diff A B [--run "ARGS"] [--run-b "ARGS"] [--dir DIR] [--stdin FILE] [--runs N] [--top N] [--json]
    \\dev asm-diff ROW.json [...]   both programs and their input, as `dev versus --artifacts DIR` saved them
    \\  Two ARM64 programs that do the same, Mach-O or ELF: where A's machine code is worse than B's, the most
    \\  costly first, with the likely cause, the instructions that show it and how sure each match is.
    \\  --run "ARGS"    runs both in a sandbox, takes the time in turns and samples where it goes. Without it the
    \\                  weights are a guess from loops. macOS on Apple silicon only
    \\  --run-b "ARGS"  other arguments for B
    \\  --dir DIR       where they run, default here
    \\  --stdin FILE    their input
    \\  --runs N        timed runs of each, and as many with samples, default 5
    \\  --top N         findings to show, default 5
    \\  --json          the same as rows
    \\
;

const runs_max = 50;

const Asked = struct {
    exes: [2]S,
    names: [2]S,
    args: [2]?[]const S = .{ null, null },
    dir: S = ".",
    stdin: ?S = null,
    locale: S = "C",
    runs: usize = 5,
    top: usize = 5,
    json: bool = false,
};

fn read(d: *Dev, argv: []const S) !Asked {
    var files: ArrayList(S) = .empty;
    var asked: Asked = .{ .exes = undefined, .names = undefined };
    var i: usize = 0;
    while (i < argv.len) : (i += 1) {
        const arg = argv[i];
        if (r.eql(arg, "--json")) {
            asked.json = true;
            continue;
        }
        if (!r.starts(arg, "--")) {
            try files.append(d.a, arg);
            continue;
        }
        i += 1;
        if (i == argv.len) return error.Usage;
        const value = argv[i];
        if (r.eql(arg, "--run")) {
            asked.args[0] = try words(d, value);
        } else if (r.eql(arg, "--run-b")) {
            asked.args[1] = try words(d, value);
        } else if (r.eql(arg, "--dir")) {
            asked.dir = value;
        } else if (r.eql(arg, "--stdin")) {
            asked.stdin = try d.real(value);
        } else if (r.eql(arg, "--runs")) {
            asked.runs = std.fmt.parseInt(usize, value, 10) catch return error.Usage;
            if (asked.runs == 0 or asked.runs > runs_max) return error.Usage;
        } else if (r.eql(arg, "--top")) {
            asked.top = std.fmt.parseInt(usize, value, 10) catch return error.Usage;
        } else return error.Usage;
    }
    if (files.items.len == 1 and mem.endsWith(u8, files.items[0], ".json")) {
        try fromRow(d, files.items[0], &asked);
    } else {
        if (files.items.len != 2) return error.Usage;
        asked.exes = files.items[0..2].*;
    }
    asked.names = asked.exes;
    for (&asked.exes) |*exe| exe.* = try d.real(exe.*);
    if (asked.args[1] == null) asked.args[1] = asked.args[0];
    if (asked.args[0] == null and asked.args[1] != null) return error.Usage;
    return asked;
}

fn words(d: *Dev, text: S) ![]const S {
    var out: ArrayList(S) = .empty;
    var it = mem.tokenizeScalar(u8, text, ' ');
    while (it.next()) |word| try out.append(d.a, word);
    return out.items;
}

/// What `dev versus` wrote for one workload.
const Row = struct {
    scale: u64,
    ours: ?S,
    theirs: ?S,
    args: []const S,
    rival_args: []const S,
    stdin: ?S,
    locale: S,
};

fn fromRow(d: *Dev, file: S, asked: *Asked) !void {
    const row = try std.json.parseFromSliceLeaky(Row, d.a, try d.read(file), .{ .ignore_unknown_fields = true });
    const dir = std.fs.path.dirname(try d.real(file)).?;
    if (row.ours == null or row.theirs == null) {
        try d.note("asm-diff: {s} has only one program\n", .{file});
        return error.Refused;
    }
    asked.exes = .{ try d.path(&.{ dir, row.ours.? }), try d.path(&.{ dir, row.theirs.? }) };
    asked.dir = try d.path(&.{ dir, try d.fmt("x{d}", .{row.scale}) });
    asked.args = .{ try scaled(d, row.args, row.scale), try scaled(d, row.rival_args, row.scale) };
    asked.locale = row.locale;
    if (row.stdin) |name| asked.stdin = try d.path(&.{ asked.dir, name });
}

fn scaled(d: *Dev, args: []const S, scale: u64) ![]const S {
    const out = try d.a.dupe(S, args);
    for (out) |*arg| {
        if (r.eql(arg.*, "{scale}")) arg.* = try d.fmt("{d}", .{scale});
        if (r.eql(arg.*, "{scale+1}")) arg.* = try d.fmt("{d}", .{scale + 1});
    }
    return out;
}

fn load(d: *Dev, exe: S) !flow.Program {
    const image = images.parse(d.a, try d.read(exe)) catch |err| {
        try d.note("asm-diff: {s}: {t}. It reads ARM64 programs, Mach-O or ELF.\n", .{ exe, err });
        return error.Refused;
    };
    const work = try d.scratch();
    defer d.discard(work);
    const out = try d.path(&.{ work, "listing" });
    try d.run(.{ .argv = &.{ "objdump", "-d", "-l", "--no-show-raw-insn", exe }, .answer = out });
    return flow.build(d.a, image, try d.read(out)) catch |err| {
        try d.note("asm-diff: cannot read objdump's listing of {s}: {t}. It must be LLVM's objdump.\n", .{ exe, err });
        return error.Refused;
    };
}

pub fn run(d: *Dev, argv: []const S) !r.Exit {
    const asked = try read(d, argv);
    var programs: [2]flow.Program = undefined;
    var inputs: [2]findings.Input = undefined;
    for (&programs, &inputs, asked.exes) |*program, *input, exe| {
        program.* = try load(d, exe);
        input.* = .{ .side = try .init(d.a, program), .weights = undefined, .cycles = null, .instructions = null };
    }
    if (asked.args[0] != null) try measure(d, asked, &inputs) else for (&inputs) |*input| {
        input.weights = try weighing.guessed(d.a, input.side);
    }
    const report = try findings.analyse(d.a, inputs, .{});
    var writer: Writer = .{
        .a = d.a,
        .sides = .{ inputs[0].side, inputs[1].side },
        .names = asked.names,
        .report = report,
    };
    try d.say("{s}", .{if (asked.json) try writer.json() else try writer.text(asked.top)});
    return .ok;
}

fn measure(d: *Dev, asked: Asked, inputs: *[2]findings.Input) !void {
    var jobs: [2]timing.Job = undefined;
    for (&jobs, asked.exes, asked.args) |*job, exe, args| job.* = .{
        .exe = exe,
        .args = args.?,
        .cwd = try d.real(asked.dir),
        .reads = asked.stdin,
        .locale = asked.locale,
    };
    for (inputs, try timing.measure(d, jobs, asked.runs)) |*input, time| {
        input.weights = try weighing.measured(d.a, input.side, time.where);
        const middle: f64 = @floatFromInt(time.middle.cycles);
        input.cycles = middle;
        input.instructions = @floatFromInt(time.middle.instructions);
        // The standard error of a median, from the middle half of a normal distribution.
        const half: f64 = @floatFromInt(time.high.cycles - time.low.cycles);
        input.spread = 0.93 * half / middle / @sqrt(@as(f64, @floatFromInt(asked.runs)));
    }
}

test {
    _ = @import("asm_pairs.zig");
}
