//! Do the commands that people run say what the score says?
const std = @import("std");
const r = @import("run.zig");
const mains = @import("mains.zig");
const Dev = r.Dev;
const S = []const u8;

pub const usage =
    \\dev commands OUT [A-B]        `blaze check` and `blaze build` on the crates of those ranks (default 1-30)
    \\  OUT/commands: each package where they differ from the score and how, programs that are not built, then time and
    \\  instructions of a first check, a second one, one after an added line, and two builds. OUT/src: the copies.
    \\  LEDGER=F compares with that ledger; without it this scores the same ranks first, up to flow. JOBS=6 threads.
    \\
;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len < 1 or args.len > 2) return error.Usage;
    const out = try d.makeDir(args[0]);
    const ranks = try d.fmt("--ranks={s}", .{if (args.len == 2) args[1] else "1-30"});
    const jobs = try d.fmt("{d}", .{try d.number("JOBS") orelse 6});
    try d.env.put("BLAZE_JOBS", jobs);
    const given = if (d.isSet("LEDGER")) try d.real(d.env.get("LEDGER").?) else null;
    try std.process.setCurrentPath(d.io, d.compiler);
    try d.run(.{ .argv = try d.self(&.{ "zig", "build", "ladder-score", "user" }) });
    try mains.wait(d);
    const ladder = try d.path(&.{ d.compiler, "zig-out", "bin", "blaze-ladder" });
    const ledger = given orelse ledger: {
        const own = try d.path(&.{ out, "ledger" });
        try d.run(.{
            .argv = &.{
                ladder,                            "--score",
                "--rung=flow",                     ranks,
                try d.fmt("--ledger={s}", .{own}), try d.fmt("--jobs={s}", .{jobs}),
            },
            .log = try d.path(&.{ out, "score" }),
            .tail = 5,
        });
        break :ledger own;
    };
    const told = try d.path(&.{ out, "commands" });
    try d.run(.{
        .argv = &.{
            ladder,
            "--commands",
            try d.path(&.{ d.compiler, "zig-out", "bin", "blaze-user" }),
            ledger,
            out,
            ranks,
        },
        .log = told,
        .tail = 5,
    });
    try d.say("{s}", .{try d.read(told)});
    return .ok;
}
