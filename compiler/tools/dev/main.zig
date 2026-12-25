//! `dev COMMAND`: the maintainer's tools, one program for every system. `zig build dev` (in compiler/) puts it in
//! compiler/tools/bin, beside a copy named `zig` that queues heavy builds; every other step of the build does so too. A
//! command is a file here with `usage` and `run`. Processes start only through run.zig, where an exit code cannot be
//! lost.
const std = @import("std");
const Dev = @import("run.zig").Dev;
const Exit = @import("run.zig").Exit;
const S = []const u8;
const mem = std.mem;

const zig_name = "zig";

const commands = .{
    .{ "ask", @import("ask.zig") },
    .{ "asm-cases", @import("asm_cases.zig") },
    .{ "asm-diff", @import("asm_diff.zig") },
    .{ "c-oracle", @import("c_oracle.zig") },
    .{ "ci", @import("ci.zig") },
    .{ "claim", @import("claim.zig") },
    .{ "commands", @import("commands.zig") },
    .{ "docs", @import("docs.zig") },
    .{ "ecosystem", @import("ecosystem.zig") },
    .{ "end-impl", @import("end_impl.zig") },
    .{ "evex-rows", @import("evex_rows.zig") },
    .{ "explanation", @import("explanation.zig") },
    .{ "fast", @import("fast.zig") },
    .{ "foreign", @import("foreign.zig") },
    .{ "gate", @import("gate.zig") },
    .{ "homes", @import("homes.zig") },
    .{ "host", @import("host.zig") },
    .{ "join", @import("join.zig") },
    .{ "join-check", @import("join_check.zig") },
    .{ "land", @import("land.zig") },
    .{ "mains", @import("mains.zig") },
    .{ "mono-trees", @import("mono_trees.zig") },
    .{ "profile", @import("profile.zig") },
    .{ "jank", @import("jank.zig") },
    .{ "reach", @import("reach.zig") },
    .{ "round", @import("round.zig") },
    .{ "rustc", @import("rustc.zig") },
    .{ "rules", @import("rules.zig") },
    .{ "tidy", @import("tidy.zig") },
    .{ "trim", @import("trim.zig") },
    .{ "two-modes", @import("two_modes.zig") },
    .{ "vendor", @import("vendor.zig") },
    .{ "versus", @import("versus.zig") },
    .{ zig_name, @import("slot.zig") },
    .{ "zig-fast", @import("zig_fast.zig") },
};

pub fn main(init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    var args = try a.alloc(S, 0);
    for (try init.minimal.args.toSlice(a)) |arg| {
        args = try a.realloc(args, args.len + 1);
        args[args.len - 1] = arg;
    }
    if (args.len == 0) return error.NoProgramName;
    const as_zig = mem.eql(u8, std.fs.path.stem(args[0]), zig_name);
    args = args[1..];
    // The build runs this program from its cache, so it says where the checkout is.
    const mark = "--root=";
    var root: ?S = null;
    if (!as_zig and args.len > 0 and mem.startsWith(u8, args[0], mark)) {
        root = args[0][mark.len..];
        args = args[1..];
    }
    var d: Dev = try .init(init, root);
    if (as_zig) return d.end(zig_name, @import("slot.zig").run(&d, args));
    if (args.len == 0) return usage(&d, null);
    inline for (commands) |command| {
        if (mem.eql(u8, args[0], command[0])) {
            for (args[1..]) |arg| {
                if (mem.eql(u8, arg, "--")) break;
                // What follows `dev zig` or `dev rustc` is for them.
                if (mem.eql(u8, arg, "--help") and
                    !mem.eql(u8, command[0], zig_name) and
                    !mem.eql(u8, command[0], "rustc"))
                {
                    try d.say("{s}", .{command[1].usage});
                    return 0;
                }
            }
            const result: anyerror!Exit = command[1].run(&d, args[1..]);
            if (result) |_| {} else |err| if (err == error.Usage) try d.note("{s}", .{command[1].usage});
            return d.end(command[0], result);
        }
    }
    return usage(&d, args[0]);
}

fn usage(d: *Dev, unknown: ?S) !u8 {
    if (unknown) |name| try d.note("dev: no command `{s}`\n", .{name});
    inline for (commands) |command| {
        const text: S = command[1].usage;
        try d.note("{s}\n", .{text[0 .. mem.findScalar(u8, text, '\n') orelse text.len]});
    }
    try d.note("dev COMMAND --help says more\n", .{});
    return 2;
}

test {
    inline for (commands) |command| std.testing.refAllDecls(command[1]);
}
