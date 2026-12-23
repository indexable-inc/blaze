const std = @import("std");
const eq = @import("fast/command.zig").eq;
const diagnose = @import("fast/command.zig").diagnose;
const commands = @import("project/commands.zig");
const older = @import("cli/older.zig");
const repl_cmd = @import("cli/repl_cmd.zig");
const eval_cmd = @import("cli/eval_cmd.zig");
const sig_cmd = @import("cli/sig_cmd.zig");
const Bytes = []const u8;
pub const std_options: std.Options = if (@import("builtin").os.tag == .windows) .{ .enable_segfault_handler = false } else .{};

pub fn main(init: std.process.Init) !u8 {
    var buf: [4096]u8 = undefined;
    var out = std.Io.File.Writer.initStreaming(.stdout(), init.io, &buf);
    var errors: [4096]u8 = undefined;
    var err = std.Io.File.Writer.initStreaming(.stderr(), init.io, &errors);
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    const rc = execute(init, args[1..], &out.interface, &err.interface) catch |e| blk: {
        if (e != error.Diagnosed) try err.interface.print("blaze: {t}\n", .{e});
        break :blk @as(u8, 1);
    };
    try out.interface.flush();
    try err.interface.flush();
    return rc;
}

/// Becomes the older compiler for the commands in the table of cli/older.zig, and for words after `check`, `build` and `run`
/// that this one does not know. `--old` and `--new` choose by hand.
/// Returns the words that are for this compiler, or null when they are `argv` as it is.
fn handOver(init: std.process.Init, argv: []const Bytes) !?[]const Bytes {
    const a = init.arena.allocator();
    if (eq(argv[0], "--new")) return if (argv.len == 1) diagnose("--new needs a command", .{}) else argv[1..];
    const asked = eq(argv[0], "--old");
    const unknown = (eq(argv[0], "check") and checkOptions(argv[1..]) == null) or (eq(argv[0], "build") and commands.BuildOptions.parse(argv[1..]) == null) or (eq(argv[0], "run") and try commands.RunOptions.parse(a, argv[1..][0..beforeArguments(argv[1..])]) == null);
    if (!asked and !unknown and older.row(argv[0]) == null) return null;
    const program = try std.fs.path.join(a, &.{ try std.process.executableDirPathAlloc(init.io, a), older.file });
    std.Io.Dir.cwd().access(init.io, program, .{}) catch |err| {
        if (err != error.FileNotFound) return err;
        return if (asked) diagnose("the older compiler is not installed: {s}", .{program}) else null;
    };
    var env = try init.environ_map.clone(a);
    // Releases replace both together.
    try env.put("BLAZE_NO_UPDATE_CHECK", "1");
    const words = try std.mem.concat(a, Bytes, &.{ &.{program}, argv[@intFromBool(asked)..] });
    return std.process.replace(init.io, .{ .argv = words, .environ_map = &env });
}

/// How many words stand before `--`.
fn beforeArguments(args: []const Bytes) usize {
    return for (args, 0..) |arg, i| {
        if (eq(arg, "--")) break i;
    } else args.len;
}

fn checkOptions(args: []const Bytes) ?struct { of: Bytes, fresh: bool } {
    const fresh = args.len != 0 and eq(args[0], "--fresh");
    const rest = args[@intFromBool(fresh)..];
    if (rest.len > 1 or (rest.len == 1 and std.mem.startsWith(u8, rest[0], "-"))) return null;
    return .{ .of = if (rest.len == 0) "." else rest[0], .fresh = fresh };
}

fn execute(init: std.process.Init, argv: []const Bytes, stdout: *std.Io.Writer, stderr: *std.Io.Writer) !u8 {
    if (argv.len == 0) return diagnose("missing command, see blaze --help", .{});
    return serve(init, try handOver(init, argv) orelse argv, stdout, stderr);
}

/// One line a command, so that two branches can each add one.
const help =
    "blaze check [--fresh] [DIR | FILE.rs]\n" ++
    "blaze build [DIR | FILE.rs] [--bin NAME] [--target TRIPLE] [-o PATH]\n" ++
    "blaze run [DIR | FILE.rs | github:OWNER/REPO[@REF]] [--bin NAME] [--grant net | fs=ro:PATH | fs=rw:PATH] [-- ARGS]\n" ++
    repl_cmd.usage ++ "\n" ++
    eval_cmd.usage ++ "\n" ++
    sig_cmd.usage ++ "\n" ++
    "blaze test [--rerun] [--why] [DIR | FILE.rs] [--bin NAME] [-- ARGS]\n" ++
    "blaze mono FILE -o OUT\n" ++
    "blaze know [PATH | WORDS]\n" ++
    "blaze gpu run|emit ...\n" ++
    "blaze deploy --code FILE ...\n" ++
    "blaze self update [--check]\n" ++
    "blaze env | store ...\n" ++
    "blaze --version\n" ++
    "blaze --old | --new COMMAND   with the older compiler of a release, or with this one. The older one serves clean, explain and more: blaze --old --help\n";

fn serve(init: std.process.Init, argv: []const Bytes, stdout: *std.Io.Writer, stderr: *std.Io.Writer) !u8 {
    const cmd = argv[0];
    if (@import("builtin").os.tag == .windows and eq(cmd, @import("cli/worker/windows.zig").marker)) return @import("cli/worker/windows.zig").entry(init.io);
    const args = argv[1..];
    const a = init.arena.allocator();
    const io = init.io;
    const json = for (args) |arg| {
        if (eq(arg, "--json")) break true;
    } else false;
    const ci = @import("fast/os_fast.zig").lookupEnv(init.minimal.environ, "CI") != null;
    var rows: @import("project/rows.zig").Rows = .{ .a = a, .count_only = true };
    if (eq(cmd, "check")) {
        const o = checkOptions(args) orelse return diagnose("usage: blaze check [--fresh] [DIR | FILE.rs]", .{});
        const status = try commands.checkRows(io, o.of, if (o.fresh) .fresh else .kept, stderr, &rows, false);
        try rows.hint(stderr, json, ci);
        return status;
    }
    if (eq(cmd, "sig")) return sig_cmd.run(a, io, args, stdout, stderr);
    if (eq(cmd, "world")) {
        const o = try commands.WorldOptions.parse(a, args) orelse return diagnose("usage: blaze world DIR [--bin NAME] [--features A,B | --all-features] [--tests] [--graphs [--reached]]", .{});
        return commands.world(io, o, stdout, stderr);
    }
    if (eq(cmd, "build")) {
        const o = commands.BuildOptions.parse(args) orelse return diagnose("usage: blaze build [DIR | FILE.rs] [--bin NAME] [--target TRIPLE] [-o PATH]", .{});
        const status = try commands.buildRows(io, o, stderr, &rows);
        try rows.hint(stderr, json, ci);
        return status;
    }
    if (eq(cmd, "eval")) return eval_cmd.run(a, io, args, stdout, stderr);
    if (eq(cmd, "repl")) return repl_cmd.run(a, io, args, stdout, stderr);
    if (eq(cmd, "run")) {
        const end = beforeArguments(args);
        const o = try commands.RunOptions.parse(a, args[0..end]) orelse return diagnose("usage: blaze run [DIR | FILE.rs | github:OWNER/REPO[@REF]] [--bin NAME] [--grant net | fs=ro:PATH | fs=rw:PATH] [-- ARGS]", .{});
        return commands.run(io, o, args[@min(end + 1, args.len)..], stderr);
    }
    if (eq(cmd, "test")) {
        const end = beforeArguments(args);
        const o = try commands.TestOptions.parse(a, args[0..end]) orelse return diagnose("usage: blaze test [--rerun] [--why] [DIR | FILE.rs] [--bin NAME] [-- ARGS]", .{});
        const status = try commands.runTestsRows(io, o, args[@min(end + 1, args.len)..], stderr, &rows);
        try rows.hint(stderr, json, ci);
        return status;
    }
    if (eq(cmd, "mono")) return @import("ladder/code.zig").native(a, io, args, stdout, @import("fast/os_fast.zig").lookupEnv(init.minimal.environ, "HOME") orelse return error.MissingHome);
    if (eq(cmd, "know")) return @import("know/mod.zig").command(a, io, .cwd(), args, stdout);
    if (eq(cmd, "self")) return @import("cli/self_cmd.zig").command(init, args, stdout);
    if (eq(cmd, "env")) return @import("cli/env_cmd.zig").command(init, args, stdout);
    if (eq(cmd, "store")) return @import("cli/store_cmd.zig").cmdStore(init, args, stdout);
    if (eq(cmd, "deploy")) return @import("cli/deploy_cmd.zig").run(init, args, stdout);
    if (eq(cmd, "gpu")) return @import("cli/gpu_cmd.zig").command(init.gpa, io, args, stdout);
    for ([_]Bytes{ "mcp", "climb" }) |name| if (eq(cmd, name)) {
        try stderr.print("blaze {s}: not supported by the new compiler yet\n", .{cmd});
        return 2;
    };
    if (eq(cmd, "--version") or eq(cmd, "-V") or eq(cmd, "version")) {
        try stdout.print("blaze {s}\n", .{@import("sources").version});
        return 0;
    }
    if (eq(cmd, "--help") or eq(cmd, "-h") or eq(cmd, "help")) {
        try stdout.writeAll(help);
        return 0;
    }
    return diagnose("unknown command '{s}', see blaze --help", .{cmd});
}
