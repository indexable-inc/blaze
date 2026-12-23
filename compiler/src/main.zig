const std = @import("std");
const eq = @import("fast/command.zig").eq;
const diagnose = @import("fast/command.zig").diagnose;
const commands = @import("project/commands.zig");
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

fn execute(init: std.process.Init, argv: []const Bytes, stdout: *std.Io.Writer, stderr: *std.Io.Writer) !u8 {
    if (argv.len == 0) return diagnose("missing command, see blaze --help", .{});
    const cmd = argv[0];
    if (@import("builtin").os.tag == .windows and eq(cmd, @import("cli/worker/windows.zig").marker)) return @import("cli/worker/windows.zig").entry(init.io);
    const args = argv[1..];
    const a = init.arena.allocator();
    const io = init.io;
    if (eq(cmd, "check")) {
        const fresh = args.len != 0 and eq(args[0], "--fresh");
        const rest = args[@intFromBool(fresh)..];
        if (rest.len > 1 or (rest.len == 1 and std.mem.startsWith(u8, rest[0], "-"))) return diagnose("usage: blaze check [--fresh] [DIR | FILE.rs]", .{});
        return commands.check(io, if (rest.len == 0) "." else rest[0], if (fresh) .fresh else .kept, stderr);
    }
    if (eq(cmd, "world")) {
        const named = args.len == 3 and eq(args[1], "--bin");
        if (args.len == 0 or !(args.len == 1 or named) or std.mem.startsWith(u8, args[0], "-")) return diagnose("usage: blaze world DIR [--bin NAME]", .{});
        return commands.world(io, args[0], if (named) args[2] else null, stdout, stderr);
    }
    if (eq(cmd, "build")) {
        const o = commands.BuildOptions.parse(args) orelse return diagnose("usage: blaze world DIR [--bin NAME]\nblaze build [DIR | FILE.rs] [--bin NAME] [--target TRIPLE] [-o PATH]", .{});
        return commands.build(io, o, stderr);
    }
    if (eq(cmd, "run") or eq(cmd, "test")) {
        const end = for (args, 0..) |arg, i| {
            if (eq(arg, "--")) break i;
        } else args.len;
        const o = commands.BuildOptions.parse(args[0..end]) orelse return diagnose("usage: blaze {s} [DIR | FILE.rs] [--bin NAME] [-- ARGS]", .{cmd});
        if (eq(cmd, "test")) return commands.runTests(io, o, args[@min(end + 1, args.len)..], stderr);
        return commands.run(io, o, args[@min(end + 1, args.len)..], stderr);
    }
    if (eq(cmd, "mono")) return @import("ladder/code.zig").native(a, io, args, stdout, @import("fast/os_fast.zig").lookupEnv(init.minimal.environ, "HOME") orelse return error.MissingHome);
    if (eq(cmd, "know")) return @import("know/mod.zig").command(a, io, .cwd(), args, stdout);
    if (eq(cmd, "toolchain") or eq(cmd, "self")) return @import("cli/toolchain_cmd.zig").command(init, cmd, args, stdout);
    if (eq(cmd, "env")) return @import("cli/env_cmd.zig").command(init, args, stdout);
    if (eq(cmd, "store")) return @import("cli/store_cmd.zig").cmdStore(init, args, stdout);
    if (eq(cmd, "deploy")) return @import("cli/deploy_cmd.zig").run(init, args, stdout);
    if (eq(cmd, "gpu")) return @import("cli/gpu_cmd.zig").command(init.gpa, io, args, stdout);
    for ([_]Bytes{ "repl", "eval", "mcp", "climb" }) |name| if (eq(cmd, name)) {
        try stderr.print("blaze {s}: not supported by the new compiler yet\n", .{cmd});
        return 2;
    };
    if (eq(cmd, "--version") or eq(cmd, "-V") or eq(cmd, "version")) {
        try stdout.print("blaze {s}\n", .{@import("store/toolchain.zig").current_version});
        return 0;
    }
    if (eq(cmd, "--help") or eq(cmd, "-h") or eq(cmd, "help")) {
        try stdout.writeAll("blaze check [--fresh] [DIR | FILE.rs]\nblaze build [DIR | FILE.rs] [--bin NAME] [--target TRIPLE] [-o PATH]\nblaze run [DIR | FILE.rs] [--bin NAME] [-- ARGS]\nblaze test [DIR | FILE.rs] [--bin NAME] [-- ARGS]\nblaze mono FILE -o OUT\nblaze know [PATH | WORDS]\nblaze gpu run|emit ...\nblaze deploy --code FILE ...\nblaze toolchain | self | env | store ...\nblaze --version\n");
        return 0;
    }
    return diagnose("unknown command '{s}', see blaze --help", .{cmd});
}
