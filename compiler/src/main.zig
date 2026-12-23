const std = @import("std");
const eq = @import("fast/command.zig").eq;
const diagnose = @import("fast/command.zig").diagnose;
const commands = @import("project/commands.zig");
const older = @import("cli/older.zig");
const repl_cmd = @import("cli/repl_cmd.zig");
const eval_cmd = @import("cli/eval_cmd.zig");
const mcp_cmd = @import("cli/mcp_cmd.zig");
const sig_cmd = @import("cli/sig_cmd.zig");
const wasm_cmd = @import("cli/wasm_cmd.zig");
const packages = @import("sources").packages;
const Package = std.meta.Child(@TypeOf(packages));
const Bytes = []const u8;
pub const std_options: std.Options = if (@import("builtin").os.tag == .windows) .{ .enable_segfault_handler = false } else .{};

pub fn main(init: std.process.Init) !u8 {
    const timer = @import("accel/platform.zig").Timer.start();
    defer timer.report("main");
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
    // Even malformed native goal flags should get this compiler's usage.
    if (eq(argv[0], "build") or eq(argv[0], "run")) {
        for (argv[1..][0..beforeArguments(argv[1..])]) |word| if (eq(word, "--opt")) return null;
    }
    if (eq(argv[0], "build") and wasm_cmd.requested(argv[1..])) return null;
    const asked = eq(argv[0], "--old");
    const unknown = if (eq(argv[0], "run")) switch (try runRoute(a, argv[1..])) {
        .catalog => return null,
        .legacy => true,
        .normal => false,
    } else (eq(argv[0], "check") and checkOptions(argv[1..]) == null) or (eq(argv[0], "build") and commands.BuildOptions.parse(argv[1..]) == null);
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

fn catalogName(word: Bytes) bool {
    if (eq(word, ".") or eq(word, "..") or std.mem.endsWith(u8, word, ".rs")) return false;
    if (std.mem.findAny(u8, word, "/\\") != null) return false;
    if (word.len >= 2 and std.ascii.isAlphabetic(word[0]) and word[1] == ':') return false;
    return !std.mem.startsWith(u8, word, "github:") and !std.mem.startsWith(u8, word, "gh:");
}

/// The older compiler treats a bare package name as a local directory.
/// A word after an unsupported flag can instead be that flag's argument.
fn runRoute(a: std.mem.Allocator, words: []const Bytes) !enum { catalog, legacy, normal } {
    const args = words[0..beforeArguments(words)];
    if (try commands.RunOptions.parse(a, args)) |o| return if (catalogName(o.build.dir)) .catalog else .normal;
    if (args.len != 0 and !std.mem.startsWith(u8, args[0], "-") and catalogName(args[0])) return .catalog;
    for (args) |arg| if (std.mem.startsWith(u8, arg, "--caps") or std.mem.startsWith(u8, arg, "--grant") or std.mem.startsWith(u8, arg, "--use-grants") or @import("rust/package/gh_fetch.zig").isRemoteSpec(arg)) return .catalog;
    return .legacy;
}

fn byName(name: Bytes, pkg: Package) std.math.Order {
    return std.mem.order(u8, name, pkg.name);
}

fn lookup(name: Bytes) ?Package {
    return packages[std.sort.binarySearch(Package, packages[0..], name, byName) orelse return null];
}

fn resolvePackage(build: *commands.BuildOptions) error{ UnknownPackage, ConflictingBinary }!void {
    if (!catalogName(build.dir)) return;
    const pkg = lookup(build.dir) orelse return error.UnknownPackage;
    if (build.bin) |bin| if (!eq(bin, pkg.bin)) return error.ConflictingBinary;
    build.dir = pkg.spec;
    build.bin = pkg.bin;
}

const pkgs_usage = "blaze pkgs [NAME]";
const opt_usage = " [--opt build|speed|size]";
const build_usage = "blaze build [DIR | FILE.rs] [--bin NAME]" ++ opt_usage ++ " [--target TRIPLE] [-o PATH]";
const test_usage = "blaze test [--rerun] [--why] [DIR | FILE.rs] [--bin NAME]" ++ opt_usage ++ " [-- ARGS]";
const run_usage = "blaze run [NAME | -p NAME | ./DIR | FILE.rs | github:OWNER/REPO[@REF]] [--bin NAME]" ++ opt_usage ++ " [--caps-default LIST] [--caps PACKAGE=LIST] [--grant net|stdin|fs=ro:PATH|fs=rw:PATH ... | --use-grants] [-- ARGS]";

fn pkgs(args: []const Bytes, stdout: *std.Io.Writer) !u8 {
    if (args.len > 1) return diagnose("usage: " ++ pkgs_usage, .{});
    if (args.len == 0) {
        for (packages) |pkg| try stdout.print("{s}\t{s}\n", .{ pkg.name, pkg.summary });
    } else {
        const pkg = lookup(args[0]) orelse return diagnose("unknown package '{s}'. Run 'blaze pkgs' to list packages.", .{args[0]});
        try stdout.print("{s}\t{s}\nblaze run {s} --bin {s}\n", .{ pkg.name, pkg.summary, pkg.spec, pkg.bin });
    }
    return 0;
}

/// One line a command, so that two branches can each add one.
const protocol = @import("cli/session.zig");
const help = protocol.help ++
    "blaze check [--fresh] [DIR | FILE.rs]\n" ++
    build_usage ++ "\n" ++
    "  --opt build (default) favors compile time. speed inlines more calls. size omits local names from backtraces.\n" ++
    pkgs_usage ++ "\n" ++
    run_usage ++ "\n  LIST = none or a comma-separated subset of files,network,clock,environment,process,random\n" ++
    repl_cmd.usage ++ "\n" ++
    eval_cmd.usage ++ "\n" ++
    mcp_cmd.usage ++ "\n" ++
    sig_cmd.usage ++ "\n" ++
    test_usage ++ "\n" ++
    wasm_cmd.usage ++ "\n" ++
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
    if (eq(cmd, "session")) {
        if (args.len == 0) return protocol.run(io, ci, stdout, question);
        try stdout.writeAll(protocol.help);
        return if (args.len == 1 and eq(args[0], "--help")) 0 else 1;
    }
    if (eq(cmd, "check") or eq(cmd, "test") or eq(cmd, "world")) return question(a, io, ci, cmd, args, stdout, stderr, null);

    if (eq(cmd, "sig")) return sig_cmd.run(a, io, args, stdout, stderr);

    if (eq(cmd, "build")) {
        if (wasm_cmd.requested(args)) return wasm_cmd.run(a, io, args, stdout);
        const o = commands.BuildOptions.parse(args) orelse return diagnose("usage: " ++ build_usage, .{});
        const status = try commands.buildRows(io, o, stderr, &rows);
        try rows.hint(stderr, json, ci);
        return status;
    }
    if (eq(cmd, "eval")) return eval_cmd.run(a, io, args, stdout, stderr);
    if (eq(cmd, "mcp")) return mcp_cmd.run(a, io, args, stdout, stderr);
    if (eq(cmd, "repl")) return repl_cmd.run(a, io, args, stdout, stderr);
    if (eq(cmd, "pkgs")) return pkgs(args, stdout);
    if (eq(cmd, "run")) {
        const end = beforeArguments(args);
        var o = try commands.RunOptions.parse(a, args[0..end]) orelse return diagnose("usage: " ++ run_usage, .{});
        const name = o.build.dir;
        if (o.saved and !catalogName(name)) return diagnose("--use-grants requires a catalog name. See blaze pkgs.", .{});
        if (o.build.output != null and (catalogName(name) or @import("rust/package/gh_fetch.zig").isRemoteSpec(name))) return diagnose("Omit -o for fetched programs.", .{});
        resolvePackage(&o.build) catch |err| switch (err) {
            error.UnknownPackage => return diagnose("unknown package '{s}'. Run 'blaze pkgs' to list packages or 'blaze run ./{s}' for a local directory.", .{ o.build.dir, o.build.dir }),
            error.ConflictingBinary => return diagnose("package '{s}' pins its binary. Omit '--bin {s}' or inspect 'blaze pkgs {s}'.", .{ o.build.dir, o.build.bin.?, o.build.dir }),
        };
        if (o.saved) o.loadGrants(a, io, name) catch |err| return diagnose("~/.blaze/grants.bl: {t} for {s}. Check blaze pkgs {s} or use explicit --grant flags.", .{ err, name, name });
        return commands.run(io, o, args[@min(end + 1, args.len)..], stderr);
    }
    if (eq(cmd, "mono")) return @import("ladder/code.zig").native(a, io, args, stdout, @import("fast/os_fast.zig").lookupEnv(init.minimal.environ, "HOME") orelse return error.MissingHome);
    if (eq(cmd, "know")) return @import("know/mod.zig").command(a, io, .cwd(), args, stdout);
    if (eq(cmd, "self")) return @import("cli/self_cmd.zig").command(init, args, stdout);
    if (eq(cmd, "env")) return @import("cli/env_cmd.zig").command(init, args, stdout);
    if (eq(cmd, "store")) return @import("cli/store_cmd.zig").cmdStore(init, args, stdout);
    if (eq(cmd, "deploy")) return @import("cli/deploy_cmd.zig").run(init, args, stdout);
    if (eq(cmd, "gpu")) return @import("cli/gpu_cmd.zig").command(init.gpa, io, args, stdout);
    if (eq(cmd, "climb")) {
        try stderr.writeAll("blaze climb: not supported by the new compiler yet\n");
        return 2;
    }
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

test "pkgs: legacy option arguments are not catalog names" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try t.expect(try runRoute(a, &.{ "-q", "-p", "scripts", "--bin", "task" }) == .legacy);
    try t.expect(try runRoute(a, &.{ "unknown", "-q" }) == .catalog);
    for ([_][]const Bytes{ &.{"--caps-default"}, &.{ "--caps-default", "none", "--caps-default", "clock" }, &.{ "--caps-default", "all", "ripgrep" } }) |args| {
        try t.expect(try runRoute(a, args) == .catalog);
        try t.expect(try commands.RunOptions.parse(a, args) == null);
    }
    try t.expect(try runRoute(a, &.{ "--grant", "net", "unknown", "--", "-q" }) == .catalog);
    try t.expect(try runRoute(a, &.{ "./unknown", "--", "-q" }) == .normal);
}

test "pkgs: run preserves explicit paths, files and remotes" {
    const t = std.testing;
    for ([_]Bytes{ ".", "..", "./ripgrep", "../bin", "dir/pkg", "/bin", "src\\main", "C:\\bin", "D:pkg", "\\\\host\\share", "main.rs", "gh:a/b", "github:a/b@ref", "gh:", "github:" }) |dir| {
        var build: commands.BuildOptions = .{ .dir = dir, .bin = "custom" };
        try resolvePackage(&build);
        try t.expectEqualStrings(dir, build.dir);
        try t.expectEqualStrings("custom", build.bin.?);
    }
    var unknown: commands.BuildOptions = .{ .dir = "unknown.package" };
    try t.expectError(error.UnknownPackage, resolvePackage(&unknown));
}

test "pkgs: run pins source and binary and preserves grants and program arguments" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    for (packages) |pkg| {
        const args = [_]Bytes{ "--grant", "net", pkg.name, "--", "--bin", "other" };
        const end = beforeArguments(&args);
        var o = (try commands.RunOptions.parse(arena.allocator(), args[0..end])).?;
        try resolvePackage(&o.build);
        try t.expectEqualStrings(pkg.spec, o.build.dir);
        try t.expectEqualStrings(pkg.bin, o.build.bin.?);
        try t.expect(o.net);
        try t.expectEqualStrings("--bin", args[end + 1]);
        var named: commands.BuildOptions = .{ .dir = pkg.name, .bin = pkg.bin };
        try resolvePackage(&named);
        try t.expectEqualStrings(pkg.spec, named.dir);
        var conflict: commands.BuildOptions = .{ .dir = pkg.name, .bin = "" };
        try t.expectError(error.ConflictingBinary, resolvePackage(&conflict));
    }
}

test "pkgs: list and show use the pins used by run" {
    const t = std.testing;
    var listing: std.Io.Writer.Allocating = .init(t.allocator);
    defer listing.deinit();
    try t.expectEqual(0, try pkgs(&.{}, &listing.writer));
    var lines = std.mem.tokenizeScalar(u8, listing.written(), '\n');
    for (packages) |pkg| {
        const row = lines.next() orelse return error.MissingPackage;
        var details: std.Io.Writer.Allocating = .init(t.allocator);
        defer details.deinit();
        try t.expectEqual(0, try pkgs(&.{pkg.name}, &details.writer));
        const want = try std.fmt.allocPrint(t.allocator, "{s}\t{s}\nblaze run {s} --bin {s}\n", .{ pkg.name, pkg.summary, pkg.spec, pkg.bin });
        defer t.allocator.free(want);
        try t.expectEqualStrings(want[0 .. pkg.name.len + 1 + pkg.summary.len], row);
        try t.expectEqualStrings(want, details.written());
    }
    try t.expect(lines.next() == null);
}

test "pkgs: grants remain native and saved permissions require a separate invocation" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const Bytes{ &.{ "--grant", "all", "ripgrep" }, &.{ "--grant", "fs=ro:", "ripgrep" }, &.{ "--use-grants", "--grant", "net", "ripgrep" }, &.{ "--use-grants", "-p", "ripgrep" } }) |args| {
        try std.testing.expect(try runRoute(a, args) == .catalog);
        try std.testing.expect(try commands.RunOptions.parse(a, args) == null);
    }
    const o = (try commands.RunOptions.parse(a, &.{ "ripgrep", "--grant", "stdin", "--grant", "fs=ro:." })).?;
    try std.testing.expect(o.stdin and !o.saved and !o.net);
    try std.testing.expectEqualStrings(".", o.read[0]);
}

fn usageError(w: *std.Io.Writer, comptime message: Bytes, args: anytype) !u8 {
    try w.print("blaze: " ++ message ++ "\n", args);
    return 1;
}

fn question(a: std.mem.Allocator, io: std.Io, ci: bool, cmd: Bytes, args: []const Bytes, stdout: *std.Io.Writer, stderr: *std.Io.Writer, state: ?*commands.Persistent) !u8 {
    if (state) |x| x.enter();
    defer if (state) |x| x.exit();
    var json = false;
    for (args) |arg| {
        if (std.mem.findScalar(u8, arg, 0) != null) return error.InvalidArgument;
        if (eq(arg, "--json")) json = true;
    }
    var rows: @import("project/rows.zig").Rows = .{ .a = a, .count_only = true };
    if (eq(cmd, "check")) {
        const o = checkOptions(args) orelse return usageError(stderr, "usage: blaze check [--fresh] [DIR | FILE.rs]", .{});
        const status = try commands.checkRows(io, o.of, if (o.fresh) .fresh else .kept, stderr, &rows, state != null);
        try rows.hint(stderr, json, ci);
        return status;
    }
    if (eq(cmd, "world")) {
        const o = try commands.WorldOptions.parse(a, args) orelse return usageError(stderr, "usage: blaze world DIR [--bin NAME] [--features A,B | --all-features] [--tests | --both] [--graphs [--reached]]", .{});
        return commands.world(io, o, stdout, stderr);
    }
    if (eq(cmd, "test")) {
        const end = beforeArguments(args);
        var o = try commands.TestOptions.parse(a, args[0..end]) orelse return usageError(stderr, "usage: " ++ test_usage, .{});
        o.build.stays = state != null;
        if (state != null) o.capture = stdout;
        const status = try commands.runTestsRows(io, o, args[@min(end + 1, args.len)..], stderr, &rows);
        try rows.hint(stderr, json, ci);
        return status;
    }
    return usageError(stderr, "unknown question '{s}'", .{cmd});
}
