const std = @import("std");
const eq = @import("fast/command.zig").eq;
const diagnose = @import("fast/command.zig").diagnose;
const commands = @import("project/commands.zig");
const store_cmd = @import("cli/store_cmd.zig");
const repl_cmd = @import("cli/repl_cmd.zig");
const eval_cmd = @import("cli/eval_cmd.zig");
const mcp_cmd = @import("cli/mcp_cmd.zig");
const sig_cmd = @import("cli/sig_cmd.zig");
const wasm_cmd = @import("cli/wasm_cmd.zig");
const packages = @import("sources").packages;
const os_fast = @import("fast/os_fast.zig");
const Io = std.Io;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const Allocator = std.mem.Allocator;
const testing = std.testing;

const usage_mark = "usage: ";
const Package = std.meta.Child(@TypeOf(packages));
const Bytes = []const u8;
pub const std_options: std.Options = if (@import("builtin").os.tag == .windows)
    .{ .enable_segfault_handler = false }
else
    .{};

pub const keep_bounds = @hasDecl(@import("sources"), "keep_bounds") and @import("sources").keep_bounds;

pub var count_bounds = false;
var sites: std.atomic.Value(u64) = .init(0);
var removed: std.atomic.Value(u64) = .init(0);

pub fn countBounds(before: u64, after: u64) void {
    if (!count_bounds or before == 0) return;
    _ = sites.fetchAdd(before, .monotonic);
    _ = removed.fetchAdd(before - after, .monotonic);
}

pub fn main(init: std.process.Init) !u8 {
    count_bounds = os_fast.lookupEnv(init.minimal.environ, "BLAZE_COUNT_BOUNDS") != null;
    defer if (count_bounds)
        debug.print("flow subscripts {d} removed {d}\n", .{ sites.load(.monotonic), removed.load(.monotonic) });
    const timer = @import("accel/platform.zig").Timer.start();
    defer timer.report("main");
    var buf: [4096]u8 = undefined;
    var out = Io.File.Writer.initStreaming(.stdout(), init.io, &buf);
    var errors: [4096]u8 = undefined;
    var err = Io.File.Writer.initStreaming(.stderr(), init.io, &errors);
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    if (args.len == 2 and eq(args[1], "__host")) {
        if (@import("builtin").os.tag == .windows) {
            debug.print("blaze: live sessions require fork on macOS or Linux\n", .{});
            return error.GapLiveHost;
        }
        try @import("project/live_host.zig").start();
        return 0;
    }
    const rc = execute(init, args[1..], &out.interface, &err.interface) catch |e| blk: {
        if (e != error.Diagnosed) try err.interface.print("blaze: {t}\n", .{e});
        break :blk @as(u8, 1);
    };
    try out.interface.flush();
    try err.interface.flush();
    return rc;
}

/// How many words stand before `--`.
fn beforeArguments(args: []const Bytes) usize {
    return for (args, 0..) |arg, i| {
        if (eq(arg, "--")) break i;
    } else args.len;
}

fn catalogName(word: Bytes) bool {
    if (eq(word, ".") or eq(word, "..") or @import("rust/paths.zig").isSource(word)) return false;
    if (mem.findAny(u8, word, "/\\") != null) return false;
    if (word.len >= 2 and std.ascii.isAlphabetic(word[0]) and word[1] == ':') return false;
    return !mem.startsWith(u8, word, "github:") and !mem.startsWith(u8, word, "gh:");
}

fn byName(name: Bytes, pkg: Package) std.math.Order {
    return mem.order(u8, name, pkg.name);
}

fn lookup(name: Bytes) ?*const Package {
    return &packages[std.sort.binarySearch(Package, packages[0..], name, byName) orelse return null];
}

fn resolvePackage(build: *commands.BuildOptions) error{ UnknownPackage, ConflictingBinary }!void {
    if (!catalogName(build.dir)) return;
    const pkg = lookup(build.dir) orelse return error.UnknownPackage;
    if (build.bins.len != 0 and (build.bins.len != 1 or !eq(build.bins[0], pkg.bin))) return error.ConflictingBinary;
    build.dir = pkg.spec;
    build.bins = (&pkg.bin)[0..1];
}

const pkgs_usage = "blaze pkgs [NAME]";
const features_usage = " [--no-default-features] [--features LIST] [--all-features]";
const check_usage = "blaze check [--fresh] [--rust-version VERSION]" ++ features_usage ++ " [DIR | FILE.rs]";
const opt_usage = " [--opt build|speed|size]";
const build_usage = "blaze build [--script-inputs] [DIR | FILE.rs] [--bin NAME ... | --module NAME]" ++
    features_usage ++
    opt_usage ++
    " [--explain FILE [--explain-only TEXT]] [--without PASS,...] [--profile-map FILE | --profile FILE] [--target TRIPLE] [-o PATH]";
const test_usage = "blaze test [--inventory | --list] [--rerun] [--why] [DIR | FILE.rs] [--bin NAME ...]" ++
    features_usage ++
    opt_usage ++
    " [-- ARGS]\n  --inventory emits JSON lines before and during execution, --list stops after discovery. Use name filters or --exact. Require finished.complete=true.\nblaze test --weak [--limit N] [DIR]\n  Changes the code in up to N places (default 50), one at a time in a copy, and lists the changes that no test notices.";
const run_usage =
    "blaze run PACKAGE.FUNCTION [--grant SCOPE ...] [arguments]\nblaze run [NAME | -p NAME | ./DIR | FILE.rs | github:OWNER/REPO[@REF]] [--bin NAME]" ++
    features_usage ++ opt_usage ++
    " [--caps-default LIST] [--caps PACKAGE=LIST] [--grant net|stdin|audio|fs=ro:PATH|fs=rw:PATH|env=NAME ... | --use-grants] [-- ARGS]\n  --grant audio: to play sound. On macOS the program may ask you, under its own name, for the right to hear other programs. It has that only if you say yes, and macOS may remember the answer for the program's path, where a later build lies too.";

fn pkgs(args: []const Bytes, stdout: *Io.Writer) !u8 {
    if (args.len > 1) return diagnose(usage_mark ++ pkgs_usage, .{});
    if (args.len == 0) {
        for (packages) |pkg| try stdout.print("{s}\t{s}\n", .{ pkg.name, pkg.summary });
    } else {
        const pkg = lookup(args[0]) orelse
            return diagnose("unknown package '{s}'. Run 'blaze pkgs' to list packages.", .{args[0]});
        try stdout.print("{s}\t{s}\nblaze run {s} --bin {s}\n", .{ pkg.name, pkg.summary, pkg.spec, pkg.bin });
    }
    return 0;
}

const from_cargo_usage = "blaze from-cargo [--compare] [DIR [PACKAGE...]]";
const merge_usage = "blaze merge-file BASE OURS THEIRS [PATH]";

fn mergeDriver(a: Allocator, io: Io, args: []const Bytes) !u8 {
    const dir = Io.Dir.cwd();
    var inputs: [3]Bytes = undefined;
    for (&inputs, args[0..3]) |*input, path| input.* = try dir.readFileAlloc(io, path, a, .limited(64 * 1024 * 1024));
    const path = if (args.len == 4) args[3] else args[1];
    const merge = @import("project/merge.zig").merge;
    var result = try merge(a, path, inputs[0], inputs[1], inputs[2]);
    // Git's temporary names carry no extension. Try the source readers
    // only when no logical path was supplied.
    if (args.len == 3 and result.used_lines and std.fs.path.extension(path).len == 0) {
        for ([_]Bytes{ "source.bl", "source.zig" }) |name| {
            result = try merge(a, name, inputs[0], inputs[1], inputs[2]);
            if (!result.used_lines) break;
        }
    }
    var text = result.text;
    var conflict = result.conflicts.len != 0;
    if (result.used_lines) {
        const git = try std.process.run(a, io, .{
            .argv = &.{ "git", "merge-file", "-p", "--", args[1], args[0], args[2] },
            .stdout_limit = .limited(256 * 1024 * 1024),
            .stderr_limit = .limited(64 * 1024),
        });
        if (git.term != .exited or git.term.exited > 127) return error.GitMergeFailed;
        text = git.stdout;
        conflict = git.term.exited != 0;
    }
    if (!eq(text, inputs[1])) {
        try @import("store/publication.zig").write(io, dir, args[1], &.{text}, .{ .kind = .private });
    }
    return @intFromBool(conflict);
}

/// One line a command, so that two branches can each add one.
const protocol = @import("cli/session.zig");
const cells = @import("cli/session_cmd.zig");
const daemon = @import("cli/daemon.zig");
const help = cells.help ++ protocol.help ++ daemon.help ++
    check_usage ++ "\n" ++
    "blaze lock [DIR]\n" ++
    from_cargo_usage ++ "\n" ++
    merge_usage ++ "\n" ++
    build_usage ++ "\n" ++
    @import("cli/release.zig").usage ++ "\n" ++
    "  --explain FILE creates JSON Lines for a checker. --explain-only TEXT selects symbols containing TEXT.\n" ++
    "  With --opt speed, --profile-map FILE creates a symbol list. Replace each - with its sample count (0 cold, - unknown). Rebuild with --profile FILE.\n" ++
    "  Speed builds read matching bodies from DIR/.blaze-samples by default. Use --profile none to ignore it.\n" ++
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
    store_cmd.clean_usage ++ "\n" ++
    "blaze gc [--dry-run] [--max-bytes=N] [--reserve-free=N] [--min-age=SECONDS] [--json]\n" ++
    "blaze env | store ...\n" ++
    "blaze explain CODE\n" ++
    "blaze toolchain | warm-toolchain\n" ++
    "blaze --version\n";

fn execute(init: std.process.Init, argv: []const Bytes, stdout: *Io.Writer, stderr: *Io.Writer) !u8 {
    if (argv.len == 0) return diagnose("missing command, see blaze --help", .{});
    const cmd = argv[0];
    if (@import("builtin").os.tag == .windows and eq(cmd, @import("cli/worker/windows.zig").marker)) {
        return @import("cli/worker/windows.zig").entry(init.io);
    }
    const args = argv[1..];
    const a = init.arena.allocator();
    const io = init.io;
    if (eq(cmd, "migrate-limits")) return @import("project/migrate_limits.zig").run(io, args, stdout);
    if (eq(cmd, "merge-file") or eq(cmd, "merge-driver")) {
        if (args.len < 3 or args.len > 4) return diagnose(usage_mark ++ merge_usage, .{});
        return mergeDriver(a, io, args) catch |err| {
            // Git treats statuses through 128 as completed merges with conflicts.
            try stderr.print("blaze merge-file: {s}: {t}\n", .{ args[1], err });
            return 129;
        };
    }
    const ci = os_fast.lookupEnv(init.minimal.environ, "CI") != null;
    if (eq(cmd, "daemon")) return daemon.command(a, io, init.minimal.environ, args, stdout, stderr, question);
    if (eq(cmd, "session")) {
        if (args.len == 1 and eq(args[0], "--project")) return protocol.run(io, ci, stdout, question);
        if (args.len == 1 and eq(args[0], "--help")) {
            try stdout.writeAll(cells.help ++ protocol.help);
            return 0;
        }
        return cells.run(a, io, args);
    }
    if (try daemon.route(a, init.minimal.environ, argv)) |routed| {
        if (eq(routed.cmd, "build") and wasm_cmd.requested(routed.args)) {
            return wasm_cmd.run(a, io, routed.args, stdout);
        }
        if (try daemon.tryForward(
            a,
            io,
            init.minimal.environ,
            routed.cmd,
            routed.args,
            ci,
            routed.explicit,
            stdout,
            stderr,
        )) |rc| {
            return rc;
        }
        return question(a, io, ci, routed.cmd, routed.args, stdout, stderr, null);
    }
    if (eq(cmd, "check") or eq(cmd, "test") or eq(cmd, "world")) {
        return question(a, io, ci, cmd, args, stdout, stderr, null);
    }

    if (eq(cmd, "lock")) {
        if (args.len > 1 or (args.len == 1 and mem.startsWith(u8, args[0], "-"))) {
            return diagnose("usage: blaze lock [DIR]", .{});
        }
        const dir = try Io.Dir.cwd().realPathFileAlloc(io, if (args.len == 0) "." else args[0], a);
        try @import("project/package.zig").lock(a, io, dir, stderr);
        return 0;
    }
    if (eq(cmd, "from-cargo")) {
        const compare = args.len != 0 and eq(args[0], "--compare");
        const given = args[@intFromBool(compare)..];
        for (given) |arg| if (mem.startsWith(u8, arg, "-")) return diagnose(usage_mark ++ from_cargo_usage, .{});
        const dirs = try a.dupe(Bytes, if (given.len == 0) &.{"."} else given);
        for (dirs) |*dir| dir.* = try Io.Dir.cwd().realPathFileAlloc(io, dir.*, a);
        return @import("project/package.zig").fromCargo(a, io, dirs, compare, stdout);
    }
    if (eq(cmd, "explain")) return @import("cli/explain.zig").run(args, stdout);
    if (eq(cmd, "toolchain") or eq(cmd, "warm-toolchain")) return @import("cli/env_cmd.zig").toolchain(args, stdout);
    if (try @import("cli/removed.zig").report(cmd, stderr)) return 1;
    if (eq(cmd, "sig")) return sig_cmd.run(a, io, args, stdout, stderr);

    if (eq(cmd, "release")) return @import("cli/release.zig").run(init, args, stdout, stderr);
    if (eq(cmd, "build")) {
        // One file that names its exports on the command line. A package names them in its source.
        if (wasm_cmd.requested(args)) return wasm_cmd.run(a, io, args, stdout);
        return question(a, io, ci, cmd, args, stdout, stderr, null);
    }
    if (eq(cmd, "eval")) return eval_cmd.run(a, io, args, stdout, stderr);
    if (eq(cmd, "__live_server")) return @import("cli/live_server.zig").serve(a, io, args);
    if (eq(cmd, "mcp")) return mcp_cmd.run(a, io, args, stdout, stderr);
    if (eq(cmd, "repl")) return repl_cmd.run(a, io, args, stdout, stderr);
    if (eq(cmd, "pkgs")) return pkgs(args, stdout);
    if (eq(cmd, "run")) {
        if (try @import("cli/call.zig").shell(a, io, args, stderr, null)) |status| return status;
        const end = beforeArguments(args);
        var o = try commands.RunOptions.parse(a, args[0..end]) orelse return diagnose(usage_mark ++ run_usage, .{});
        const name = o.build.dir;
        if (o.saved and !catalogName(name)) {
            return diagnose("--use-grants requires a catalog name. See blaze pkgs.", .{});
        }
        if (o.build.output != null and (catalogName(name) or @import("rust/package/gh_fetch.zig").isRemoteSpec(name))) {
            return diagnose("Omit -o for fetched programs.", .{});
        }
        resolvePackage(&o.build) catch |err| switch (err) {
            error.UnknownPackage => return diagnose(
                "unknown package '{s}'. Run 'blaze pkgs' to list packages or 'blaze run ./{s}' for a local directory.",
                .{ o.build.dir, o.build.dir },
            ),
            error.ConflictingBinary => return diagnose(
                "package '{s}' pins its binary. Omit '--bin {s}' or inspect 'blaze pkgs {s}'.",
                .{ o.build.dir, o.build.bins[0], o.build.dir },
            ),
        };
        if (o.saved) {
            o.loadGrants(a, io, name) catch |err|
                return diagnose(
                    "~/.blaze/grants.bl: {t} for {s}. Check blaze pkgs {s} or use explicit --grant flags.",
                    .{ err, name, name },
                );
        }
        return commands.run(io, o, args[@min(end + 1, args.len)..], stderr);
    }
    if (eq(cmd, "mono")) {
        return @import("ladder/code.zig").native(
            a,
            io,
            args,
            stdout,
            os_fast.lookupEnv(init.minimal.environ, "HOME") orelse return error.MissingHome,
        );
    }
    if (eq(cmd, "know")) return @import("know/mod.zig").command(a, io, .cwd(), args, stdout);
    if (eq(cmd, "self")) return @import("cli/self_cmd.zig").command(init, args, stdout);
    if (eq(cmd, "env")) return @import("cli/env_cmd.zig").command(init, args, stdout);
    if (eq(cmd, "gc")) return store_cmd.cmdStore(init, argv, stdout);
    if (eq(cmd, "clean")) return store_cmd.clean(init, args, stdout);
    if (eq(cmd, "store")) return store_cmd.cmdStore(init, args, stdout);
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

test "pkgs: reject unsupported options" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const Bytes{
        &.{"--caps-default"},
        &.{ "--caps-default", "none", "--caps-default", "clock" },
        &.{ "--caps-default", "all", "ripgrep" },
    }) |args| {
        try t.expect(try commands.RunOptions.parse(a, args) == null);
    }
}

test "pkgs: run and session call an unmarked function by its parameter types" {
    @import("project/confined.zig").supported() catch return error.SkipZigTest;
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='numbers'\nversion='1.0.0'\nedition='2024'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data =
        \\#![feature(default_field_values)]
        \\pub struct Pair { pub x: u32, pub y: u32 = 4 }
        \\pub struct Scale(u32);
        \\impl std::str::FromStr for Scale {
        \\    type Err = ();
        \\    fn from_str(s: &str) -> Result<Self, ()> {
        \\        s.strip_suffix('x').ok_or(())?.parse().map(Scale).map_err(|_| ())
        \\    }
        \\}
        \\pub fn total(pair: Pair, scale: Scale) -> Result<u32, u32> {
        \\    if scale.0 == 0 { return Err(pair.x); }
        \\    Ok((pair.x + pair.y) * scale.0)
        \\}
        \\mod inner { pub fn double(number: u32) -> u32 { number * 2 } }
        \\pub use inner::double;
        \\pub fn callback(f: fn()) { f() }
    });
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const call = @import("cli/call.zig");
    var driver = try commands.Persistent.init(t.io);
    defer driver.deinit();
    try driver.loadTestLibrary(dir);
    driver.enter();
    defer driver.exit();
    const target = try mem.concat(a, u8, &.{ dir, ".total" });
    var err: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}", .{err.written()});
    var output: Io.Writer.Allocating = .init(a);
    try t.expectEqual(
        @as(?u8, 2),
        try call.shell(
            a,
            t.io,
            &.{ try mem.concat(a, u8, &.{ dir, ".totla" }), "--x", "1" },
            &err.writer,
            &output.writer,
        ),
    );
    try t.expect(mem.find(u8, err.written(), "total") != null);
    try t.expectEqual(
        @as(?u8, 1),
        try call.shell(a, t.io, &.{ target, "--x", "1", "--scale", "0x" }, &err.writer, &output.writer),
    );
    try expectCallResult(a, output.written(), "Err", "1");
    const Case = struct { input: Bytes, status: u8, contains: Bytes, scalar: bool = false };
    for ([_]Case{
        .{ .input = ".double --number 7", .scalar = true, .status = 0, .contains = "14" },
        .{ .input = ".total --x 2 --scale 3x", .status = 0, .contains = "18" },
        .{ .input = ".total '{x: 2, y: 7}' 3x", .status = 0, .contains = "27" },
        .{ .input = ".total --x 2", .status = 2, .contains = "scale" },
        .{ .input = ".total --x bad --scale 3x", .status = 2, .contains = "u32" },
        .{ .input = ".callback --unknown", .status = 2, .contains = "from code" },
    }) |case| {
        const text = try mem.concat(a, u8, &.{ "call ", dir, case.input });
        const result = try @import("cli/cell.zig").evaluate(a, t.io, .{ .options = .{ .build = .{} }, .text = text });
        errdefer debug.print("{s}{s}", .{ result.diagnostics_text, result.output });
        try t.expectEqual(case.status, result.status);
        if (case.scalar) {
            const sample = try @import("project/events.zig").sample(a, result.output);
            try t.expect(sample == .Number);
            try t.expectEqualStrings(case.contains, sample.Number);
        } else if (case.status == 0)
            try expectCallResult(a, result.output, "Ok", case.contains)
        else
            try t.expect(mem.find(u8, result.diagnostics_text, case.contains) != null);
    }
    try @import("rust/flow/drops/audit.zig").expect(.{});
}

fn expectCallResult(a: Allocator, output: Bytes, variant: Bytes, number: Bytes) !void {
    const sample = try @import("project/events.zig").sample(a, output);
    try testing.expect(sample == .Record and sample.Record.variant != null);
    try testing.expectEqualStrings(variant, sample.Record.variant.?);
    try testing.expectEqual(1, sample.Record.fields.len);
    const value = sample.Record.fields[0].value;
    try testing.expect(value == .Number);
    try testing.expectEqualStrings(number, value.Number);
}

test "pkgs: run preserves explicit paths, files and remotes" {
    const t = testing;
    for ([_]Bytes{
        ".",       "..",        "./ripgrep",      "../bin", "dir/pkg",
        "/bin",    "src\\main", "C:\\bin",        "D:pkg",  "\\\\host\\share",
        "main.rs", "gh:a/b",    "github:a/b@ref", "gh:",    "github:",
    }) |dir| {
        var build: commands.BuildOptions = .{ .dir = dir, .bins = &.{"custom"} };
        try resolvePackage(&build);
        try t.expectEqualStrings(dir, build.dir);
        try t.expectEqual(1, build.bins.len);
        try t.expectEqualStrings("custom", build.bins[0]);
    }
    var unknown: commands.BuildOptions = .{ .dir = "unknown.package" };
    try t.expectError(error.UnknownPackage, resolvePackage(&unknown));
}

test "pkgs: run pins source and binary and preserves grants and program arguments" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    for (packages) |pkg| {
        const args = [_]Bytes{ "--grant", "net", pkg.name, "--", "--bin", "other" };
        const end = beforeArguments(&args);
        var o = (try commands.RunOptions.parse(arena.allocator(), args[0..end])).?;
        try resolvePackage(&o.build);
        try t.expectEqualStrings(pkg.spec, o.build.dir);
        try t.expectEqual(1, o.build.bins.len);
        try t.expectEqualStrings(pkg.bin, o.build.bins[0]);
        try t.expect(o.net);
        try t.expectEqualStrings("--bin", args[end + 1]);
        var named: commands.BuildOptions = .{ .dir = pkg.name, .bins = &.{pkg.bin} };
        try resolvePackage(&named);
        try t.expectEqualStrings(pkg.spec, named.dir);
        var conflict: commands.BuildOptions = .{ .dir = pkg.name, .bins = &.{""} };
        try t.expectError(error.ConflictingBinary, resolvePackage(&conflict));
    }
}

test "pkgs: list and show use the pins used by run" {
    const t = testing;
    var listing: Io.Writer.Allocating = .init(t.allocator);
    defer listing.deinit();
    try t.expectEqual(0, try pkgs(&.{}, &listing.writer));
    var lines = mem.tokenizeScalar(u8, listing.written(), '\n');
    for (packages) |pkg| {
        const row = lines.next() orelse return error.MissingPackage;
        var details: Io.Writer.Allocating = .init(t.allocator);
        defer details.deinit();
        try t.expectEqual(0, try pkgs(&.{pkg.name}, &details.writer));
        const want = try std.fmt.allocPrint(t.allocator, "{s}\t{s}\nblaze run {s} --bin {s}\n", .{
            pkg.name,
            pkg.summary,
            pkg.spec,
            pkg.bin,
        });
        defer t.allocator.free(want);
        try t.expectEqualStrings(want[0 .. pkg.name.len + 1 + pkg.summary.len], row);
        try t.expectEqualStrings(want, details.written());
    }
    try t.expect(lines.next() == null);
}

test "pkgs: grants remain native and saved permissions require a separate invocation" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const Bytes{
        &.{ "--grant", "all", "ripgrep" },
        &.{ "--grant", "fs=ro:", "ripgrep" },
        &.{ "--use-grants", "--grant", "net", "ripgrep" },
        &.{ "--use-grants", "-p", "ripgrep" },
    }) |args| {
        try testing.expect(try commands.RunOptions.parse(a, args) == null);
    }
    const o = (try commands.RunOptions.parse(a, &.{ "ripgrep", "--grant", "stdin", "--grant", "fs=ro:." })).?;
    try testing.expect(o.stdin and !o.saved and !o.net);
    try testing.expectEqualStrings(".", o.read[0]);
}

fn usageError(w: *Io.Writer, comptime message: Bytes, args: anytype) !u8 {
    try w.print("blaze: " ++ message ++ "\n", args);
    return 1;
}

fn projectCommand(a: Allocator, io: Io, command: commands.Command, stderr: *Io.Writer, json: bool, ci: bool) !u8 {
    const result = try command.execute(io, stderr, .{ .a = a, .count_only = true });
    try result.rows.hint(stderr, json, ci);
    return result.status;
}

fn question(
    a: Allocator,
    io: Io,
    ci: bool,
    cmd: Bytes,
    args: []const Bytes,
    stdout: *Io.Writer,
    stderr: *Io.Writer,
    state: ?*commands.Persistent,
) !u8 {
    if (state) |x| x.enter();
    defer if (state) |x| x.exit();
    var json = false;
    for (args) |arg| {
        if (mem.findScalar(u8, arg, 0) != null) return error.InvalidArgument;
        if (eq(arg, "--json")) json = true;
    }
    if (eq(cmd, "check")) {
        var o = try commands.checkOptions(a, args) orelse return usageError(stderr, usage_mark ++ check_usage, .{});
        o.stays = state != null;
        return projectCommand(a, io, .{ .check = o }, stderr, json, ci);
    }
    if (eq(cmd, "build")) {
        const capture = args.len != 0 and eq(args[0], "--script-inputs");
        var o = try commands.BuildOptions.parse(a, args[@intFromBool(capture)..]) orelse
            return usageError(stderr, usage_mark ++ build_usage, .{});
        o.stays = state != null;
        var report: commands.ScriptInputs = .{ .a = a, .out = stdout };
        if (capture) o.script_inputs = &report;
        return projectCommand(a, io, .{ .build = o }, stderr, json, ci);
    }
    if (eq(cmd, "world")) {
        const o = try commands.WorldOptions.parse(a, args) orelse
            return usageError(
                stderr,
                "usage: blaze world DIR [--bin NAME]" ++
                    features_usage ++
                    " [--tests | --both] [--graphs [--reached] | --duplicates | --facts[=KIND] [--definition ID]]",
                .{},
            );
        return commands.world(io, o, stdout, stderr);
    }
    if (eq(cmd, "test")) {
        const end = beforeArguments(args);
        var o = try commands.TestOptions.parse(a, args[0..end]) orelse
            return usageError(stderr, usage_mark ++ test_usage, .{});
        o.build.stays = state != null;
        if (o.inventory or o.list) o.events = stdout;
        if (state != null) o.capture = if (o.events != null) stderr else stdout;
        return projectCommand(
            a,
            io,
            .{ .tests = .{ .options = o, .args = args[@min(end + 1, args.len)..] } },
            stderr,
            json,
            ci,
        );
    }
    return usageError(stderr, "unknown question '{s}'", .{cmd});
}
