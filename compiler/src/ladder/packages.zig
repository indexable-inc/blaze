//! Small programs that use published crates. The run rung builds each with the code of `blaze build`,
//! and rustc builds the same units, called directly. The first lines of a file are its dependencies.
const std = @import("std");
const commands = @import("../project/commands.zig");
const confined = @import("../project/confined.zig");
const Library = @import("../project/library.zig").Library;
const snapshot = @import("../rust/host/cache.zig").snapshot;
const rustc = @import("oracle.zig");
const Unit = @import("../rust/package/mod.zig").Unit;
const Plan = @import("../rust/session.zig").Session.Plan;
const Panic = @import("../rust/package/cfg.zig").Panic;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const join = std.fs.path.join;

pub const all = blk: {
    const names = [_]S{ "equivalent", "either", "itoa", "ryu", "memchr", "bitflags", "smallvec", "hashbrown", "indexmap", "once_cell", "aho_corasick", "regex", "base64", "hex", "semver", "sha2", "crc32fast", "regex_syntax", "regex_automata", "bytes", "arrayvec", "fnv", "percent_encoding", "unicode_ident", "rand_core", "serde_json", "async_executor", "tokio", "futures_util", "tokio_util", "tower", "tracing", "hyper" };
    var out: [names.len]struct { name: S, source: S } = undefined;
    for (&out, names) |*o, name| o.* = .{ .name = name, .source = @embedFile("packages/" ++ name ++ ".rs") };
    break :blk out;
};

fn manifest(a: A, source: S) !S {
    var out: std.ArrayList(u8) = .empty;
    try out.appendSlice(a, "[package]\nname = \"app\"\nversion = \"1.0.0\"\nedition = \"2024\"\n[dependencies]\n");
    var lines = std.mem.splitScalar(u8, source, '\n');
    while (lines.next()) |line| {
        if (!std.mem.startsWith(u8, line, "//! ")) break;
        try out.print(a, "{s}\n", .{line["//! ".len..]});
    }
    return out.items;
}

/// False after `w` says what differs or what cannot be built.
pub fn run(a: A, io: Io, lib: *const Library, oracles: rustc.Oracles, name: S, source: S, panic: Panic, pool: *WorkPool, w: *Io.Writer) !bool {
    const cwd = Io.Dir.cwd();
    const top = try rustc.scratchDir(a, io);
    defer cwd.deleteTree(io, top) catch |err| std.log.err("remove {s}: {t}", .{ top, err });
    const app = try join(a, &.{ top, "app" });
    try cwd.createDirPath(io, try join(a, &.{ app, "src" }));
    const wants = try manifest(a, source);
    try cwd.writeFile(io, .{ .sub_path = try join(a, &.{ app, "Cargo.toml" }), .data = wants });
    try cwd.writeFile(io, .{ .sub_path = try join(a, &.{ app, "src", "main.rs" }), .data = source });
    const made = try commands.make(a, io, try commands.userHome(), lib, .{ .dir = app }, pool, w);
    if (made.status != 0) return false;
    const t = made.times;
    try w.print("run: {s} {d:.2}s: read {d:.2}, check {d:.2} (borrow {d:.2}), lower {d:.2}, native {d:.2}, write {d:.2}\n", .{ name, seconds(t.total()), seconds(t.read), seconds(t.check), seconds(t.borrow), seconds(t.lower), seconds(t.native), seconds(t.write) });
    const theirs = try link(a, made.plan.?, top, app, panic);
    var inputs: std.ArrayList(S) = .empty;
    try inputs.appendSlice(a, &.{ wants, source });
    for (made.plan.?.units) |u| if (!std.mem.eql(u8, u.package.dir, app)) try inputs.append(a, try a.dupe(u8, &try snapshot(a, io, u.package.dir)));
    const id = try rustc.digest(a, top, theirs.commands, inputs.items);
    const expected = try oracles.load(a, io, id) orelse blk: {
        try cwd.createDir(io, try join(a, &.{ top, "rustc" }), .default_dir);
        for (theirs.commands) |argv| try rustc.build(a, io, argv);
        const said = try confined.capture(a, io, app, theirs.program);
        try oracles.keep(a, io, id, said);
        break :blk said;
    };
    // Silence would match silence, so the program has to say something.
    if (expected.stdout.len == 0) return error.SilentProgram;
    return rustc.agree(expected, try confined.capture(a, io, app, made.programs[0]), w);
}

fn seconds(ns: u64) f64 {
    return @as(f64, @floatFromInt(ns)) / 1e9;
}

/// How rustc makes the program from the units of our own plan, so that both read the same files with the same cfg.
fn link(a: A, plan: Plan, top: S, app: S, panic: Panic) !struct { commands: []const []const S, program: S } {
    const libs = try a.alloc(?S, plan.units.len);
    @memset(libs, null);
    const path = try join(a, &.{ top, "rustc" });
    var argvs: std.ArrayList([]const S) = .empty;
    var last: ?S = null;
    for (plan.units, 0..) |given, i| {
        // Build scripts ran confined before, and only their stored output is used.
        if (given.host or given.target.kind == .build) continue;
        const u = if (given.build_script) |script| try (plan.scripts[script] orelse return error.MissingBuildScriptOutput).apply(a, given) else given;
        const program = u.target.kind == .bin;
        const out = try join(a, &.{ path, if (program) "app" else try std.fmt.allocPrint(a, "lib{s}-{d}.rlib", .{ u.crate_name, i }) });
        var args: std.ArrayList(S) = .empty;
        try args.appendSlice(a, &.{ "--cap-lints=allow", if (program) "--crate-type=bin" else "--crate-type=rlib", "--crate-name", u.crate_name, "--edition", @tagName(u.edition)["rust".len..], u.root, "-o", out, "-L", path });
        try args.append(a, try std.fmt.allocPrint(a, "--remap-path-prefix={s}/=", .{app}));
        // Two versions of one crate need different symbols.
        try args.append(a, try std.fmt.allocPrint(a, "-Cmetadata={d}", .{i}));
        for (u.cfgs) |cfg| try args.appendSlice(a, &.{ "--cfg", cfg });
        for (u.features) |feature| try args.appendSlice(a, &.{ "--cfg", try std.fmt.allocPrint(a, "feature=\"{s}\"", .{feature}) });
        for (u.dependencies) |dep| {
            // rustc would run a macro unconfined.
            const lib = libs[dep.unit] orelse return error.GapOracleMacro;
            try args.appendSlice(a, &.{ "--extern", try std.fmt.allocPrint(a, "{s}={s}", .{ dep.extern_name, lib }) });
        }
        try argvs.append(a, try rustc.command(a, panic, args.items, u.env));
        if (program) last = out else libs[i] = out;
    }
    return .{ .commands = argvs.items, .program = last orelse return error.NoTargets };
}

test "rust.mono a program's first lines are its dependencies" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const text = try manifest(arena.allocator(), "//! a = \"=1.0.0\"\n//! b = \"=2.0.0\"\nfn main() {}\n//! c");
    try std.testing.expect(std.mem.endsWith(u8, text, "[dependencies]\na = \"=1.0.0\"\nb = \"=2.0.0\"\n"));
}
