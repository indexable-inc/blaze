//! Status-only compiler requests. The broker supplies a restricted reader for
//! stdin and declared sources. No path or tool from argv is ever opened here.
const std = @import("std");
const ids = @import("../ids.zig");
const names = @import("../names/crate.zig");
const Session = @import("../session.zig").Session;
const ty = @import("../types/ty.zig");
const body = @import("../body/mod.zig");
const flow = @import("../flow/mod.zig");
const S = []const u8;
const A = std.mem.Allocator;
const release = "1.102.0-nightly";
const commit = "5f4effd579500175af844241eb179e756190f1e7";
const date = "2026-11-13";
const version = "rustc " ++ release ++ " (" ++ commit[0..9] ++ " " ++ date ++ ")\n";

pub const Context = struct {
    host: S,
    sysroot: ?S = null,
    target: S,
    out_dir: S,
    read: @import("../names/modules.zig").Read,
    libraries: []const *const names.Crate = &.{},
    cfg: @import("../names/cfg.zig").Set = .{},
};

/// A rejected probe is a Rust error. Infrastructure failures and missing
/// language support must escape the caller's feature-detection branch.
pub const Result = union(enum) { stdout: S, rejected: S };

fn eql(a: S, b: S) bool {
    return std.mem.eql(u8, a, b);
}

const Options = struct {
    name: S = "probe",
    edition: ids.Edition = .rust2015,
    library: bool = false,
    input: ?S = null,
    flags: std.ArrayList(S) = .empty,
};

fn allowedOutput(base: S, path: S) bool {
    if (base.len == 0 or !std.mem.startsWith(u8, path, base)) return false;
    if (path.len == base.len) return true;
    if (!std.fs.path.isSep(path[base.len])) return false;
    var parts = std.mem.splitAny(u8, path[base.len + 1 ..], "/\\");
    while (parts.next()) |part| {
        if (part.len == 0 or eql(part, ".") or eql(part, "..") or std.mem.findAny(u8, part, ":\x00") != null) return false;
    }
    return true;
}

fn parse(a: A, args: []const S, ctx: Context) !Options {
    var opts: Options = .{};
    const Key = enum { @"crate-type", @"crate-name", edition, target, @"out-dir", emit, cfg, @"cap-lints" };
    var seen: std.EnumSet(Key) = .empty;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (eql(arg, "-") or (arg.len != 0 and arg[0] != '-')) {
            if (opts.input != null) return error.MultipleProbeInputs;
            if (std.mem.findScalar(u8, arg, 0) != null or arg[0] == '@') return error.UnsupportedProbeArgument;
            opts.input = arg;
            continue;
        }
        if (!std.mem.startsWith(u8, arg, "--")) return error.UnsupportedProbeArgument;
        const end = std.mem.findScalar(u8, arg, '=') orelse arg.len;
        const key = std.meta.stringToEnum(Key, arg[2..end]) orelse return error.UnsupportedProbeArgument;
        if (key != .cfg and seen.contains(key)) return error.RepeatedProbeOption;
        seen.insert(key);
        const value = if (end < arg.len) arg[end + 1 ..] else blk: {
            i += 1;
            if (i == args.len) return error.MissingProbeOptionValue;
            break :blk args[i];
        };
        switch (key) {
            .@"crate-type" => {
                if (!eql(value, "lib") and !eql(value, "rlib")) return error.UnsupportedProbeCrateType;
                opts.library = true;
            },
            .@"crate-name" => {
                if (value.len == 0) return error.InvalidProbeName;
                for (value) |c| if (!std.ascii.isAlphanumeric(c) and c != '_') return error.InvalidProbeName;
                opts.name = value;
            },
            .edition => {
                const ed = ids.Edition.fromString(value);
                if (ed == .blaze or !eql(ed.name(), value)) return error.InvalidProbeEdition;
                opts.edition = ed;
            },
            .target => {
                if (!eql(value, ctx.target)) return error.UndeclaredProbeTarget;
            },
            .@"out-dir" => {
                if (!allowedOutput(ctx.out_dir, value)) return error.UndeclaredProbeOutput;
            },
            .emit => {
                if (!eql(value, "llvm-ir") and !eql(value, "metadata") and !eql(value, "dep-info,metadata")) return error.UnsupportedProbeEmission;
            },
            .@"cap-lints" => {
                if (!eql(value, "allow")) return error.UnsupportedProbeLintLevel;
            },
            .cfg => {
                if (value.len == 0 or std.ascii.isDigit(value[0]) or eql(value, "_")) return error.UnsupportedProbeCfg;
                for (value) |c| if (!std.ascii.isAlphanumeric(c) and c != '_') return error.UnsupportedProbeCfg;
                try opts.flags.append(a, value);
            },
        }
    }
    if (opts.input == null) return error.MissingProbeInput;
    if (!opts.library) return error.UnsupportedProbeCrateType;
    return opts;
}

/// Recorded from the pinned compiler. The list depends only on the
/// architecture, and verify.sh compares both files with that compiler.
fn targetFeatures(triple: S) !S {
    const arch = triple[0 .. std.mem.findScalar(u8, triple, '-') orelse return error.UnsupportedProbeTarget];
    if (eql(arch, "aarch64")) return @embedFile("target_features/aarch64.txt");
    if (eql(arch, "x86_64") or eql(arch, "i686")) return @embedFile("target_features/x86.txt");
    return error.UnsupportedProbeTarget;
}

/// Every other request is answered without source or libraries.
pub fn compiles(args: []const S) bool {
    for (args) |arg| {
        if (eql(arg, "--version") or eql(arg, "-V") or eql(arg, "-vV") or eql(arg, "-Vv") or std.mem.startsWith(u8, arg, "--print")) return false;
    }
    return true;
}

pub fn run(a: A, args: []const S, context: Context) !Result {
    if ((args.len == 1 and eql(args[0], "--print=sysroot")) or
        (args.len == 2 and eql(args[0], "--print") and eql(args[1], "sysroot")))
    {
        const root = context.sysroot orelse return error.UndeclaredProbeSysroot;
        if (!std.fs.path.isAbsolute(root) or std.mem.findAny(u8, root, "\x00\r\n") != null) return error.InvalidProbeSysroot;
        return .{ .stdout = try std.mem.concat(a, u8, &.{ root, "\n" }) };
    }
    if (args.len == 4 and eql(args[0], "--print") and eql(args[1], "target-features") and eql(args[2], "--target"))
        return .{ .stdout = try a.dupe(u8, try targetFeatures(args[3])) };
    var show_version = false;
    var verbose = false;
    for (args) |arg| {
        if (eql(arg, "--version") or eql(arg, "-V")) show_version = true;
        if (eql(arg, "--verbose") or eql(arg, "-v")) verbose = true;
        if (eql(arg, "-vV") or eql(arg, "-Vv")) {
            show_version = true;
            verbose = true;
        }
    }
    if (show_version) {
        for (args) |arg| if (!eql(arg, "--version") and !eql(arg, "-V") and !eql(arg, "-v") and !eql(arg, "--verbose") and !eql(arg, "-vV") and !eql(arg, "-Vv")) return error.UnsupportedProbeArgument;
        if (!verbose) return .{ .stdout = version };
        if (context.host.len == 0) return error.MissingProbeHost;
        return .{ .stdout = try std.fmt.allocPrint(a, version ++ "binary: rustc\ncommit-hash: " ++ commit ++ "\ncommit-date: " ++ date ++ "\nhost: {s}\nrelease: " ++ release ++ "\nLLVM version: 23.1.5\n", .{context.host}) };
    }
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const mem = arena.allocator();
    const opts = try parse(mem, args, context);
    var cfg = context.cfg;
    if (opts.flags.items.len != 0) cfg.flags = try std.mem.concat(mem, S, &.{ cfg.flags, opts.flags.items });
    var session = try Session.init(mem, context.libraries);
    const id = std.math.cast(u32, context.libraries.len) orelse return error.TooManyProbeLibraries;
    const root = try session.add(.{
        .symbols = session.symbols,
        .id = @fromBackingInt(id),
        .name = opts.name,
        .file = opts.input.?,
        .read = context.read,
        .edition = opts.edition,
        .libraries = context.libraries,
        .cfg = cfg,
    });
    for (root.faults()) |fault| if (fault.code == .gap) return error.GapProbeNames;
    if (root.faults().len != 0) return .{ .rejected = @tagName(root.faults()[0].code) };
    var db = try session.queries(1);
    var q = db.worker(mem, 0);
    q.current = root.options.id;
    q.query_scratch = a;
    try q.buildIndex();
    const local = try a.create(ty.Types.Local);
    defer a.destroy(local);
    try local.init(a);
    defer local.deinit();
    const types: ty.Types = .{ .global = db.types.global, .local = local };
    const cache = try a.create(flow.Cache);
    defer a.destroy(cache);
    cache.* = .{};
    for (root.rows.items(.kind), 0..) |kind, i| {
        const d = try ids.Def.init(root.options.id, @intCast(i));
        try q.answer(d);
        const output = switch (kind) {
            .fn_, .assoc_fn => blk: {
                const sig = try q.signature(d);
                if (sig.is_async) return error.GapAsyncProbe;
                const terms = types.items(types.get(sig.sig).sig.tys);
                break :blk terms[terms.len - 1].term();
            },
            .const_, .assoc_const, .static => try q.typeOf(d),
            .global_asm, .foreign_mod, .foreign_type, .anon_const, .closure => return error.GapProbeDefinition,
            .module, .struct_, .union_, .enum_, .variant, .constructor, .trait, .trait_alias, .type_alias, .impl, .assoc_type, .field, .param_type, .param_const, .param_lifetime, .opaque_type, .param_impl, .use, .extern_crate, .macro => continue,
        };
        const h = try body.lower(mem, root, d, root.symbols);
        const typed = try body.checkCached(mem, types, &q, &h, opts.edition, cache);
        for (typed.faults) |fault| if (fault.code == .gap) return error.GapProbeBody;
        if (typed.faults.len != 0) return .{ .rejected = @tagName(typed.faults[0].code) };
        const erased = try @import("../types/mod.zig").fold.erase(types, output);
        const checked = try flow.runWithItems(mem, types, &q, cache, &h, &typed, erased, opts.edition, true);
        if (checked == .fault) return .{ .rejected = @tagName(checked.fault.code) };
    }
    if (q.faults.items.len != 0) return error.GapProbeItem;
    return .{ .stdout = "" };
}

test "rust.host compiler probe reports pinned identity and checks stdin through flow" {
    const t = std.testing;
    const Input = struct {
        fn valid(_: A, path: S) !S {
            if (!eql(path, "-")) return error.UndeclaredProbePath;
            return "pub fn identity(x: u8) -> u8 { x }";
        }
        fn invalid(_: A, path: S) !S {
            if (!eql(path, "-")) return error.UndeclaredProbePath;
            return "pub fn wrong() -> bool { 42u8 }";
        }
    };
    var ctx = Context{ .host = "host", .target = "target", .out_dir = "/out", .read = Input.valid };
    const a = t.allocator;
    try t.expectError(error.UndeclaredProbeSysroot, run(a, &.{"--print=sysroot"}, ctx));
    ctx.sysroot = if (@import("builtin").os.tag == .windows) "C:/sys" else "/sys";
    for ([_][]const S{ &.{"--print=sysroot"}, &.{ "--print", "sysroot" } }) |query| {
        const answer = (try run(a, query, ctx)).stdout;
        defer a.free(answer);
        try t.expectEqualStrings(ctx.sysroot.?, answer[0 .. answer.len - 1]);
        try t.expectEqual('\n', answer[answer.len - 1]);
    }
    if (@import("builtin").os.tag == .macos) if (t.environ.getPosix("BLAZE_HOST_FIXTURE")) |root| {
        const path = try std.fs.path.join(a, &.{ root, "version" });
        defer a.free(path);
        const expected = try std.Io.Dir.cwd().readFileAlloc(t.io, path, a, .limited(4096));
        defer a.free(expected);
        var native = ctx;
        native.host = "aarch64-apple-darwin";
        const actual = (try run(a, &.{ "--verbose", "--version" }, native)).stdout;
        defer a.free(actual);
        try t.expectEqualStrings(expected, actual);
    };
    const listed = (try run(a, &.{ "--print", "target-features", "--target", "aarch64-unknown-linux-gnu" }, ctx)).stdout;
    defer a.free(listed);
    try t.expect(std.mem.startsWith(u8, listed, "Features supported by rustc for this target:\n    aes "));
    try t.expectError(error.UnsupportedProbeTarget, run(a, &.{ "--print", "target-features", "--target", "riscv64gc-unknown-linux-gnu" }, ctx));
    const verbose = (try run(a, &.{"-vV"}, ctx)).stdout;
    defer a.free(verbose);
    try t.expect(std.mem.find(u8, verbose, "host: host\n") != null);
    try t.expectEqualStrings(version, (try run(a, &.{"--version"}, ctx)).stdout);
    const args: []const S = &.{ "--crate-name", "p", "--crate-type=lib", "--out-dir", "/out", "--emit=llvm-ir", "--target", "target", "--edition=2021", "-" };
    try t.expect((try run(a, args, ctx)) == .stdout);
    ctx.read = Input.invalid;
    try t.expect((try run(a, args, ctx)) == .rejected);
    try t.expectError(error.UndeclaredProbeOutput, run(a, &.{ "--out-dir", "/other" }, ctx));
    try t.expectError(error.UnsupportedProbeArgument, run(a, &.{"--version=other"}, ctx));
    try t.expectError(error.InvalidProbeEdition, run(a, &.{"--edition=2050"}, ctx));
}

test "rust.host 3361 status probes select declared files and cfg branches" {
    const t = std.testing;
    const Fixture = struct {
        fn read(_: A, path: S) !S {
            if (!eql(path, "src/check.rs")) return error.UndeclaredProbePath;
            return
            \\#[cfg(all(fixture, target_fact))] pub fn selected(x: u8) -> u8 { x }
            \\#[cfg(not(all(fixture, target_fact)))] pub fn disabled() -> bool { 0u8 }
            ;
        }
    };
    const ctx = Context{ .host = "host", .target = "target", .out_dir = "/out", .read = Fixture.read, .cfg = .{ .flags = &.{"target_fact"} } };
    const cases = [_]struct { S, bool }{
        .{ "--cfg=fixture", true },
        .{ "--cfg=unrelated", false },
    };
    for (cases) |case| {
        const args: []const S = &.{ case[0], "--edition=2021", "--crate-name=check", "--crate-type=lib", "--cap-lints=allow", "--emit=dep-info,metadata", "--out-dir", "/out/probe", "src/check.rs", "--target", "target" };
        try t.expectEqual(case[1], (try run(t.allocator, args, ctx)) == .stdout);
    }
    try t.expectError(error.UndeclaredProbePath, run(t.allocator, &.{ "--crate-type=lib", "src/else.rs" }, ctx));
    try t.expectError(error.UndeclaredProbeOutput, run(t.allocator, &.{"--out-dir=/out/../escaped"}, ctx));
}
