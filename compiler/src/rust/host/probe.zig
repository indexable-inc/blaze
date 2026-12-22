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
    stdin: bool = false,
};

fn parse(args: []const S, ctx: Context) !Options {
    var opts: Options = .{};
    const Key = enum { @"crate-type", @"crate-name", edition, target, @"out-dir", emit };
    var seen: std.EnumSet(Key) = .empty;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (eql(arg, "-")) {
            if (opts.stdin) return error.MultipleProbeInputs;
            opts.stdin = true;
            continue;
        }
        if (!std.mem.startsWith(u8, arg, "--")) return error.UnsupportedProbeArgument;
        const end = std.mem.findScalar(u8, arg, '=') orelse arg.len;
        const key = std.meta.stringToEnum(Key, arg[2..end]) orelse return error.UnsupportedProbeArgument;
        if (seen.contains(key)) return error.RepeatedProbeOption;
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
                if (!eql(value, ctx.out_dir)) return error.UndeclaredProbeOutput;
            },
            .emit => {
                if (!eql(value, "llvm-ir") and !eql(value, "metadata")) return error.UnsupportedProbeEmission;
            },
        }
    }
    if (!opts.stdin) return error.MissingProbeInput;
    if (!opts.library) return error.UnsupportedProbeCrateType;
    return opts;
}

pub fn run(a: A, args: []const S, context: Context) !Result {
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
        return .{ .stdout = try std.fmt.allocPrint(a, version ++ "binary: rustc\ncommit-hash: " ++ commit ++ "\ncommit-date: " ++ date ++ "\nhost: {s}\nrelease: " ++ release ++ "\n", .{context.host}) };
    }
    const opts = try parse(args, context);
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const mem = arena.allocator();
    var session = try Session.init(mem, context.libraries);
    const id = std.math.cast(u32, context.libraries.len) orelse return error.TooManyProbeLibraries;
    const root = try session.add(.{
        .symbols = session.symbols,
        .id = @fromBackingInt(id),
        .name = opts.name,
        .file = "-",
        .read = context.read,
        .edition = opts.edition,
        .libraries = context.libraries,
        .cfg = context.cfg,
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
        const typed = try body.check(mem, types, &q, &h, opts.edition);
        for (typed.faults) |fault| if (fault.code == .gap) return error.GapProbeBody;
        if (typed.faults.len != 0) return .{ .rejected = @tagName(typed.faults[0].code) };
        const erased = try @import("../types/mod.zig").fold.erase(types, output);
        const checked = try flow.runWithItems(mem, types, &q, &h, &typed, erased, opts.edition, true);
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
