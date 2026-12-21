const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const report = @import("../report/mod.zig");
const common = @import("common.zig");
const emitReport = @import("common.zig").emitReport;
const legacyHint = @import("common.zig").legacyHint;
const diagnose = @import("common.zig").diagnose;
const emitDiagnostics = @import("common.zig").emitDiagnostics;
const elapsedMs = @import("common.zig").elapsedMs;
const Bytes = @import("common.zig").Bytes;
const eq = @import("common.zig").eq;
const Target = @import("target.zig").Target;
const tryJobs = @import("target.zig").tryJobs;
const parseDepSpec = @import("target.zig").parseDepSpec;
const Input = @import("target.zig").Input;

const fixes = @import("fix.zig");

const Recheck = struct {
    input: Input,
    gpa: Allocator,
    io: Io,
    opts: workspace.LoadOptions,
    policy: scripts.PatchPolicy,
    pub fn count(self: Recheck) !usize {
        var ws = try loadPatched(self.input, self.gpa, self.io, self.opts, self.policy, null);
        defer ws.deinit(self.gpa);
        var res = try resolve.resolveWorkspace(self.gpa, &ws);
        defer res.deinit(self.gpa);
        var ctx = try typeck.checkWorkspace(self.gpa, &ws, &res);
        defer ctx.deinit(self.gpa);
        return errorCount(&ws, &res, &ctx);
    }
};
fn errorCount(ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *const typeck.TypeContext) usize {
    return @as(usize, ws.totalParseErrors()) + ws.totalInvalidTokens() + res.error_count + ctx.error_count;
}

pub fn cmdCheck(init: std.process.Init, args: []const []const u8, stdout: anytype) !u8 {
    for (args) |arg| if (eq(arg, "--verify")) return @import("build_cmd.zig").cmdBuild(init, args, stdout);
    const gpa = init.gpa;
    const io = init.io;
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var options = fixes.Options.init(init.minimal.environ);
    var platform: ?Bytes = null;
    var target: Target = .{};
    var jobs: u32 = 0;
    var show_stats = false;
    var include_tests = false;
    var resolve_cargo_lock = false;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);

    var i: usize = 0;
    var patches = try PatchOptions.init(init.minimal.environ);
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (try options.consume(args, &i)) continue;
        if (std.mem.startsWith(u8, arg, "--target=")) {
            platform = arg[9..];
            continue;
        }
        if (try patches.consume(args, &i)) continue;
        if (try target.option(args, &i)) continue;
        if (try tryJobs(args, &i, &jobs)) continue;

        if (std.mem.eql(u8, arg, "--stats")) {
            show_stats = true;
        } else if (eq(arg, "--cargo-lock") or eq(arg, "--resolve-deps")) {
            resolve_cargo_lock = true;
        } else if (std.mem.eql(u8, arg, "--test")) {
            include_tests = true;
        } else if (std.mem.eql(u8, arg, "--dep") and i + 1 < args.len) {
            i += 1;
            const dep = parseDepSpec(args[i]) orelse {
                return diagnose("invalid --dep '{s}' (expected name=path)", .{args[i]});
            };
            try deps.append(gpa, dep);
        } else if (std.mem.startsWith(u8, arg, "--dep=")) {
            const dep = parseDepSpec(arg["--dep=".len..]) orelse {
                return diagnose("invalid '{s}' (expected --dep=name=path)", .{arg});
            };
            try deps.append(gpa, dep);
        } else if (target.positional != null or std.mem.startsWith(u8, arg, "-")) {
            return diagnose("unexpected argument '{s}'", .{arg});
        } else {
            target.positional = arg;
        }
    }
    try options.validate();
    const a = scratch.allocator();
    if (options.undo != null) return options.restore(a, io, target.positional orelse ".", stdout);
    if (options.apply and target.positional != null and !try workspace.pathExists(io, target.positional.?)) return diagnose("--fix requires a local path", .{});
    const input = try Input.select(target, scratch.allocator(), io, init.minimal.environ, false);
    if (input.has_cargo_lock) resolve_cargo_lock = true;
    const path = input.path;

    const t_start = Io.Clock.Timestamp.now(io, .boot);
    const opts: workspace.LoadOptions = .{
        .target = platform orelse (workspace.LoadOptions{}).target,
        .deps = deps.items,
        .jobs = jobs,
        .include_tests = include_tests,
        .environ = init.minimal.environ,
        .resolve_cargo_lock = resolve_cargo_lock,
        .compute_content_hashes = false,
        .dep_interface_only = resolve_cargo_lock,
    };
    var ws = loadPatched(input, gpa, io, opts, patches.policy(), null) catch |err| switch (err) {
        error.MissingCapability, error.DuplicateCapability, error.LinearNotConsumed, error.LinearUsedTwice, error.LinearBranchMismatch, error.MalformedContract, error.RuntimeErasedCall, error.UnionTypeMismatch, error.UnionMatchNotExhaustive, error.InvalidBlazeSyntax => {
            try emitDiagnostics(io, &.{.{ .kind = @errorName(err), .file = path, .message = @errorName(err) }}, target.json_errors);
            return 1;
        },
        else => return err,
    };
    defer ws.deinit(gpa);
    const t_lex_parse = Io.Clock.Timestamp.now(io, .boot);
    const parse_ms = input.parseMs(t_start, t_lex_parse);

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);

    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    const unified = common.cfg.unified() and !target.json_errors;
    if (!options.apply and !options.json and !unified) try emitDiagnostics(io, tctx.diagnostics.items, target.json_errors);
    const t_sema = Io.Clock.Timestamp.now(io, .boot);

    const total_errors = errorCount(&ws, &res, &tctx);
    if (input.id == null and (options.apply or options.hints or options.json)) {
        const verify = Recheck{ .input = input, .gpa = gpa, .io = io, .opts = opts, .policy = patches.policy() };
        const result = options.run(a, io, path, &ws, stdout, total_errors, verify) catch |err| blk: {
            if (options.apply or err == error.WriteFailed) return err;
            std.debug.print("warn: edition hint unavailable for {s}: {t}\n", .{ path, err });
            break :blk null;
        };
        if (result) |status| return status;
    }
    const hint = if (!input.quiet and input.id == null and (show_stats or unified)) try input.hint(a, ws.files.len, parse_ms) else null;
    if (unified) {
        const diagnostics = try checkDiagnostics(a, &ws, tctx.diagnostics.items, total_errors);
        try emitReport(io, .{
            .header = .{
                .command = "check",
                .subject = path,
                .status = if (total_errors == 0) .ok else .err,
                .summary = if (total_errors == 0) "Check passed" else "Check failed",
                .total_ms = elapsedMs(t_start, t_sema),
            },
            .phases = &.{
                .{ .name = "lex", .kind = .lex, .duration_ms = parse_ms },
                .{ .name = "sema", .kind = .sema, .duration_ms = elapsedMs(t_lex_parse, t_sema) },
            },
            .metrics = &.{
                .{ .label = "Crates", .value = try std.fmt.allocPrint(a, "{d}", .{ws.crates.len}) },
                .{ .label = "Files", .value = try std.fmt.allocPrint(a, "{d}", .{ws.files.len}) },
                .{ .label = "Items", .value = try std.fmt.allocPrint(a, "{d}", .{res.items.len}) },
                .{ .label = "Fns", .value = try std.fmt.allocPrint(a, "{d}", .{ws.totalFns()}) },
                .{ .label = "Errors", .value = try std.fmt.allocPrint(a, "{d}", .{total_errors}), .tone = if (total_errors == 0) .ok else .err },
            },
            .diagnostics = diagnostics,
            .hints = if (hint) |h| &.{h} else &.{},
        });
        return @intFromBool(total_errors != 0);
    }
    if (hint) |h| try legacyHint(io, h);
    if (show_stats) {
        try stdout.print(
            "blaze check: lex_parse_ms={d:.3} sema_ms={d:.3} total_ms={d:.3} crates={d} files={d} items={d} fns={d} sysroot_crates={d} errors={d}\n",
            .{
                parse_ms,
                elapsedMs(t_lex_parse, t_sema),
                elapsedMs(t_start, t_sema),
                ws.crates.len,
                ws.files.len,
                res.items.len,
                ws.totalFns(),
                ws.sysrootCrateCount(),
                total_errors,
            },
        );
        try stdout.print("bzdh_hits={d}\n", .{ws.dep_heaps.items.len});
        if (ws.dep_pack_hits != 0 or ws.dep_pack_misses != 0) {
            try stdout.print("dep_packs={d}/{d}\n", .{ ws.dep_pack_hits, ws.dep_pack_misses });
        }
    } else if (total_errors == 0) {
        try stdout.print(
            "ok ({d} files, {d} items, {d} fns, {d} errors)\n",
            .{ ws.files.len, res.items.len, ws.totalFns(), total_errors },
        );
    }

    if (total_errors != 0) {
        if (!target.json_errors) std.debug.print("blaze: error: check failed for '{s}' with {d} errors\n", .{ path, total_errors });
        return 1;
    }
    return 0;
}

fn isExternalRegistryFile(path: Bytes, crate_id: u32) bool {
    return crate_id != 0 and (std.mem.indexOf(u8, path, "/registry/src/") != null or std.mem.indexOf(u8, path, "\\registry\\src\\") != null);
}

fn isExternalRegistryPath(path: Bytes) bool {
    return std.mem.indexOf(u8, path, "/registry/src/") != null or std.mem.indexOf(u8, path, "\\registry\\src\\") != null;
}

pub fn frontendFailed(a: Allocator, io: Io, path: Bytes, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, tctx: *const typeck.TypeContext, unified: bool, json_errors: bool, silent: bool) !bool {
    var parse_errors: u32 = 0;
    var lex_errors: u32 = 0;
    for (ws.files.items(.path), ws.files.items(.crate_id), ws.files.items(.ast), ws.files.items(.lexed)) |id, crate_id, ast, lexed| {
        if (isExternalRegistryFile(ws.interner.get(id), crate_id)) continue;
        parse_errors += ast.summary.error_count;
        lex_errors += lexed.invalid_count;
    }
    const resolve_errors = res.error_count;
    var typeck_diags: std.ArrayList(typeck.Diagnostic) = .empty;
    var typeck_errors: u32 = 0;
    if (tctx.diagnostics.items.len != 0) {
        for (tctx.diagnostics.items) |diag| {
            if (isExternalRegistryPath(diag.file)) continue;
            try typeck_diags.append(a, diag);
            typeck_errors += 1;
        }
    } else {
        typeck_errors = tctx.error_count;
    }
    const total_errors = @as(usize, parse_errors) + lex_errors + resolve_errors + typeck_errors;
    if (total_errors == 0) return false;
    if (silent) return true;

    const summary = try std.fmt.allocPrint(a, "parse errors: {d}, lex errors: {d}, resolve errors: {d}, type errors: {d}", .{ parse_errors, lex_errors, resolve_errors, typeck_errors });
    const errors = typeck_diags.items;
    if (unified and !json_errors) {
        const diagnostics = try checkDiagnostics(a, ws, errors, total_errors);
        try emitReport(io, report.errorReport(common.command, path, summary, diagnostics));
    } else {
        var first = firstSourceError(ws, path);
        if (errors.len != 0) {
            try emitDiagnostics(io, errors, json_errors);
            if (parse_errors == 0 and lex_errors == 0 and errors[0].file.len != 0) first.file = errors[0].file;
        } else if (json_errors) {
            if (parse_errors == 0 and lex_errors == 0 and resolve_errors == 0) first.kind = "type_error";
            first.message = summary;
            try emitDiagnostics(io, &.{first}, true);
        }
        if (!json_errors) std.debug.print("blaze: error: {s}: {s}\n", .{ first.file, summary });
    }
    return true;
}

fn firstSourceError(ws: *const workspace.Workspace, path: Bytes) typeck.Diagnostic {
    const paths = ws.files.items(.path);
    for (paths, ws.files.items(.crate_id), ws.files.items(.ast), ws.files.items(.lexed)) |id, crate_id, ast, lexed| {
        const file_path = ws.interner.get(id);
        if (isExternalRegistryFile(file_path, crate_id)) continue;
        if (lexed.invalid_count != 0 or ast.summary.error_count != 0)
            return .{ .file = file_path, .kind = if (lexed.invalid_count != 0) "lex_error" else "parse_error" };
    }
    // Resolution currently records an aggregate count without a source span.
    return .{ .file = if (paths.len != 0) ws.interner.get(paths[0]) else path, .kind = "resolve_error" };
}

pub fn checkDiagnostics(a: Allocator, ws: *const workspace.Workspace, errors: []const typeck.Diagnostic, count: usize) ![]const report.Diagnostic {
    if (errors.len == 0 and count == 0) return &.{};
    const fix: report.FixBox = .{
        .title = "Verify the correction",
        .summary = "Correct the first error, then check again for dependent errors.",
        .options = &.{.{ .title = "Recheck with source locations", .command = "blaze check --json-errors" }},
    };
    const diagnostics = try a.alloc(report.Diagnostic, @max(1, errors.len));
    if (errors.len == 0) {
        const first = firstSourceError(ws, "");
        diagnostics[0] = .{
            .severity = .err,
            .code = first.kind,
            .subject = first.file,
            .title = try std.fmt.allocPrint(a, "{d} errors including {d} parse errors and {d} invalid tokens", .{ count, ws.totalParseErrors(), ws.totalInvalidTokens() }),
            .fix = fix,
        };
        return diagnostics;
    }
    // Use the exact source snapshot seen by type checking, including imported inputs.
    var sources: std.StringHashMapUnmanaged(Bytes) = .empty;
    for (ws.files.items(.path), ws.files.items(.src)) |id, src| try sources.put(a, ws.interner.get(id), src);
    for (errors, diagnostics) |diag, *out| {
        out.* = .{
            .severity = .err,
            .code = diag.kind,
            .title = if (diag.message.len != 0) diag.message else diag.kind,
            .subject = diag.file,
            .fix = fix,
        };
        if (diag.line != 0) {
            if (sources.get(diag.file)) |src| {
                var lines = std.mem.splitScalar(u8, src, '\n');
                var n: u32 = 1;
                while (lines.next()) |line| : (n += 1) {
                    if (n == diag.line) {
                        out.snippets = try a.dupe(report.Snippet, &.{.{
                            .file = diag.file,
                            .line = n,
                            .col = @max(1, diag.col),
                            .source_line = std.mem.trimEnd(u8, line, "\r"),
                        }});
                        break;
                    }
                }
            }
        }
    }
    return diagnostics;
}

const lang = @import("../lang/mod.zig");
const scripts = @import("../front/build_script_patches.zig");
const entries = lang.registry.PatchRegistry.entries;

// Both command parsers pass every option here before Target consumes
// refresh flags. Build passes only the patch policy on to loadPatched.
threadlocal var heap_policy: @FieldType(workspace.LoadOptions, "heap_policy") = .all;

pub const PatchOptions = struct {
    names: [entries.len + scripts.entries.len]Bytes = undefined,
    len: usize = 0,
    all: bool = false,

    pub fn init(env: std.process.Environ) !PatchOptions {
        _ = @import("../store/os_fast.zig").caps();
        heap_policy = .all;
        var result: PatchOptions = .{};
        var names = std.mem.tokenizeScalar(u8, workspace.lookupEnv(env, "BLAZE_DISABLE_PATCHES") orelse "", ',');
        while (names.next()) |part| {
            const name = std.mem.trim(u8, part, " \t\r\n");
            if (name.len != 0) try result.disable(name);
        }
        return result;
    }

    fn disable(self: *PatchOptions, name: Bytes) !void {
        const one: scripts.PatchPolicy = .{ .disabled_crates = &.{name} };
        const canonical = for (entries) |entry| {
            if (!lang.registry.enabled(.{ .disabled_crates = &.{name} }, entry.crate_name)) break entry.crate_name;
        } else for (scripts.entries) |entry| {
            if (one.disabled(entry.name)) break entry.name;
        } else return diagnose("unknown patch '{s}', see blaze patches", .{name});
        if (!self.policy().disabled(canonical)) {
            self.names[self.len] = canonical;
            self.len += 1;
        }
    }
    pub fn consume(self: *PatchOptions, args: []const Bytes, i: *usize) !bool {
        const arg = args[i.*];
        // --no-cache rebuilds mutable inputs. Locked registry ASTs remain
        // checksum-keyed. Explicit --refresh still bypasses both kinds.
        if (eq(arg, "--refresh")) heap_policy = .disabled;
        if (eq(arg, "--no-cache") and heap_policy == .all) heap_policy = .registry_only;
        if (eq(arg, "--no-patches")) {
            self.all = true;
        } else if (eq(arg, "--disable-patch")) {
            try self.disable(try common.nextValue(args, i));
        } else if (std.mem.startsWith(u8, arg, "--disable-patch=")) {
            try self.disable(arg["--disable-patch=".len..]);
        } else return false;
        return true;
    }

    pub fn policy(self: *const PatchOptions) scripts.PatchPolicy {
        return .{ .disable_all = self.all, .disabled_crates = self.names[0..self.len] };
    }
};

var load_mutex: Io.Mutex = .init;

pub fn loadPatched(input: Input, gpa: Allocator, io: Io, opts: workspace.LoadOptions, policy: scripts.PatchPolicy, source: ?Bytes) !workspace.Workspace {
    const config: lang.PatchConfig = .{ .disable_all = policy.disable_all, .disabled_crates = policy.disabled_crates };
    var ws = blk: {
        load_mutex.lockUncancelable(io);
        defer load_mutex.unlock(io);
        const previous = lang.setDisabled(config);
        defer lang.restoreDisabled(previous);
        var load = opts;
        load.heap_policy = if (policy.disable_all or policy.disabled_crates.len != 0) .disabled else heap_policy;
        break :blk if (source) |src| try workspace.Workspace.loadFromSourceWithOptions(gpa, io, std.fs.path.stem(input.path), src, load) else try input.load(gpa, io, load);
    };
    errdefer ws.deinit(gpa);
    if (config.disable_all) return ws;
    // Preserve native Rust derives. Generated ordering methods rely on
    // qualified trait calls that Rust lowering cannot resolve yet.
    const names = try gpa.alloc(Bytes, config.disabled_crates.len + 1);
    defer gpa.free(names);
    names[0] = "std";
    @memcpy(names[1..], config.disabled_crates);
    const lease = try pool.acquirePool(io, opts.jobs);
    defer lease.release();
    try @import("../sema/parallel_loader.zig").ensureShards(gpa, &ws, lease.pool.threadCount());
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const tmp = arena.allocator();
    const results = try tmp.alloc(anyerror!?workspace.SourceFileRow, ws.files.len);
    var patches = PatchTasks{ .ws = &ws, .names = names, .opts = opts, .results = results };
    // Patches may shift module node indices. Keep the tables frozen until
    // every worker has finished, then rebind edges in file order.
    lease.pool.parallelForSteal(results.len, &patches, PatchTasks.work);
    for (results, 0..) |result, i| {
        if (try result) |next| try workspace.commitExpanded(&ws, gpa, tmp, i, next);
    }
    return ws;
}

const pool = @import("../fast/work_pool.zig");
const PatchTasks = struct {
    ws: *const workspace.Workspace,
    names: []const Bytes,
    opts: workspace.LoadOptions,
    results: []anyerror!?workspace.SourceFileRow,

    fn work(self: *PatchTasks, i: usize, w: *pool.WorkerCtx) void {
        self.results[i] = self.patch(self.ws.shards[w.worker_id].allocator(), i);
    }

    fn patch(self: *PatchTasks, a: Allocator, i: usize) !?workspace.SourceFileRow {
        const row = self.ws.files.get(i);
        if (!std.mem.endsWith(u8, self.ws.interner.get(row.path), ".rs")) return null;
        const src = try lang.patchRust(a, row.src, &row.lexed, .{ .disabled_crates = self.names }) orelse return null;
        var cfg = row.ast.cfg_env;
        cfg.is_test = self.opts.include_tests;
        if (cfg.features.len == 0) cfg.features = self.opts.features;
        return try workspace.parseExpanded(a, row, src, cfg, self.ws.compute_content_hashes);
    }
};

test "os_fast no-cache retains registry heaps and refresh wins in either order" {
    const saved = heap_policy;
    defer heap_policy = saved;
    var options = try PatchOptions.init(.empty);
    var i: usize = 0;
    const t = std.testing;
    try t.expect(!try options.consume(&.{"--no-cache"}, &i));
    try t.expectEqual(.registry_only, heap_policy);
    if (@import("builtin").os.tag != .windows) {
        const vars = [_:null]?[*:0]const u8{"BLAZE_NO_DEP_HEAP=1"};
        const load = workspace.LoadOptions{ .heap_policy = heap_policy, .environ = .{ .block = .{ .slice = &vars } } };
        try t.expect(!load.heapsEnabled());
    }
    try t.expect(!try options.consume(&.{"--refresh"}, &i));
    try t.expectEqual(.disabled, heap_policy);
    try t.expect(!try options.consume(&.{"--no-cache"}, &i));
    try t.expectEqual(.disabled, heap_policy);
}
