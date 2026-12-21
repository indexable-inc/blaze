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
const CommandOptions = @import("target.zig").Options;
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
        try @import("../sema/check/run.zig").check(self.gpa, &ws, &res, &ctx);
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
    var shared: CommandOptions = .{ .command = .check };
    var resolve_cargo_lock = false;
    defer shared.deinit(gpa);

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
        if (try shared.consume(gpa, &target, args, &i)) continue;

        if (eq(arg, "--cargo-lock") or eq(arg, "--resolve-deps")) {
            resolve_cargo_lock = true;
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
    const input = try Input.select(target, scratch.allocator(), io, init.minimal.environ, shared.command);
    if (input.has_cargo_lock) resolve_cargo_lock = true;
    const path = input.path;

    const t_start = Io.Clock.Timestamp.now(io, .boot);
    var expansion: @import("../front/macro/mod.zig").ExpansionDiagnostic = .{};
    const opts: workspace.LoadOptions = shared.withSelection(.{
        .expansion_failure = .{ .arena = a, .result = &expansion },
        .heap_policy = effectiveHeapPolicy(patches.policy()),
        .target = platform orelse (workspace.LoadOptions{}).target,
        .environ = init.minimal.environ,
        .resolve_cargo_lock = resolve_cargo_lock,
        .compute_content_hashes = false,
        .dep_interface_only = resolve_cargo_lock,
    });
    var load_input = input;
    load_input.json_errors = false;
    var ws = loadPatched(load_input, gpa, io, opts, patches.policy(), null) catch |err| switch (err) {
        error.CompileError => {
            const diag: typeck.Diagnostic = if (expansion.file.len == 0)
                try @import("run_cmd.zig").expansionFailure(a, io, path, null)
            else
                .{ .kind = "CompileError", .file = expansion.file, .line = expansion.line, .col = expansion.col, .message = expansion.message };
            if (options.json or common.cfg.format == .json) {
                try std.json.Stringify.value(.{ .errors = 1, .diagnostics = &[_]typeck.Diagnostic{diag} }, .{}, stdout);
                try stdout.writeByte('\n');
            } else try emitDiagnostics(io, &.{diag}, target.json_errors);
            return 1;
        },
        error.MissingCapability, error.DuplicateCapability, error.LinearNotConsumed, error.LinearUsedTwice, error.LinearBranchMismatch, error.MalformedContract, error.RuntimeErasedCall, error.UnionTypeMismatch, error.UnionMatchNotExhaustive, error.InvalidBlazeSyntax => {
            try emitDiagnostics(io, &.{.{ .kind = @errorName(err), .file = path, .message = @errorName(err) }}, target.json_errors);
            return 1;
        },
        else => {
            if (!target.json_errors) return err;
            try emitDiagnostics(io, &.{.{ .kind = @errorName(err), .file = path }}, true);
            return 1;
        },
    };
    defer ws.deinit(gpa);
    const t_lex_parse = Io.Clock.Timestamp.now(io, .boot);
    const parse_ms = input.parseMs(t_start, t_lex_parse);

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);

    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    const snapshot = if (tctx.error_count == 0) try @import("../sema/check/snapshot.zig").Snapshot.open(gpa, io, opts, &ws, &res) else null;
    defer if (snapshot) |s| s.close();
    const reused = try @import("../sema/check/run.zig").analyze(gpa, &ws, &res, &tctx, snapshot);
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
    const BodySummary = @import("../report/model.zig").BodySummary;
    const b = &tctx.bodies;
    const status: u8 = if (total_errors != 0) 1 else if (b.checked < b.total) 2 else 0;
    const reasons = try a.alloc(BodySummary.Reason, b.reasons.keys().len);
    for (reasons, b.reasons.keys(), b.reasons.values()) |*r, name, count| r.* = .{ .name = name, .count = count };
    std.mem.sort(BodySummary.Reason, reasons, {}, BodySummary.Reason.before);
    const bodies: BodySummary = .{
        .status = if (status == 1) "error" else if (status == 2) "incomplete" else "ok",
        .total = b.total,
        .checked = b.checked,
        .errors = b.errors,
        .reasons = reasons,
    };
    if (options.json or target.json_errors) {
        try std.json.Stringify.value(.{ .errors = total_errors, .bodies = bodies, .diagnostics = tctx.diagnostics.items, .hint = options.hint }, .{}, stdout);
        try stdout.writeByte('\n');
        return status;
    }
    const summary = try bodies.describe(a);
    const hint = try input.hint(a, ws.files.len, parse_ms, shared.stats or unified);
    if (unified) {
        const diagnostics = try checkDiagnostics(a, &ws, tctx.diagnostics.items, total_errors);
        try emitReport(io, .{
            .header = .{
                .command = "check",
                .subject = path,
                .status = if (status == 1) .err else if (status == 2) .warn else .ok,
                .summary = summary,
                .total_ms = elapsedMs(t_start, t_sema),
            },
            .bodies = bodies,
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
        return status;
    }
    if (hint) |h| try legacyHint(io, h);
    if (shared.stats) {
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
        try stdout.print("body_hits={d}\n", .{reused});
        if (ws.dep_pack_hits != 0 or ws.dep_pack_misses != 0) {
            try stdout.print("dep_packs={d}/{d}\n", .{ ws.dep_pack_hits, ws.dep_pack_misses });
        }
    }
    try stdout.print("{s} ({d} files, {d} items, {d} fns, {d} errors)\n", .{ summary, ws.files.len, res.items.len, ws.totalFns(), total_errors });
    if (total_errors != 0) {
        if (!target.json_errors) std.debug.print("blaze: error: check failed for '{s}' with {d} errors\n", .{ path, total_errors });
        return 1;
    }
    return status;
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

fn effectiveHeapPolicy(policy: scripts.PatchPolicy) @FieldType(workspace.LoadOptions, "heap_policy") {
    return if (policy.disable_all or policy.disabled_crates.len != 0) .disabled else heap_policy;
}

pub fn loadPatched(input: Input, gpa: Allocator, io: Io, opts: workspace.LoadOptions, policy: scripts.PatchPolicy, source: ?Bytes) !workspace.Workspace {
    const config: lang.PatchConfig = .{ .disable_all = policy.disable_all, .disabled_crates = policy.disabled_crates };
    var ws = blk: {
        load_mutex.lockUncancelable(io);
        defer load_mutex.unlock(io);
        const previous = lang.setDisabled(config);
        defer lang.restoreDisabled(previous);
        var load = opts;
        load.heap_policy = effectiveHeapPolicy(policy);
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
        const patched = result catch |err| switch (err) {
            error.DeriveExpansionFailed => {
                if (opts.expansion_failure) |sink| sink.result.* = .{
                    .file = try sink.arena.dupe(u8, ws.interner.get(ws.files.items(.path)[i])),
                    .message = "cannot expand derive with this item or helper attribute",
                };
                return error.CompileError;
            },
            else => return err,
        };
        if (patched) |next| try workspace.commitExpanded(&ws, gpa, tmp, i, next);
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
        const Paths = @import("../front/derive_paths.zig").Paths;
        const config = lang.PatchConfig{ .disabled_crates = self.names };
        const paths = Paths{ .src = row.src, .lexed = &row.lexed, .ast = &row.ast, .config = config };
        const canonical = try paths.canonical(a);
        const input = canonical orelse row.src;
        const lexed = if (canonical != null) try @import("../front/lexer.zig").lex(a, input) else row.lexed;
        const src = try lang.patchRust(a, input, &lexed, config) orelse {
            if (canonical != null) return error.DeriveExpansionFailed;
            return null;
        };
        var cfg = row.ast.cfg_env;
        cfg.is_test = self.opts.include_tests;
        const expanded = try workspace.parseExpanded(a, row, src, cfg, self.ws.compute_content_hashes);
        if (canonical != null) {
            const after = Paths{ .src = src, .lexed = &expanded.lexed, .ast = &expanded.ast, .config = config };
            if (try after.remaining() != null) return error.DeriveExpansionFailed;
        }
        return expanded;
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

test "main.check directory reports only the active compile_error with its source span" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    try dir.dir.writeFile(t.io, .{
        .sub_path = "probe.rs",
        .data =
        \\#[cfg(any())]
        \\compile_error!("inactive");
        \\  compile_error!("missing feature");
        ,
    });
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var init: std.process.Init = undefined;
    init.gpa = t.allocator;
    init.io = t.io;
    init.minimal.environ = .empty;
    const root = try dir.dir.realPathFileAlloc(t.io, ".", a);
    var out = Io.Writer.Allocating.init(a);
    try t.expectEqual(1, try cmdCheck(init, &.{ root, "--json" }, &out.writer));
    const result = try std.json.parseFromSliceLeaky(struct {
        errors: u32,
        diagnostics: []const typeck.Diagnostic,
    }, a, out.written(), .{});
    try t.expectEqual(1, result.errors);
    try t.expectEqual(1, result.diagnostics.len);
    const diag = result.diagnostics[0];
    try t.expectEqualStrings("probe.rs", std.fs.path.basename(diag.file));
    try t.expectEqual(3, diag.line);
    try t.expectEqual(3, diag.col);
    try t.expectEqualStrings("missing feature", diag.message);
}

test "main.check feature selection changes active bodies on a warm workspace" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    try dir.dir.createDir(t.io, "src", .default_dir);
    try dir.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "featprobe"
        \\version = "0.1.0"
        \\edition = "2021"
        \\[features]
        \\pg = []
    });
    try dir.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data =
        \\pub fn ok() -> u32 { 1 }
        \\#[cfg(feature = "pg")]
        \\pub fn bad() -> u32 { "not a number" }
    });
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var init: std.process.Init = undefined;
    init.gpa = t.allocator;
    init.io = t.io;
    init.minimal.environ = .empty;
    const root = try dir.dir.realPathFileAlloc(t.io, ".", a);
    // Exercise both check snapshots and module heaps in an isolated test store.
    const home = try std.fmt.allocPrintSentinel(a, "HOME={s}", .{root}, 0);
    const vars = [_:null]?[*:0]const u8{home.ptr};
    if (@hasField(@TypeOf(init.minimal.environ.block), "slice")) init.minimal.environ = .{ .block = .{ .slice = &vars } };
    var out = Io.Writer.Allocating.init(a);
    try t.expectEqual(0, try cmdCheck(init, &.{ root, "--json" }, &out.writer));
    try t.expectEqual(1, try cmdCheck(init, &.{ root, "--json", "--features", "pg" }, &out.writer));
    try t.expectEqual(1, try cmdCheck(init, &.{ root, "--json", "--all-features" }, &out.writer));
    try t.expectEqual(0, try cmdCheck(init, &.{ root, "--json", "--no-default-features" }, &out.writer));
    try t.expectEqual(0, try cmdCheck(init, &.{ root, "--json" }, &out.writer));
    try t.expectEqual(1, try cmdCheck(init, &.{ root, "--json", "--features=pg" }, &out.writer));
}

test "main.derived static string field accepts visitors and rejects escaping locals" {
    const a = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const layout =
        \\#[derive(Debug, Clone, Copy, serde::Deserialize)]
        \\pub struct Layout {
        \\    pub root: &'static str,
        \\}
    ;
    const invalid = layout ++
        \\
        \\fn bad() {
        \\    struct Local;
        \\    impl Local {
        \\        fn leak() -> &'static u32 { let n = 42u32; &n }
        \\    }
        \\}
    ;
    for ([_]Bytes{ layout, invalid }, 0..) |src, i| {
        try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data = src });
        const file = try tmp.dir.realPathFileAlloc(io, "lib.rs", a);
        defer a.free(file);
        var ws = try loadPatched(.{ .path = file }, a, io, .{}, .{}, null);
        defer ws.deinit(a);
        var res = try resolve.resolveWorkspace(a, &ws);
        defer res.deinit(a);
        var ctx = try typeck.checkWorkspace(a, &ws, &res);
        defer ctx.deinit(a);
        for ([_]Bytes{ "visit_map", "visit_seq" }) |method| {
            for (res.items.items(.name), ctx.fn_sigs.rows) |name, sig| {
                if (sig != null and eq(ws.interner.get(name), method)) break;
            } else return error.MissingVisitorBody;
        }
        try @import("../sema/check/run.zig").check(a, &ws, &res, &ctx);
        try std.testing.expectEqual(i, errorCount(&ws, &res, &ctx));
        if (i == 1) try std.testing.expectEqualStrings("dangling_reference", ctx.diagnostics.items[0].kind);
    }
}

test "main.qualified derives resolve on both sides of a helper" {
    const t = std.testing;
    const src =
        \\#[derive(serde::Serialize)]
        \\#[serde(rename_all = "kebab-case")]
        \\#[derive(serde::Deserialize)]
        \\pub struct S;
    ;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    try dir.dir.writeFile(t.io, .{ .sub_path = "sd1.rs", .data = src });
    const path = try dir.dir.realPathFileAlloc(t.io, "sd1.rs", t.allocator);
    defer t.allocator.free(path);
    var ws = try loadPatched(.{ .path = path }, t.allocator, t.io, .{}, .{}, null);
    defer ws.deinit(t.allocator);
    var res = try resolve.resolveWorkspace(t.allocator, &ws);
    defer res.deinit(t.allocator);
    try t.expectEqual(0, res.error_count);
    for ([_]Bytes{ "serialize", "deserialize" }) |method| {
        for (res.items.items(.name)) |name| {
            if (@backingInt(name) != resolve.NONE and eq(ws.interner.get(name), method)) break;
        } else return error.MissingDerivedMethod;
    }
    var ctx = try typeck.checkWorkspace(t.allocator, &ws, &res);
    defer ctx.deinit(t.allocator);
    try @import("../sema/check/run.zig").check(t.allocator, &ws, &res, &ctx);
    try t.expectEqual(0, errorCount(&ws, &res, &ctx));
}

test "main.a rejected helper cannot disappear beside a successful derive" {
    const t = std.testing;
    const src =
        \\#[derive(serde::Serialize)]
        \\struct Good;
        \\#[derive(serde::Serialize)]
        \\#[serde(rename_all = "bad-case")]
        \\#[derive(serde::Deserialize)]
        \\pub struct S;
    ;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    try dir.dir.writeFile(t.io, .{ .sub_path = "sd1.rs", .data = src });
    const path = try dir.dir.realPathFileAlloc(t.io, "sd1.rs", t.allocator);
    defer t.allocator.free(path);
    if (loadPatched(.{ .path = path }, t.allocator, t.io, .{}, .{}, null)) |ws| {
        var loaded = ws;
        loaded.deinit(t.allocator);
        return error.AcceptedInvalidHelper;
    } else |err| try t.expectEqual(error.CompileError, err);
}

test "main.workspace members unify forwarded features before parsing" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    try dir.dir.createDirPath(t.io, "a/src");
    try dir.dir.createDirPath(t.io, "b/src");
    try dir.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[workspace]\nmembers = [\"a\", \"b\"]" });
    try dir.dir.writeFile(t.io, .{ .sub_path = "a/Cargo.toml", .data =
        \\[package]
        \\name = "a"
        \\[features]
        \\extra = ["b/pg"]
        \\[dependencies]
        \\b = { path = "../b" }
    });
    try dir.dir.writeFile(t.io, .{ .sub_path = "a/src/lib.rs", .data = "pub fn ok() {}" });
    try dir.dir.writeFile(t.io, .{ .sub_path = "b/Cargo.toml", .data = "[package]\nname = \"b\"\n[features]\npg = []" });
    try dir.dir.writeFile(t.io, .{ .sub_path = "b/src/lib.rs", .data =
        \\#[cfg(feature = "pg")]
        \\pub fn bad() -> u32 { "not a number" }
    });
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var init: std.process.Init = undefined;
    init.gpa = t.allocator;
    init.io = t.io;
    init.minimal.environ = .empty;
    const root = try dir.dir.realPathFileAlloc(t.io, ".", a);
    var out = Io.Writer.Allocating.init(a);
    try t.expectEqual(0, try cmdCheck(init, &.{ root, "--json" }, &out.writer));
    try t.expectEqual(1, try cmdCheck(init, &.{ root, "--json", "--features=a/extra" }, &out.writer));
    try t.expectError(error.UnknownFeature, cmdCheck(init, &.{ root, "--json", "--features=missing" }, &out.writer));
}
