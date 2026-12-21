const execution = @import("execution.zig");
const wire = @import("accel_wire.zig");
const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const valid_store = @import("../valid_store.zig");
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const opt = @import("../ir/opt.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const demand_jit = @import("../tier0/demand.zig");
const jit = @import("../codegen/jit.zig");
const report = @import("../report/mod.zig");
const common = @import("common.zig");
const emitReport = @import("common.zig").emitReport;
const legacyHint = @import("common.zig").legacyHint;
const diagnose = @import("common.zig").diagnose;
const positiveOption = @import("common.zig").positiveOption;
const emitDiagnostics = @import("common.zig").emitDiagnostics;
const elapsedMs = @import("common.zig").elapsedMs;
const Bytes = @import("common.zig").Bytes;
const eq = @import("common.zig").eq;
const nextValue = @import("common.zig").nextValue;
const Target = @import("target.zig").Target;
const CommandOptions = @import("target.zig").Options;
const Input = @import("target.zig").Input;
const frontendFailed = @import("check_cmd.zig").frontendFailed;
const checkDiagnostics = @import("check_cmd.zig").checkDiagnostics;
const TestEnv = @import("test_env.zig").TestEnv;

// Workspace loading currently returns only an error tag for a failed
// expansion. A leading compile_error! is unconditional. Don't attribute
// errors to later invocations which could be under cfg or in a macro body.
pub fn expansionFailure(tmp: Allocator, io: Io, path: Bytes, pkg: ?Target.Package) !typeck.Diagnostic {
    var diag = typeck.Diagnostic{ .kind = "CompileError", .file = path, .message = "macro expansion failed (compile_error! or invalid cfg_select!)" };
    const root = if (workspace.isSource(path)) path else if (pkg) |p|
        if (p.data.lib_path) |rel| try std.fs.path.join(tmp, &.{ p.dir, rel }) else (try workspace.implicitSource(tmp, io, p.dir, "src/lib")) orelse return diag
    else
        return diag;
    const src = try workspace.readSource(.cwd(), io, tmp, root);
    const tokens = try @import("../front/lexer.zig").lex(tmp, src);
    const tags = tokens.tokens.items(.tag);
    if (tags.len < 6 or !eq(tokens.slice(src, 0), "compile_error") or tags[1] != .bang or
        tags[2] != .l_paren or (tags[3] != .str_lit and tags[3] != .raw_str_lit) or tags[4] != .r_paren) return diag;
    diag.file = root;
    const prefix = src[0..tokens.tokens.items(.start)[0]];
    diag.line = @intCast(1 + std.mem.countScalar(u8, prefix, '\n'));
    diag.col = @intCast(1 + prefix.len - (if (std.mem.lastIndexOfScalar(u8, prefix, '\n')) |i| i + 1 else 0));
    diag.message = src[tokens.tokens.items(.start)[0] .. tokens.tokens.items(.start)[4] + 1];
    return diag;
}

pub fn cmdRun(init: std.process.Init, args: []const []const u8, stdout: anytype, test_mode: bool) !u8 {
    if (builtin.os.tag == .windows and !test_mode and args.len == 1 and eq(args[0], @import("worker/windows.zig").marker)) return @import("worker/windows.zig").entry(init.io);
    if (!test_mode and args.len != 0 and eq(args[0], "--gpu=metal")) {
        if (args.len != 2) return diagnose("usage: blaze run --gpu=metal FILE", .{});
        return @import("gpu_cmd.zig").execute(init.gpa, init.io, args[1], null, stdout);
    }
    return execute(init.gpa, init.io, init.minimal.environ, args, stdout, test_mode, null);
}

pub fn execute(gpa: Allocator, io: Io, environ: std.process.Environ, args: []const Bytes, stdout: anytype, test_mode: bool, cache_dir: ?Io.Dir) !u8 {
    var filters: std.ArrayList(Bytes) = .empty;
    defer filters.deinit(gpa);
    var exact = false;
    var list = false;
    var library_only = false;
    var harness = false;
    var selection: enum { normal, ignored, all } = .normal;
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var guest: []const []const u8 = &.{};
    var target: Target = .{};
    var shared: CommandOptions = .{ .command = if (test_mode) .tests else .run, .tests = test_mode };
    var lazy_slots = false;
    var incremental = false;
    var no_cache = false;
    var inc_path: ?Bytes = null;
    var sfi_fast = false;
    var climb_progress = false;
    var timeout_ms: u32 = 5000;
    defer shared.deinit(gpa);

    var i: usize = 0;
    var patches = try @import("check_cmd.zig").PatchOptions.init(environ);
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (!harness and try patches.consume(args, &i)) continue;
        if (test_mode) {
            if (eq(arg, "--")) {
                harness = true;
                guest = args[i + 1 ..];
                continue;
            }
            // JIT tests write directly to the caller's descriptors.
            if (eq(arg, "--climb-progress")) {
                climb_progress = true;
                continue;
            }
            if (eq(arg, "--nocapture") or eq(arg, "--show-output")) continue;
            if (eq(arg, "--exact")) {
                exact = true;
                continue;
            }
            if (!harness and eq(arg, "--lib")) {
                library_only = true;
                continue;
            }
            if (eq(arg, "--list")) {
                list = true;
                continue;
            }
            if (eq(arg, "--ignored") or eq(arg, "--include-ignored")) {
                const only = eq(arg, "--ignored");
                if (selection != .normal and only != (selection == .ignored))
                    return diagnose("--ignored and --include-ignored conflict", .{});
                selection = if (only) .ignored else .all;
                continue;
            }
            if (harness) {
                if (eq(arg, "--format") or std.mem.startsWith(u8, arg, "--format=")) {
                    const format = if (eq(arg, "--format")) try nextValue(args, &i) else arg[9..];
                    if (!eq(format, "terse") and !eq(format, "pretty")) return diagnose("expected terse or pretty", .{});
                    target.quiet = eq(format, "terse");
                } else if (eq(arg, "--quiet") or eq(arg, "-q")) {
                    target.quiet = true;
                } else if (std.mem.startsWith(u8, arg, "-")) {
                    return diagnose("unknown test option '{s}'", .{arg});
                } else try filters.append(gpa, arg);
                continue;
            }
            if (try positiveOption("--timeout-ms", args, &i)) |n| {
                timeout_ms = @min(n, 5000);
                continue;
            }
        }
        if (test_mode and eq(arg, "--inc")) {
            incremental = true;
            continue;
        }
        if (test_mode and eq(arg, "--no-cache")) {
            no_cache = true;
            target.refresh = true;
            continue;
        }
        if (test_mode and (eq(arg, "--inc-cache") or std.mem.startsWith(u8, arg, "--inc-cache="))) {
            inc_path = if (eq(arg, "--inc-cache")) try nextValue(args, &i) else arg["--inc-cache=".len..];
            if (inc_path.?.len == 0) return diagnose("empty incremental cache path", .{});
            incremental = true;
            continue;
        }
        if (!test_mode and eq(arg, "--speculative")) {
            return diagnose("'--speculative' is a synthetic microbenchmark only; run 'blaze bench-ood' instead", .{});
        }
        if (!test_mode and eq(arg, "--lazy")) {
            lazy_slots = true;
            continue;
        }
        if (!test_mode and eq(arg, "--sfi-fast")) {
            sfi_fast = true;
            continue;
        }
        if (!test_mode and std.mem.eql(u8, arg, "--")) {
            guest = args[i + 1 ..];
            break;
        }
        if (try shared.consume(gpa, &target, args, &i)) continue;

        if (test_mode and std.mem.eql(u8, arg, "--filter") and i + 1 < args.len) {
            i += 1;
            try filters.append(gpa, args[i]);
        } else if (test_mode and std.mem.startsWith(u8, arg, "--filter=")) {
            try filters.append(gpa, arg[9..]);
        } else if (std.mem.startsWith(u8, arg, "-")) {
            return diagnose("unexpected or incomplete option '{s}'", .{arg});
        } else if (target.positional != null and test_mode) {
            try filters.append(gpa, arg);
        } else if (target.positional != null) {
            return diagnose("unexpected argument '{s}'", .{arg});
        } else {
            target.positional = arg;
        }
    }
    var input = try Input.select(target, scratch.allocator(), io, environ, shared.command);
    if (library_only) {
        if (target.bin != null or input.id != null or workspace.isSource(input.path))
            return diagnose("--lib requires a package", .{});
        const a = scratch.allocator();
        const pkg = try common.readManifest(a, io, input.path);
        input.path = if (pkg.lib_path) |rel| try std.fs.path.join(a, &.{ input.path, rel }) else try workspace.implicitSource(a, io, input.path, "src/lib") orelse return diagnose("no library target in '{s}'", .{input.path});
    }
    const path = input.path;
    // Listing and running must select the same package features. Binary
    // discovery stays deferred until after listing and filtering.
    var test_env: TestEnv = if (test_mode and input.id == null) try TestEnv.init(gpa, io, path, environ, false) else .{ .environ = environ, .io = io };
    defer test_env.deinit(gpa);

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    const tmp = scratch.allocator();
    const argc = guest.len + 1;
    const trace_exit = !sfi_fast and eq(workspace.lookupEnv(environ, "BLAZE_BACKTRACE") orelse "", "1");
    if (lazy_slots and !jit.Lazy.supported_host) return diagnose("--lazy requires Apple Silicon macOS", .{});
    if (lazy_slots and (shared.release or sfi_fast)) return diagnose("--lazy conflicts with --release and --sfi-fast", .{});
    const unified = common.cfg.unified() and (test_mode or shared.stats or common.cfg.explicit_format != null or common.cfg.report_html != null);
    const load: workspace.LoadOptions = shared.withSelection(.{
        .example_dir = input.example_dir,
        .compute_content_hashes = false,
        .environ = environ,
        .resolve_cargo_lock = true,
    });
    const dir = if (!patches.all and patches.len == 0 and !test_mode and !trace_exit and !sfi_fast and !target.refresh and input.id == null and !target.reporting()) blk: {
        if (cache_dir) |d| break :blk d;
        if (workspace.lookupEnv(load.environ, "BLAZE_STORE_DIR")) |root| break :blk try images.openStoreDir(io, root);
        if (builtin.is_test) break :blk null;
        const home = workspace.lookupEnv(load.environ, "HOME") orelse break :blk null;
        break :blk try images.openDir(io, home);
    } else null;
    defer if (dir) |d| if (cache_dir == null) d.close(io);
    // Probe binds the source inventory and compiler identity. A lazy snapshot
    // is valid only for the release tier and has a separate compilation policy.
    // Optimize native test bodies before starting their execution timers.
    // Keep test cfg, assertions and panic handling independent of optimization.
    const linux_jit = builtin.os.tag == .linux and builtin.cpu.arch == .aarch64;
    const tier: u8 = @intFromBool(test_mode or shared.release or lazy_slots);
    const probe = if (dir) |d| try artifact_cache.Probe.init(
        .{ .a = gpa, .io = io, .dir = d },
        tmp,
        path,
        "jit",
        try std.fmt.allocPrint(tmp, "BZJIT02/{s}/{d}/{s}/{x}/{s}", .{ images.target_tag, tier, if (lazy_slots) "lazy" else if (linux_jit) "linux-svc-v1" else "module", load.featureKey(), input.example_dir orelse "" }),
        load,
    ) else null;
    if (probe) |p| if (try p.lookup()) |key| if (try p.fetch(key)) |found| hit_block: {
        var hit = found;
        defer hit.deinit();
        const t5 = Io.Clock.Timestamp.now(io, .boot);
        var warm: demand_jit.LazyJitEngine = undefined;
        const image = if (lazy_slots) try execution.LazyIndex.load(tmp, .{ .dir = p.c.dir, .io = io }, hit.bytes, &warm) orelse break :hit_block else try images.decode(tmp, hit.bytes);
        defer if (lazy_slots) warm.deinit();
        if (image.opt_tier != tier or !eq(image.target_tag, images.target_tag)) return error.WrongJitImage;
        var loaded_hit: jit.JitArena = undefined;
        const arena = if (lazy_slots) &warm.arena else blk: {
            loaded_hit = try jit.JitArena.load(gpa, &image.compiled);
            break :blk &loaded_hit;
        };
        defer if (!lazy_slots) arena.deinit();
        const argv = try guestArgs(tmp, path, guest, environ, null);
        std.mem.writeInt(u64, arena.globals[0..8], argc, .little);
        std.mem.writeInt(u64, arena.globals[8..16], @intFromPtr(argv.ptr), .little);
        const t6 = Io.Clock.Timestamp.now(io, .boot);
        const result = try execution.invoke(tmp, arena, image, if (lazy_slots) &warm else null);
        const end = Io.Clock.Timestamp.now(io, .boot);
        const counts = if (lazy_slots and shared.stats) try std.fmt.allocPrint(tmp, "lazy_compiled=0/{d} tier1_hits={d} promotions=0", .{ warm.table.slots.len, warm.cache_hits }) else null;
        if (unified) {
            const report_view = execution.ExecutionReport{ .lazy_stats = counts, .a = tmp, .subject = path, .files = 0, .parse_ms = 0, .incremental = false, .quiet = input.quiet };
            try report_view.run(io, result, image.compiled.code_words, .{ t0, t0, t0, t0, t0, t5, t6, end });
        } else if (shared.stats) try stdout.print("blaze run: result={d} preparse_hits=1 lex_parse_ms=0.000 sema_ms=0.000 lower_ms=0.000 opt_ms=0.000 codegen_ms=0.000 jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} code_words={d}\n", .{ result, elapsedMs(t5, t6), elapsedMs(t6, end), elapsedMs(t0, end), image.compiled.code_words });
        if (!unified) if (counts) |line| try stdout.print("blaze run: {s}\n", .{line});
        return @truncate(result);
    };
    var load_input = input;
    load_input.json_errors = false;
    var ws = @import("check_cmd.zig").loadPatched(load_input, gpa, io, load, patches.policy(), null) catch |err| {
        const diag: typeck.Diagnostic = if (err == error.CompileError)
            try expansionFailure(tmp, io, path, test_env.pending)
        else
            .{ .kind = @errorName(err), .file = path };
        if (target.json_errors) {
            try emitDiagnostics(io, &.{diag}, true);
            return error.Diagnosed;
        }
        if (err == error.CompileError) return diagnose("{s}: {s}: {s}", .{ diag.file, diag.kind, diag.message });
        return err;
    };
    defer ws.deinit(gpa);
    const t1 = Io.Clock.Timestamp.now(io, .boot);
    const parse_ms = input.parseMs(t0, t1);
    var view = execution.ExecutionReport{ .a = scratch.allocator(), .subject = path, .files = ws.files.len, .parse_ms = parse_ms, .incremental = incremental and !no_cache, .quiet = input.quiet };
    defer view.cases.deinit(gpa);
    if (try input.hint(view.a, ws.files.len, parse_ms, !list and (shared.stats or common.cfg.format == .tty or common.cfg.explicit_format != null or (test_mode and unified)))) |h| {
        if (unified) view.hint = h else try legacyHint(io, h);
    }

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    try @import("../sema/check/run.zig").checkForEmission(gpa, &ws, &res, &tctx);
    // An unsupported derive can leave a perfectly lowerable test body.
    // Require expansion before listing, reusing or running any test.
    if (test_mode) {
        var derives = res.item_derives.iterator();
        while (derives.next()) |entry| {
            if (!entry.value_ptr.unexpanded) continue;
            const id = entry.key_ptr.*;
            const file = res.items.items(.file_id)[id];
            const node = res.items.items(.ast_node)[id];
            const name_tok = ws.files.items(.ast)[file].nodes.items(.main_tok)[node] + 1;
            try @import("../sema/typeck/intern.zig").recordError(&tctx, gpa, &ws, file, name_tok, "UnexpandedDerive", "cannot run tests with an unexpanded derive");
        }
    }
    if (try frontendFailed(scratch.allocator(), io, path, &ws, &res, &tctx, unified, target.json_errors, false)) return 1;
    const t2 = Io.Clock.Timestamp.now(io, .boot);

    // A file target owns crate zero. Its Cargo dependencies provide symbols,
    // but their private test suites are not part of this invocation.
    if (test_mode) {
        var kept: usize = 0;
        for (res.test_items.items) |entry| {
            const file = res.items.items(.file_id)[entry.item_id];
            const name = entry.qualified_name;
            const matched = for (filters.items) |pattern| {
                const hit = if (exact)
                    eq(name, pattern)
                else if (std.mem.endsWith(u8, pattern, "$"))
                    std.mem.endsWith(u8, name, pattern[0 .. pattern.len - 1])
                else
                    std.mem.indexOf(u8, name, pattern) != null;
                if (hit) break true;
            } else filters.items.len == 0;
            const owner = ws.files.items(.crate_id)[file];
            const root = ws.crates.items(.root_file)[owner];
            const dependency = owner != 0 and (workspace.isSource(path) or (root != workspace.NONE and std.fs.path.isAbsolute(ws.interner.get(ws.files.items(.path)[root]))));
            if (dependency or !matched or (selection == .ignored and !entry.ignored)) {
                gpa.free(entry.qualified_name);
                continue;
            }
            res.test_items.items[kept] = entry;
            if (selection != .normal) res.test_items.items[kept].ignored = false;
            kept += 1;
        }
        res.test_items.items.len = kept;
        if (list) {
            for (res.test_items.items) |entry| try stdout.print("{s}: test\n", .{entry.qualified_name});
            if (!input.quiet) try stdout.print("{d} tests, 0 benchmarks\n", .{kept});
            return 0;
        }
        if (kept == 0) {
            const end = Io.Clock.Timestamp.now(io, .boot);
            return execution.testReport(io, &view, stdout, shared.stats, parse_ms, 0, 0, 0, 0, .{ t0, t1, t2, end, end, end, end, end });
        }
        try test_env.discover(gpa, &ws, &res, load, shared.release);
    }
    // Discovery supplies CARGO_BIN_EXE_* for both env! and the guest's envp.
    const env = if (test_mode) try test_env.merged(tmp) else null;
    const guest_env = if (env) |*map| map else null;
    const argv = try guestArgs(tmp, path, guest, environ, guest_env);
    const opts: lower.LowerOptions = .{
        .guest_env = guest_env,
        .jobs = shared.jobs,
        .mode = .native,
        .emit_macho_entry = false,
        .test_mode = test_mode,
        .test_filter = null,
        .test_panic_addr = if (test_mode) @intFromPtr(&jit.blazeTestPanicUnwind) else if (trace_exit) @intFromPtr(&jit.traceExit) else 0,
        .print_error = !target.reporting() and !unified,
        .collect_errors = target.collect_errors,
        .json_errors = target.json_errors,
    };
    const demand = !lazy_slots and probe == null and jit.Lazy.supported_host and !trace_exit and !shared.release and !test_mode and !sfi_fast;
    var state: demand_jit.Demand = .{ .ws = &ws, .res = res, .tc = &tctx, .opts = opts };
    defer state.deinit(gpa);
    var lowered = (if (demand) state.start(gpa) else if (test_mode) execution.lowerTests(gpa, &ws, &res, &tctx, opts) else lower.lowerWorkspace(gpa, &ws, &res, &tctx, opts)) catch |err| {
        if (err == error.NoMain) return diagnose("no `fn main` found in {s}", .{path});
        if (target.json_errors and err != error.OutOfMemory) return 1;
        return err;
    };
    defer lowered.deinit(gpa);
    if (lowered.diagnostics.items.len != 0) {
        if (test_mode and shared.stats and !target.json_errors and !unified) {
            const end = Io.Clock.Timestamp.now(io, .boot);
            try stdout.print("blaze test: files={d} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} total_ms={d:.3} errors={d} ran=0\n", .{ ws.files.len, parse_ms, elapsedMs(t1, t2), elapsedMs(t2, end), elapsedMs(t0, end), lowered.diagnostics.items.len });
        }
        if (unified and !target.json_errors) {
            const diagnostics = try checkDiagnostics(scratch.allocator(), &ws, lowered.diagnostics.items, lowered.diagnostics.items.len);
            try emitReport(io, report.errorReport(common.command, path, "Lowering failed", diagnostics));
        } else try emitDiagnostics(io, lowered.diagnostics.items, target.json_errors);
        return 1;
    }
    const t3 = Io.Clock.Timestamp.now(io, .boot);

    var ignored: usize = 0;
    if (test_mode) {
        try wire.useProcessTestArgs(gpa, &lowered, &tctx);
        for (res.test_items.items) |entry| {
            if (!entry.ignored) continue;
            if (unified) try view.cases.append(gpa, .{ .name = entry.qualified_name, .status = .ignored, .duration_ms = 0 }) else try stdout.print("test {s} ... ignored\n", .{entry.qualified_name});
            ignored += 1;
        }
        if (lowered.test_fns.items.len == 0) {
            const end = Io.Clock.Timestamp.now(io, .boot);
            return execution.testReport(io, &view, stdout, shared.stats, parse_ms, 0, 0, ignored, 0, .{ t0, t1, t2, t3, t3, t3, t3, end });
        }
    }
    // The ABI table is keyed by the original function IDs.
    const original_abi = if (!test_mode and lowered.main_fn != null) lowered.fn_abis.items[lowered.main_fn.?] else null;
    if (!demand and !lazy_slots) {
        try execution.pruneRun(gpa, &lowered, test_mode);
        if (builtin.mode == .debug) try opt.validateModule(gpa, &lowered.module);
        _ = try opt.optimizeModuleWithOptions(gpa, &lowered.module, .{
            .level = if (tier == 1) .release else .dev,
            .hot_cold_layout = true,
            .jobs = shared.jobs,
        });
        if (tier == 1) try execution.pruneRun(gpa, &lowered, test_mode);
        if (builtin.mode == .debug) try opt.validateModule(gpa, &lowered.module);
    }
    const t4 = Io.Clock.Timestamp.now(io, .boot);

    const previous_module = jit.current_module;
    jit.current_module = &lowered.module;
    defer jit.current_module = previous_module;
    if (incremental and !no_cache) {
        const alloc = scratch.allocator();
        const cache_path = inc_path orelse try std.fs.path.join(alloc, &.{ try valid_store.resolveCacheDir(alloc, environ), "inc_exec.bxec" });
        const stats = try wire.runIncrementalTests(stdout, .{
            .gpa = gpa,
            .io = io,
            .module = &lowered.module,
            .tests = lowered.test_fns.items,
            .cache_path = cache_path,
            .jobs = shared.jobs,
            .timeout_ms = timeout_ms,
            .panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
            .ignored = &ignored,
            .emit_lines = !unified,
            .cases_out = if (unified) &view.cases else null,
            .argc = argc,
            .argv_ptr = @intFromPtr(argv.ptr),
            .feature_key = load.featureKey(),
        });
        view.hits = stats.cache_hits;
        view.executed = stats.executed_tests;
        const end = Io.Clock.Timestamp.now(io, .boot);
        if (!unified) try stdout.print("blaze test: cache_hits={d} ran={d}\n", .{ stats.cache_hits, stats.executed_tests });
        if (shared.stats and !unified) try stdout.print("blaze test: lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} incremental_ms={d:.3} total_ms={d:.3} code_words={d} impure_forced={d} suite_ns={d}\n", .{ parse_ms, elapsedMs(t1, t2), elapsedMs(t2, t3), elapsedMs(t3, t4), elapsedMs(t4, end), elapsedMs(t0, end), stats.code_words, stats.impure_forced, stats.elapsed_ns });
        return execution.testReport(io, &view, stdout, false, parse_ms, stats.passed, stats.failed, ignored, stats.code_words, .{ t0, t1, t2, t3, t4, t4, t4, end });
    }
    if (sfi_fast) {
        const id = lowered.main_fn orelse return diagnose("no `fn main` found in {s}", .{path});
        const result = try wire.runSfiFast(gpa, io, stdout, &lowered.module, id, shared.stats and !unified);
        if (unified) try view.run(io, result, null, .{ t0, t1, t2, t3, t4, t4, t4, Io.Clock.Timestamp.now(io, .boot) });
        return result;
    }
    var lazy: jit.Lazy = undefined;
    var engine: demand_jit.LazyJitEngine = undefined;
    var compiled = if (test_mode) try execution.compileTests(gpa, &lowered.module) else if (lazy_slots) aarch64.CompiledModule{} else if (demand) try lazy.prepare(gpa, &lowered.module) else try aarch64.compileModule(gpa, &lowered.module, if (linux_jit) .linux_jit else .native);
    defer if (demand) lazy.deinit();
    if (demand) state.attach(&lazy, &lowered);
    defer compiled.deinit(gpa);
    const t5 = Io.Clock.Timestamp.now(io, .boot);

    if (test_mode) {
        const t6_tests = Io.Clock.Timestamp.now(io, .boot);
        const pool = try execution.startTests(tmp, &compiled, lowered.test_fns.items, .{ .io = io, .jobs = shared.jobs, .timeout_ms = timeout_ms, .argc = argc, .argv_ptr = @intFromPtr(argv.ptr), .climb_progress = climb_progress });
        defer pool.stop();
        var passed: usize = 0;
        var failed: usize = 0;
        for (lowered.test_fns.items, 0..) |entry, index| {
            if (entry.ignored) {
                ignored += 1;
                if (unified) try view.cases.append(gpa, .{ .name = entry.name, .status = .ignored, .duration_ms = 0 }) else try stdout.print("test {s} ... ignored\n", .{entry.name});
                continue;
            }
            const measured = try pool.get(index);
            const outcome = measured.status;
            const ok = outcome == .pass;
            // Climb can hit its crate deadline before the buffered suite report.
            // Publish each completed failure while its test name is available.
            if (!ok and target.json_errors) {
                // A positional writer would overwrite earlier failures on redirection.
                var buffer: [4096]u8 = undefined;
                var stderr: Io.File.Writer = .initStreaming(.stderr(), io, &buffer);
                try typeck.writeJsonDiagnostic(&stderr.interface, .{
                    .kind = if (outcome == .timeout) "TestTimeout" else "TestFailed",
                    .file = path,
                    .fn_name = entry.name,
                    .symbol = entry.name,
                    .message = if (outcome == .timeout) "test exceeded its execution deadline" else "JIT test failed",
                });
                try stderr.interface.flush();
            }
            if (unified) try view.cases.append(gpa, .{ .name = entry.name, .status = outcome, .duration_ms = measured.duration_ms });
            if (outcome == .timeout) {
                failed += 1;
                if (!unified) try stdout.print("test {s} ... TIMEOUT ({d} ms)\n", .{ entry.name, timeout_ms });
                continue;
            }
            if (ok) passed += 1 else failed += 1;
            if (!unified) try stdout.print("test {s} ... {s}\n", .{ entry.name, if (ok) "ok" else "FAILED" });
        }
        return execution.testReport(io, &view, stdout, shared.stats, parse_ms, passed, failed, ignored, compiled.code_words, .{ t0, t1, t2, t3, t4, t5, t6_tests, Io.Clock.Timestamp.now(io, .boot) });
    }

    var loaded: jit.JitArena = undefined;
    const arena = if (lazy_slots) blk: {
        const entry = lowered.main_fn orelse return diagnose("no `fn main` found in {s}", .{path});
        try engine.initCached(gpa, &lowered.module, entry, if (dir) |d| .{ .io = io, .dir = d } else null);
        jit.current_module = &engine.module;
        break :blk &engine.arena;
    } else blk: {
        loaded = if (demand) try lazy.load(gpa, &compiled) else try jit.JitArena.load(gpa, &compiled);
        break :blk &loaded;
    };
    defer if (lazy_slots) engine.deinit() else arena.deinit();
    if (demand) try lazy.promote(lowered.main_fn.?);
    const t6 = Io.Clock.Timestamp.now(io, .boot);

    std.mem.writeInt(u64, arena.globals[0..8], argc, .little);
    std.mem.writeInt(u64, arena.globals[8..16], @intFromPtr(argv.ptr), .little);

    const main_id = lowered.main_fn orelse {
        return diagnose("no `fn main` found in {s}", .{path});
    };

    const main_abi = original_abi.?;
    const expected_params: u8 = if (main_abi.has_sret) 1 else 0;
    if (main_abi.ssa_param_count != expected_params) {
        return diagnose("`fn main` must take 0 parameters", .{});
    }
    var image = images.Image{ .opt_tier = tier, .main = main_id, .compiled = compiled, .size = if (main_abi.has_sret) tctx.layoutOf(main_abi.ret_ty).size else 0, .kind = if (main_abi.has_sret) (if (tctx.types.items(.tag)[main_abi.ret_ty] == .result_ty) .result else .sret) else if (main_abi.ssa_ret_type == .void) .void_ret else .scalar };
    const record = if (probe) |p| try p.record(&ws) else null;
    if (!lazy_slots) if (record) |key| {
        image.summaries = try execution.summarizeImage(tmp, &lowered.module, &compiled);
        try probe.?.c.put(key, try images.encode(tmp, image), true);
    };
    const result = try execution.invoke(tmp, arena, image, if (lazy_slots) &engine else null);
    if (lazy_slots) {
        if (probe) |p| {
            // Once-only calls count as hot across persistent invocations.
            // Leave untaken functions at their resolver stubs.
            for (engine.table.spans, 0..) |span, id| {
                if (span.version == 2) try engine.promoteTier1(@intCast(id));
            }
            if (record) |key| try p.c.put(key, try execution.LazyIndex.save(tmp, &engine, image), true);
        }
        compiled.code_words = @intCast(engine.table.cursor / 4);
        if (shared.stats) {
            const counts = try std.fmt.allocPrint(tmp, "lazy_compiled={d}/{d} tier1_hits={d} promotions={d}", .{ engine.backend.count, engine.table.slots.len, engine.cache_hits, engine.promotions });
            if (unified) view.lazy_stats = counts else try stdout.print("blaze run: {s}\n", .{counts});
        }
    }
    if (demand) compiled.code_words += @intCast((lazy.cursor - compiled.asBytes().len) / 4);
    const t7 = Io.Clock.Timestamp.now(io, .boot);

    if (unified) {
        try view.run(io, result, compiled.code_words, .{ t0, t1, t2, t3, t4, t5, t6, t7 });
    } else if (shared.stats) {
        try stdout.print(
            "blaze run: result={d} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} sysroot_crates={d} code_words={d}\n",
            .{
                result,
                parse_ms,
                elapsedMs(t1, t2),
                elapsedMs(t2, t3),
                elapsedMs(t3, t4),
                elapsedMs(t4, t5),
                elapsedMs(t5, t6),
                elapsedMs(t6, t7),
                elapsedMs(t0, t7),
                ws.sysrootCrateCount(),
                compiled.code_words,
            },
        );
    }

    return @truncate(result);
}

const artifact_cache = @import("../store/artifact_cache.zig");
const images = @import("../store/jit_image.zig");
test "tier0.run lazy restores Tier-1 closure before parsing without sharing the eager key" {
    if (!jit.Lazy.supported_host) return error.SkipZigTest;
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try dir.dir.writeFile(t.io, .{ .sub_path = "main.rs", .data = "fn add(x: i32) -> i32 { x + 5 } fn main() -> i32 { add(2) }" });
    const path = try dir.dir.realPathFileAlloc(t.io, "main.rs", a);
    var out = Io.Writer.Allocating.init(a);
    try t.expectEqual(7, try execute(t.allocator, t.io, .empty, &.{ path, "--release" }, &out.writer, false, dir.dir));
    for (0..2) |i| {
        const before = out.written().len;
        try t.expectEqual(7, try execute(t.allocator, t.io, .empty, &.{ path, "--stats", "--lazy" }, &out.writer, false, dir.dir));
        const stats = out.written()[before..];
        try t.expectEqual(i == 1, std.mem.find(u8, stats, "preparse_hits=1") != null);
        if (i == 1) try t.expect(std.mem.find(u8, stats, "lazy_compiled=0/") != null);
    }
}

test "main.test a rejecting derive cannot pass a test cold or warm" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const io = t.io;
    try tmp.dir.createDirPath(io, "mymac/src");
    try tmp.dir.createDirPath(io, "app/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[workspace]
        \\members = ["mymac", "app"]
        \\resolver = "2"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "mymac/Cargo.toml", .data =
        \\[package]
        \\name = "mymac"
        \\version = "0.1.0"
        \\edition = "2021"
        \\
        \\[lib]
        \\proc-macro = true
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "mymac/src/lib.rs", .data =
        \\use proc_macro::TokenStream;
        \\
        \\#[proc_macro_derive(Boom)]
        \\pub fn boom(_item: TokenStream) -> TokenStream {
        \\    "compile_error!(\"boom\");".parse().unwrap()
        \\}
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "app/Cargo.toml", .data =
        \\[package]
        \\name = "app"
        \\version = "0.1.0"
        \\edition = "2021"
        \\
        \\[dependencies]
        \\mymac = { path = "../mymac" }
    });
    const rejecting =
        \\pub fn ok() -> u32 {
        \\    1
        \\}
        \\
        \\#[cfg(test)]
        \\mod tests {
        \\    use super::ok;
        \\    use mymac::Boom;
        \\
        \\    #[derive(Boom)]
        \\    struct Fail;
        \\
        \\    #[test]
        \\    fn a_test_that_should_not_run() {
        \\        assert_eq!(ok(), 1);
        \\        let _ = Fail;
        \\    }
        \\}
    ;
    const root = try tmp.dir.realPathFileAlloc(io, ".", t.allocator);
    defer t.allocator.free(root);
    const cache = try std.fs.path.join(t.allocator, &.{ root, "tests.bxec" });
    defer t.allocator.free(cache);
    const args = [_]Bytes{ root, "-p", "app", "--lib", "--inc-cache", cache };
    // Warm the verdict cache with the same test before adding a rejecting
    // derive. The executable body itself hasn't changed.
    const valid = try std.mem.replaceOwned(u8, t.allocator, rejecting, "#[derive(Boom)]", "");
    defer t.allocator.free(valid);
    for ([_]Bytes{ rejecting, valid, rejecting, rejecting }, [_]u8{ 1, 0, 1, 1 }) |src, expected| {
        if (expected == 0 and !(builtin.os.tag == .macos and builtin.cpu.arch == .aarch64)) continue;
        try tmp.dir.writeFile(io, .{ .sub_path = "app/src/lib.rs", .data = src });
        var out = Io.Writer.Allocating.init(t.allocator);
        defer out.deinit();
        try t.expectEqual(expected, try execute(t.allocator, io, .empty, &args, &out.writer, true, tmp.dir));
        if (expected != 0) try t.expect(std.mem.find(u8, out.written(), "passed") == null);
    }
}

test "main.run workspace examples with dev dependencies and arguments" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    for ([_]Bytes{ "app/examples/nested", "app/src", "app/custom/a/b/c/d", "util/src", "util/examples" }) |path| try dir.dir.createDirPath(io, path);
    try dir.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[workspace]
        \\members = ["app", "util"]
    });
    try dir.dir.writeFile(io, .{ .sub_path = "app/Cargo.toml", .data =
        \\[package]
        \\name = "app"
        \\[dev-dependencies]
        \\util = { path = "../util" }
        \\[[example]]
        \\name = "custom"
        \\path = "custom/a/b/c/d/demo.rs"
    });
    try dir.dir.writeFile(io, .{ .sub_path = "app/src/lib.rs", .data = "pub fn offset() -> i32 { 2 }" });
    try dir.dir.writeFile(io, .{ .sub_path = "util/Cargo.toml", .data = "[package]\nname = \"util\"\n" });
    try dir.dir.writeFile(io, .{ .sub_path = "util/src/lib.rs", .data = "pub fn answer() -> i32 { 40 }" });
    try dir.dir.writeFile(io, .{ .sub_path = "util/examples/demo.rs", .data = "fn main() -> i32 { 1 }" });
    for ([_]Bytes{ "app/examples/demo.rs", "app/examples/nested/main.rs", "app/custom/a/b/c/d/demo.rs" }) |path| try dir.dir.writeFile(io, .{ .sub_path = path, .data =
        \\fn main() -> i32 {
        \\    let mut args = std::env::args();
        \\    let _prog = args.next();
        \\    if let Some(arg) = args.next() {
        \\        if arg.len() == 5 { return util::answer() + app::offset(); }
        \\    }
        \\    0
        \\}
    });
    const root = try dir.dir.realPathFileAlloc(io, ".", a);
    var out = Io.Writer.Allocating.init(a);
    for ([_][]const Bytes{ &.{ root, "--example", "demo" }, &.{ root, "--example", "missing" }, &.{ root, "--example", "nested", "--bin", "app" }, &.{ root, "--bin", "app", "--example", "nested" } }) |args|
        try t.expectError(error.Diagnosed, execute(t.allocator, io, .empty, args, &out.writer, false, null));
    try @import("../e2e_tests.zig").requireArmJit();
    for ([_]Bytes{ "demo", "nested", "custom" }) |name|
        try t.expectEqual(42, try execute(t.allocator, io, .empty, &.{ root, "-p", "app", "--example", name, "--", "hello" }, &out.writer, false, null));
}

test "main.run feature flags separate warm run images and reach build and test" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try dir.dir.createDirPath(t.io, "src");
    try dir.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "featprobe"
        \\version = "0.1.0"
        \\[features]
        \\default = ["base"]
        \\base = []
        \\pg = []
        \\extra = ["pg"]
    });
    try dir.dir.writeFile(t.io, .{ .sub_path = "src/main.rs", .data =
        \\#[cfg(feature = "base")]
        \\fn main() -> i32 { 7 }
        \\#[cfg(not(feature = "base"))]
        \\fn main() -> i32 { 8 }
        \\#[cfg(feature = "pg")]
        \\pub fn bad() -> u32 { "not a number" }
    });
    const root = try dir.dir.realPathFileAlloc(t.io, ".", a);
    var out = Io.Writer.Allocating.init(a);
    var init: std.process.Init = undefined;
    init.gpa = t.allocator;
    init.io = t.io;
    init.minimal.environ = .empty;
    const build = @import("build_cmd.zig").cmdBuild;
    try t.expectEqual(1, try build(init, &.{ root, "--json-errors", "--features=base,extra" }, &out.writer));
    try t.expectEqual(1, try execute(t.allocator, t.io, .empty, &.{ root, "--features", "pg", "--list" }, &out.writer, true, null));
    try @import("../e2e_tests.zig").requireArmJit();
    for (0..2) |_| {
        try t.expectEqual(7, try execute(t.allocator, t.io, .empty, &.{root}, &out.writer, false, dir.dir));
        try t.expectEqual(8, try execute(t.allocator, t.io, .empty, &.{ root, "--no-default-features" }, &out.writer, false, dir.dir));
        try t.expectEqual(1, try execute(t.allocator, t.io, .empty, &.{ root, "--all-features" }, &out.writer, false, dir.dir));
    }
}

// Child exec and std::env::var_os read envp immediately after the argv terminator.
fn guestArgs(tmp: Allocator, path: Bytes, guest: []const Bytes, environ: std.process.Environ, env: ?*const std.process.Environ.Map) ![]?[*:0]const u8 {
    const env_slice = if (env) |map|
        (try map.createPosixBlock(tmp, .{})).slice
    else if (builtin.os.tag == .windows) blk: {
        const map = try environ.createMap(tmp);
        break :blk (try map.createPosixBlock(tmp, .{})).slice;
    } else environ.block.slice;
    const argc = guest.len + 1;
    const argv = try tmp.alloc(?[*:0]const u8, argc + 1 + env_slice.len + 1);
    argv[0] = (try tmp.dupeSentinel(u8, path, 0)).ptr;
    for (guest, 1..) |arg, index| argv[index] = (try tmp.dupeSentinel(u8, arg, 0)).ptr;
    argv[argc] = null;
    @memcpy(argv[argc + 1 ..][0..env_slice.len], env_slice);
    argv[argc + 1 + env_slice.len] = null;
    return argv;
}
