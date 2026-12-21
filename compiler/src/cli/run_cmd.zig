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
const ssa = @import("../ir/ssa/mod.zig");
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
const tryJobs = @import("target.zig").tryJobs;
const parseDepSpec = @import("target.zig").parseDepSpec;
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

// The shared driver parallelizes fail-fast waves only. On a body error,
// replay the selected roots for diagnostics, stopping as soon as the
// requested budget is full. Never codegen a partially recovered module.
fn lowerTests(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tc: *typeck.TypeContext, opts: lower.LowerOptions) !lower.LoweredModule {
    if (opts.collect_errors <= 1) return lower.lowerWorkspace(gpa, ws, res, tc, opts);
    var fast = opts;
    fast.collect_errors = 1;
    fast.json_errors = false;
    fast.print_error = false;
    const failure = if (lower.lowerWorkspace(gpa, ws, res, tc, fast)) |module| return module else |err| err;
    if (failure == error.OutOfMemory) return failure;

    // Replay through the same driver so local impls and test roots agree.
    var recovered = try lower.lowerWorkspace(gpa, ws, res, tc, opts);
    if (recovered.diagnostics.items.len != 0) return recovered;
    recovered.deinit(gpa);
    return failure;
}

fn pruneRun(gpa: Allocator, lowered: *lower.LoweredModule, tests: bool) !void {
    var main_root: [1]ssa.FnId = undefined;
    const roots = if (tests) try gpa.alloc(ssa.FnId, lowered.test_fns.items.len) else main_root[0..];
    defer if (tests) gpa.free(roots);
    if (tests) {
        for (lowered.test_fns.items, roots) |entry, *id| id.* = entry.fn_id;
    } else {
        main_root[0] = lowered.main_fn orelse return;
    }
    if (roots.len == 0) return;
    const remap = try opt.pruneUnreachableFunctions(gpa, &lowered.module, roots);
    defer gpa.free(remap);
    if (tests) {
        for (lowered.test_fns.items) |*entry| entry.fn_id = remap[entry.fn_id];
    } else {
        lowered.main_fn = remap[main_root[0]];
    }
}

pub fn cmdRun(init: std.process.Init, args: []const []const u8, stdout: anytype, test_mode: bool) !u8 {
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
    var harness = false;
    var selection: enum { normal, ignored, all } = .normal;
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var guest: []const []const u8 = &.{};
    var target: Target = .{};
    var jobs: u32 = 0;
    var show_stats = false;
    var lazy_slots = false;
    var release_mode = false;
    var incremental = false;
    var no_cache = false;
    var inc_path: ?Bytes = null;
    var sfi_fast = false;
    var climb_progress = false;
    var timeout_ms: u32 = 5000;
    var include_tests = test_mode;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);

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
        if (try target.option(args, &i)) continue;
        if (try tryJobs(args, &i, &jobs)) continue;

        if (std.mem.eql(u8, arg, "--stats")) {
            show_stats = true;
        } else if (eq(arg, "--release")) {
            release_mode = true;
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
        } else if (test_mode and std.mem.eql(u8, arg, "--filter") and i + 1 < args.len) {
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
    const input = try Input.select(target, scratch.allocator(), io, environ, !test_mode);
    const path = input.path;
    // Listing and running must select the same package features. Binary
    // discovery stays deferred until after listing and filtering.
    var test_env: TestEnv = if (test_mode and input.id == null) try TestEnv.init(gpa, io, path, environ, false) else .{ .environ = environ, .io = io };
    defer test_env.deinit(gpa);

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    // Mirror the Darwin entry point's argc/argv/envp globals for std::env::args and std::env::var_os.
    const tmp = scratch.allocator();
    const original_env: []const ?[*:0]const u8 = if (@hasField(@TypeOf(environ.block), "slice"))
        environ.block.slice
    else
        &.{};
    const env_slice = try test_env.merged(tmp, original_env);
    const argc = guest.len + 1;
    // Child exec and std::env::var_os read envp immediately after the argv terminator.
    const argv = try tmp.alloc(?[*:0]const u8, argc + 1 + env_slice.len + 1);
    argv[0] = (try tmp.dupeSentinel(u8, path, 0)).ptr;
    for (guest, 1..) |arg, index| argv[index] = (try tmp.dupeSentinel(u8, arg, 0)).ptr;
    argv[argc] = null;
    @memcpy(argv[argc + 1 ..][0..env_slice.len], env_slice);
    argv[argc + 1 + env_slice.len] = null;

    const trace_exit = if (@import("builtin").os.tag != .windows and !sfi_fast) if (std.c.getenv("BLAZE_BACKTRACE")) |v| std.mem.eql(u8, std.mem.span(v), "1") else false else false;
    if (lazy_slots and !jit.Lazy.supported_host) return diagnose("--lazy requires Apple Silicon macOS", .{});
    if (lazy_slots and (release_mode or sfi_fast)) return diagnose("--lazy conflicts with --release and --sfi-fast", .{});
    const unified = common.cfg.unified() and (test_mode or show_stats or common.cfg.explicit_format != null or common.cfg.report_html != null);
    const load: workspace.LoadOptions = .{
        .deps = deps.items,
        .jobs = jobs,
        .compute_content_hashes = false,
        .include_tests = include_tests,
        .environ = environ,
        .resolve_cargo_lock = true,
    };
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
    const tier: u8 = @intFromBool(test_mode or release_mode or lazy_slots);
    const probe = if (dir) |d| try artifact_cache.Probe.init(
        .{ .a = gpa, .io = io, .dir = d },
        tmp,
        path,
        "jit",
        try std.fmt.allocPrint(tmp, "BZJIT02/{s}/{d}/{s}", .{ images.target_tag, tier, if (lazy_slots) "lazy" else "module" }),
        load,
    ) else null;
    if (probe) |p| if (try p.lookup()) |key| if (try p.fetch(key)) |found| hit_block: {
        var hit = found;
        defer hit.deinit();
        const t5 = Io.Clock.Timestamp.now(io, .boot);
        var warm: demand_jit.LazyJitEngine = undefined;
        const image = if (lazy_slots) try LazyIndex.load(tmp, .{ .dir = p.c.dir, .io = io }, hit.bytes, &warm) orelse break :hit_block else try images.decode(tmp, hit.bytes);
        defer if (lazy_slots) warm.deinit();
        if (image.opt_tier != tier or !eq(image.target_tag, images.target_tag)) return error.WrongJitImage;
        var loaded_hit: jit.JitArena = undefined;
        const arena = if (lazy_slots) &warm.arena else blk: {
            loaded_hit = try jit.JitArena.load(gpa, &image.compiled);
            break :blk &loaded_hit;
        };
        defer if (!lazy_slots) arena.deinit();
        std.mem.writeInt(u64, arena.globals[0..8], argc, .little);
        std.mem.writeInt(u64, arena.globals[8..16], @intFromPtr(argv.ptr), .little);
        const t6 = Io.Clock.Timestamp.now(io, .boot);
        const result = try invoke(tmp, arena, image, if (lazy_slots) &warm else null);
        const end = Io.Clock.Timestamp.now(io, .boot);
        const counts = if (lazy_slots and show_stats) try std.fmt.allocPrint(tmp, "lazy_compiled=0/{d} tier1_hits={d} promotions=0", .{ warm.table.slots.len, warm.cache_hits }) else null;
        if (unified) {
            const report_view = ExecutionReport{ .lazy_stats = counts, .a = tmp, .subject = path, .files = 0, .parse_ms = 0, .incremental = false, .quiet = input.quiet };
            try report_view.run(io, result, image.compiled.code_words, .{ t0, t0, t0, t0, t0, t5, t6, end });
        } else if (show_stats) try stdout.print("blaze run: result={d} preparse_hits=1 lex_parse_ms=0.000 sema_ms=0.000 lower_ms=0.000 opt_ms=0.000 codegen_ms=0.000 jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} code_words={d}\n", .{ result, elapsedMs(t5, t6), elapsedMs(t6, end), elapsedMs(t0, end), image.compiled.code_words });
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
    var view = ExecutionReport{ .a = scratch.allocator(), .subject = path, .files = ws.files.len, .parse_ms = parse_ms, .incremental = incremental and !no_cache, .quiet = input.quiet };
    defer view.cases.deinit(gpa);
    if (!list and !input.quiet and input.id == null and (show_stats or common.cfg.format == .tty or common.cfg.explicit_format != null or (test_mode and unified))) {
        const h = try input.hint(view.a, ws.files.len, parse_ms);
        if (unified) view.hint = h else try legacyHint(io, h);
    }

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    try @import("../sema/check/run.zig").check(gpa, &ws, &res, &tctx);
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
            return testReport(io, &view, stdout, show_stats, parse_ms, 0, 0, 0, 0, .{ t0, t1, t2, end, end, end, end, end });
        }
        try test_env.discover(gpa, &ws, &res, deps.items, release_mode);
    }
    const opts: lower.LowerOptions = .{
        .jobs = jobs,
        .mode = .native,
        .emit_macho_entry = false,
        .test_mode = test_mode,
        .test_filter = null,
        .test_panic_addr = if (test_mode) @intFromPtr(&jit.blazeTestPanicUnwind) else if (trace_exit) @intFromPtr(&jit.traceExit) else 0,
        .print_error = !target.reporting() and !unified,
        .collect_errors = target.collect_errors,
        .json_errors = target.json_errors,
    };
    const demand = !lazy_slots and probe == null and jit.Lazy.supported_host and !trace_exit and !release_mode and !test_mode and !sfi_fast;
    var state: demand_jit.Demand = .{ .ws = &ws, .res = res, .tc = &tctx, .opts = opts };
    defer state.deinit(gpa);
    var lowered = (if (demand) state.start(gpa) else if (test_mode) lowerTests(gpa, &ws, &res, &tctx, opts) else lower.lowerWorkspace(gpa, &ws, &res, &tctx, opts)) catch |err| {
        if (err == error.NoMain) return diagnose("no `fn main` found in {s}", .{path});
        if (target.json_errors and err != error.OutOfMemory) return 1;
        return err;
    };
    defer lowered.deinit(gpa);
    if (lowered.diagnostics.items.len != 0) {
        if (test_mode and show_stats and !target.json_errors and !unified) {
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
            return testReport(io, &view, stdout, show_stats, parse_ms, 0, 0, ignored, 0, .{ t0, t1, t2, t3, t3, t3, t3, end });
        }
    }
    // The ABI table is keyed by the original function IDs.
    const original_abi = if (!test_mode and lowered.main_fn != null) lowered.fn_abis.items[lowered.main_fn.?] else null;
    if (!demand and !lazy_slots) {
        try pruneRun(gpa, &lowered, test_mode);
        if (builtin.mode == .debug) try opt.validateModule(gpa, &lowered.module);
        _ = try opt.optimizeModuleWithOptions(gpa, &lowered.module, .{
            .level = if (tier == 1) .release else .dev,
            .hot_cold_layout = true,
            .jobs = jobs,
        });
        if (tier == 1) try pruneRun(gpa, &lowered, test_mode);
        if (builtin.mode == .debug) try opt.validateModule(gpa, &lowered.module);
    }
    const t4 = Io.Clock.Timestamp.now(io, .boot);

    const previous_module = jit.current_module;
    jit.current_module = &lowered.module;
    defer jit.current_module = previous_module;
    if (incremental and !no_cache) {
        const alloc = scratch.allocator();
        const cache_path = inc_path orelse try std.fs.path.join(alloc, &.{ try valid_store.resolveCacheDir(alloc, environ), "inc_exec.bxec" });
        const stats = try wire.runIncrementalTestsWithCases(gpa, io, stdout, &lowered.module, lowered.test_fns.items, cache_path, timeout_ms, @intFromPtr(&jit.blazeTestPanicUnwind), &ignored, !unified, if (unified) &view.cases else null, argc, @intFromPtr(argv.ptr));
        view.hits = stats.cache_hits;
        view.executed = stats.executed_tests;
        const end = Io.Clock.Timestamp.now(io, .boot);
        if (!unified) try stdout.print("blaze test: cache_hits={d} ran={d}\n", .{ stats.cache_hits, stats.executed_tests });
        if (show_stats and !unified) try stdout.print("blaze test: lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} incremental_ms={d:.3} total_ms={d:.3} code_words={d} impure_forced={d} suite_ns={d}\n", .{ parse_ms, elapsedMs(t1, t2), elapsedMs(t2, t3), elapsedMs(t3, t4), elapsedMs(t4, end), elapsedMs(t0, end), stats.code_words, stats.impure_forced, stats.elapsed_ns });
        return testReport(io, &view, stdout, false, parse_ms, stats.passed, stats.failed, ignored, stats.code_words, .{ t0, t1, t2, t3, t4, t4, t4, end });
    }
    if (sfi_fast) {
        const id = lowered.main_fn orelse return diagnose("no `fn main` found in {s}", .{path});
        const result = try wire.runSfiFast(gpa, io, stdout, &lowered.module, id, show_stats and !unified);
        if (unified) try view.run(io, result, null, .{ t0, t1, t2, t3, t4, t4, t4, Io.Clock.Timestamp.now(io, .boot) });
        return result;
    }
    var lazy: jit.Lazy = undefined;
    var engine: demand_jit.LazyJitEngine = undefined;
    var compiled = if (lazy_slots) aarch64.CompiledModule{} else if (demand) try lazy.prepare(gpa, &lowered.module) else try aarch64.compileModule(gpa, &lowered.module, .native);
    defer if (demand) lazy.deinit();
    if (demand) state.attach(&lazy, &lowered);
    defer compiled.deinit(gpa);
    const t5 = Io.Clock.Timestamp.now(io, .boot);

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

    if (test_mode) {
        var passed: usize = 0;
        var failed: usize = 0;
        for (lowered.test_fns.items) |entry| {
            if (entry.ignored) {
                ignored += 1;
                if (unified) try view.cases.append(gpa, .{ .name = entry.name, .status = .ignored, .duration_ms = 0 }) else try stdout.print("test {s} ... ignored\n", .{entry.name});
                continue;
            }
            if (climb_progress) try Io.File.stderr().writeStreamingAll(io, @import("../climb/mod.zig").test_start);
            const start = Io.Clock.Timestamp.now(io, .boot);
            const outcome = try runTest(arena, entry, timeout_ms);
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
            if (unified) try view.cases.append(gpa, .{ .name = entry.name, .status = outcome, .duration_ms = elapsedMs(start, Io.Clock.Timestamp.now(io, .boot)) });
            if (outcome == .timeout) {
                failed += 1;
                if (!unified) try stdout.print("test {s} ... TIMEOUT ({d} ms)\n", .{ entry.name, timeout_ms });
                continue;
            }
            if (ok) passed += 1 else failed += 1;
            if (!unified) try stdout.print("test {s} ... {s}\n", .{ entry.name, if (ok) "ok" else "FAILED" });
        }
        return testReport(io, &view, stdout, show_stats, parse_ms, passed, failed, ignored, compiled.code_words, .{ t0, t1, t2, t3, t4, t5, t6, Io.Clock.Timestamp.now(io, .boot) });
    }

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
        image.summaries = try summarizeImage(tmp, &lowered.module, &compiled);
        try probe.?.c.put(key, try images.encode(tmp, image), true);
    };
    const result = try invoke(tmp, arena, image, if (lazy_slots) &engine else null);
    if (lazy_slots) {
        if (probe) |p| {
            // Once-only calls count as hot across persistent invocations.
            // Leave untaken functions at their resolver stubs.
            for (engine.table.spans, 0..) |span, id| {
                if (span.version == 2) try engine.promoteTier1(@intCast(id));
            }
            if (record) |key| try p.c.put(key, try LazyIndex.save(tmp, &engine, image), true);
        }
        compiled.code_words = @intCast(engine.table.cursor / 4);
        if (show_stats) {
            const counts = try std.fmt.allocPrint(tmp, "lazy_compiled={d}/{d} tier1_hits={d} promotions={d}", .{ engine.backend.count, engine.table.slots.len, engine.cache_hits, engine.promotions });
            if (unified) view.lazy_stats = counts else try stdout.print("blaze run: {s}\n", .{counts});
        }
    }
    if (demand) compiled.code_words += @intCast((lazy.cursor - compiled.asBytes().len) / 4);
    const t7 = Io.Clock.Timestamp.now(io, .boot);

    if (unified) {
        try view.run(io, result, compiled.code_words, .{ t0, t1, t2, t3, t4, t5, t6, t7 });
    } else if (show_stats) {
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

fn testReport(io: Io, view: *ExecutionReport, stdout: anytype, show_stats: bool, parse_ms: f64, passed: usize, failed: usize, ignored: usize, code_words: usize, t: [8]Io.Clock.Timestamp) !u8 {
    const total = elapsedMs(t[0], t[7]);
    if (!view.incremental and !view.quiet and total > 50.0) {
        view.extra_hint = .{
            .text = try std.fmt.allocPrint(view.a, "Save ~{d:.0} ms/run {s} run `blaze explain inc-test` or add `--inc`", .{ total, if (common.cfg.format == .plain) "--" else "—" }),
            .command = "blaze explain inc-test",
        };
    }
    if (common.cfg.unified()) {
        var timeouts: u32 = 0;
        for (view.cases.items) |case| {
            if (case.status == .timeout) timeouts += 1;
        }
        try view.emit(io, report.testReport(view.subject, .{ .passed = @intCast(passed), .failed = @intCast(failed - timeouts), .ignored = @intCast(ignored), .timed_out = timeouts, .total_ms = total, .cases = view.cases.items }), code_words, t);
        return if (failed == 0) 0 else 1;
    }
    if (show_stats) if (view.extra_hint) |h| try legacyHint(io, h);
    try stdout.print("test result: {s}. {d} passed; {d} failed", .{ if (failed == 0) "ok" else "FAILED", passed, failed });
    if (ignored != 0) try stdout.print("; {d} ignored", .{ignored});
    try stdout.print(" ({d:.2} ms)\n", .{total});
    if (show_stats) try stdout.print("blaze test: lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} code_words={d}\n", .{ parse_ms, elapsedMs(t[1], t[2]), elapsedMs(t[2], t[3]), elapsedMs(t[3], t[4]), elapsedMs(t[4], t[5]), elapsedMs(t[5], t[6]), elapsedMs(t[6], t[7]), total, code_words });
    return if (failed == 0) 0 else 1;
}

const ExecutionReport = struct {
    a: Allocator,
    subject: Bytes,
    files: usize,
    parse_ms: f64,
    incremental: bool,
    quiet: bool = false,
    hits: usize = 0,
    executed: usize = 0,
    lazy_stats: ?Bytes = null,
    cases: std.ArrayList(report.TestCase) = .empty,
    hint: ?report.Hint = null,
    extra_hint: ?report.Hint = null,

    fn run(self: *const ExecutionReport, io: Io, result: u64, words: ?usize, t: [8]Io.Clock.Timestamp) !void {
        try self.emit(io, .{ .header = .{ .command = "run", .subject = self.subject, .summary = if (self.lazy_stats) |stats| try std.fmt.allocPrint(self.a, "Program returned {d} {s}", .{ result, stats }) else try std.fmt.allocPrint(self.a, "Program returned {d}", .{result}), .status = if (@as(u8, @truncate(result)) == 0) .ok else .err, .total_ms = elapsedMs(t[0], t[7]) } }, words, t);
    }

    fn emit(self: *const ExecutionReport, io: Io, base: report.Report, words: ?usize, t: [8]Io.Clock.Timestamp) !void {
        var rep = base;
        const phases = [_]report.PhaseBar{
            .{ .name = "lex", .kind = .lex, .duration_ms = self.parse_ms },
            .{ .name = "sema", .kind = .sema, .duration_ms = elapsedMs(t[1], t[2]) },
            .{ .name = "lower", .kind = .lower, .duration_ms = elapsedMs(t[2], t[3]) },
            .{ .name = "opt", .kind = .opt, .duration_ms = elapsedMs(t[3], t[4]) },
            .{ .name = if (self.incremental) "inc" else "cg", .kind = if (self.incremental) .cache else .codegen, .duration_ms = elapsedMs(t[4], if (self.incremental) t[7] else t[5]) },
            .{ .name = "jit", .kind = .jit, .duration_ms = elapsedMs(t[5], t[6]) },
            .{ .name = "exec", .kind = .exec, .duration_ms = elapsedMs(t[6], t[7]) },
        };
        rep.phases = if (self.incremental) phases[0..5] else &phases;
        var metrics: [4]report.MetricChip = undefined;
        var count: usize = 0;
        metrics[count] = .{ .label = "Files", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.files}) };
        count += 1;
        if (words) |n| {
            metrics[count] = .{ .label = "Code Words", .value = try std.fmt.allocPrint(self.a, "{d}", .{n}) };
            count += 1;
        }
        if (self.incremental) {
            metrics[count] = .{ .label = "Cache Hits", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.hits}), .tone = .ok };
            count += 1;
            metrics[count] = .{ .label = "Executed", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.executed}) };
            count += 1;
        }
        rep.metrics = metrics[0..count];
        var hints: [2]report.Hint = undefined;
        var hint_count: usize = 0;
        if (self.hint) |h| {
            hints[hint_count] = h;
            hint_count += 1;
        }
        if (self.extra_hint) |h| {
            hints[hint_count] = h;
            hint_count += 1;
        }
        rep.hints = hints[0..hint_count];
        try emitReport(io, rep);
    }
};

const artifact_cache = @import("../store/artifact_cache.zig");
const images = @import("../store/jit_image.zig");
const summary = @import("../store/fn_summary.zig");

/// The source inventory points to function keys and immutable data only.
/// Never persist process-local stubs, a patched BL, or an arena address.
const LazyIndex = struct {
    main: u32,
    kind: @FieldType(images.Image, "kind"),
    size: usize,
    keys: []const ?[32]u8,
    vtables: []const ssa.VtableEntry,
    symbols: []const Bytes,

    fn save(a: Allocator, engine: *demand_jit.LazyJitEngine, image: images.Image) !Bytes {
        const keys = try a.alloc(?[32]u8, engine.table.spans.len);
        for (engine.table.spans, keys, 0..) |span, *key, id| key.* = if (span.version == 3) try engine.compiledKey(a, @intCast(id)) else null;
        const m = &engine.module;
        const index = LazyIndex{ .main = image.main, .kind = image.kind, .size = image.size, .keys = keys, .vtables = m.vtable_entries.items, .symbols = m.extern_syms.items };
        const metadata = try std.json.Stringify.valueAlloc(a, index, .{ .emit_strings_as_arrays = true });
        return std.mem.concat(a, u8, &.{ metadata, "\n", m.rodata.items });
    }

    fn load(a: Allocator, store: images.Store, bytes: Bytes, engine: *demand_jit.LazyJitEngine) !?images.Image {
        const split = std.mem.indexOfScalar(u8, bytes, '\n') orelse return error.Corrupt;
        const index = try std.json.parseFromSliceLeaky(LazyIndex, a, bytes[0..split], .{});
        if (index.main >= index.keys.len or index.keys.len > 65536) return error.Corrupt;
        if (index.keys[index.main] == null) return null;
        // An unseen branch can run with new arguments. Require the whole
        // possible call graph before skipping the frontend.
        const entries = try a.alloc(?images.FnEntry, index.keys.len);
        var words: u32 = 0;
        for (index.keys, entries) |key, *entry| {
            entry.* = null;
            const id = key orelse continue;
            const fn_entry = try store.loadFn(a, id) orelse return null;
            for (fn_entry.calls) |c| if (c.callee >= index.keys.len or index.keys[c.callee] == null) return null;
            for (fn_entry.pointers) |p| if (p.target_fn >= index.keys.len or index.keys[p.target_fn] == null) return null;
            for (fn_entry.constants) |p| if (p.rodata_offset > bytes.len - split - 1) return error.Corrupt;
            words = try std.math.add(u32, words, @intCast(fn_entry.words.len));
            entry.* = fn_entry;
        }
        var module: ssa.Module = .{};
        try module.functions.resize(a, entries.len);
        @memset(module.functions.items, .{ .name = "cached" });
        try module.rodata.appendSlice(a, bytes[split + 1 ..]);
        for (index.vtables) |v| {
            if (v.callee >= entries.len or entries[v.callee] == null) return null;
            if (@as(usize, v.rodata_offset) + 4 > module.rodata.items.len) return error.Corrupt;
            try module.vtable_entries.append(a, v);
        }
        for (index.symbols) |sym| _ = try module.internExternSym(a, sym);
        try engine.initWarm(a, &module, index.main, store, entries);
        return .{ .main = index.main, .size = index.size, .kind = index.kind, .compiled = .{ .code_words = words }, .opt_tier = 1 };
    }
};

fn summarizeImage(a: Allocator, module: *const ssa.Module, compiled: *const aarch64.CompiledModule) ![]const summary.FnSummary {
    const offsets = compiled.fn_byte_offsets.items;
    const summaries = try a.alloc(summary.FnSummary, offsets.len);
    for (module.functions.items, offsets, summaries, 0..) |*f, offset, *record, i| {
        const end = if (i + 1 < offsets.len) offsets[i + 1] / 4 else compiled.code_words;
        record.* = summary.summarize(module, f, compiled.words.items[offset / 4 .. end]);
    }
    return summaries;
}

fn invoke(a: Allocator, arena: *jit.JitArena, image: images.Image, engine: ?*const demand_jit.LazyJitEngine) !u64 {
    var guard = arena.installCrashBacktrace();
    defer guard.deinit();
    switch (image.kind) {
        .scalar => return if (engine) |e| e.call(0) else arena.call0(image.main),
        .void_ret => {
            const f = try arena.getFn(*const fn () callconv(.c) void, image.main);
            f();
            return 0;
        },
        .result, .sret => {
            const buf = try a.alloc(u8, @max(image.size, 8));
            const f = try arena.getFn(*const fn (*anyopaque) callconv(.c) void, image.main);
            f(buf.ptr);
            return @intFromBool(image.kind == .result and std.mem.readInt(u64, buf[0..8], .little) != 0);
        },
    }
}

const TestExit = enum(u8) { invocation_failed = 101, timeout, pass, fail };

// A native fault must not take down the harness or count as an expected
// panic. The child inherits the compiled image, argv and descriptors. Its
// timer can only interrupt the JIT thread, never a parked compiler worker.
fn runTest(arena: *const jit.JitArena, entry: lower.LoweredTest, timeout_ms: u32) !report.TestStatus {
    if (comptime builtin.cpu.arch != .aarch64 or (!builtin.os.tag.isDarwin() and builtin.os.tag != .linux))
        return error.UnsupportedPlatform;
    const pid = std.c.fork();
    if (pid < 0) return error.ForkFailed;
    if (pid == 0) {
        const outcome = arena.callTestWithTimeout(entry.fn_id, timeout_ms) catch std.c._exit(@backingInt(TestExit.invocation_failed));
        if (outcome == .timed_out) std.c._exit(@backingInt(TestExit.timeout));
        const ok = if (entry.should_panic) outcome == .panicked else outcome == .passed;
        std.c._exit(@backingInt(if (ok) TestExit.pass else TestExit.fail));
    }
    var status: c_int = 0;
    while (std.c.waitpid(pid, &status, 0) < 0) {
        if (std.c.errno(-1) != .INTR) return error.WaitFailed;
    }
    if (status & 0x7f != 0) return .fail;
    return switch (status >> 8) {
        @backingInt(TestExit.invocation_failed) => error.TestInvocationFailed,
        @backingInt(TestExit.timeout) => .timeout,
        @backingInt(TestExit.pass) => .pass,
        else => .fail,
    };
}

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
