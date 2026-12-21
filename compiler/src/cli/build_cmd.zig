const build_output = @import("build_output.zig");
const artifact_cache = @import("../store/artifact_cache.zig");
const wire = @import("accel_wire.zig");
const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const verify_bundle = @import("../ir/verify_bundle.zig");
const verify_packet = @import("../ir/verify_packet.zig");
const valid_store = @import("../valid_store.zig");
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const macho = @import("../codegen/macho.zig");
const x86_64 = @import("../codegen/x86_64.zig");
const report = @import("../report/mod.zig");
const common = @import("common.zig");
const manifest = @import("../front/manifest.zig");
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
const frontendFailed = @import("check_cmd.zig").frontendFailed;
const checkDiagnostics = @import("check_cmd.zig").checkDiagnostics;

fn pruneBuild(gpa: Allocator, lowered: *lower.LoweredModule, exports: *std.ArrayList(ssa.FnId), packet: ?*ssa.FnId, pending: ?[]bool, origins: ?[]u32) !void {
    const n = exports.items.len;
    defer exports.shrinkRetainingCapacity(n);
    try exports.ensureUnusedCapacity(gpa, 3);
    for ([_]?ssa.FnId{ lowered.entry_fn, lowered.main_fn, if (packet) |id| id.* else null }) |root| {
        if (root) |id| {
            exports.appendAssumeCapacity(id);
        }
    }
    if (exports.items.len == 0) return;
    const remap = try opt.pruneUnreachableFunctions(gpa, &lowered.module, exports.items);
    defer gpa.free(remap);
    for (exports.items[0..n]) |*id| id.* = remap[id.*];
    // Stable compaction moves IDs only toward the front, including new clones.
    if (origins) |ids| for (remap, 0..) |id, old| {
        if (id != ssa.NONE and id < ids.len) ids[id] = if (old < ids.len) ids[old] else ssa.NONE;
    };
    if (pending) |dirty| for (remap, 0..) |id, old| {
        if (id != ssa.NONE) dirty[id] = dirty[old];
    };
    if (lowered.entry_fn) |id| lowered.entry_fn = remap[id];
    if (lowered.main_fn) |id| lowered.main_fn = remap[id];
    if (packet) |id| id.* = remap[id.*];
}

const BuildTarget = @import("target.zig").BuildTarget;

pub fn emitCertificate(init: std.process.Init, stdout: anytype, path: Bytes, source: Bytes, fn_name: Bytes, target: ?Bytes, bundle_path: Bytes, guest_path: ?Bytes) !u8 {
    const arch = BuildTarget.parse(target orelse "aarch64") orelse return diagnose("unknown target '{s}'", .{target.?});
    const a = init.arena.allocator();
    const unit = try @import("../lang/contracts.zig").lower(a, source);
    // Lowering retains parameterized library functions only as explicit
    // exports. Mark this root in the in-memory source, preserving its body.
    const lang = @import("../lang/mod.zig");
    const ts = try lang.tokenize(a, unit.source);
    var i: usize = 0;
    const rooted = while (i < ts.len) : (i += 1) {
        if (ts[i].is("{") or ts[i].is("[") or ts[i].is("(")) {
            i = try lang.match(ts, i);
            continue;
        }
        if (!ts[i].is("fn") or i + 1 == ts.len or !ts[i + 1].is(fn_name)) continue;
        if (eq(fn_name, "main")) break unit.source;
        const modifier: Bytes = if (i > 0 and ts[i - 1].is("pub")) "extern \"C\" " else "pub extern \"C\" ";
        break try std.mem.concat(a, u8, &.{ unit.source[0..ts[i].start], modifier, unit.source[ts[i].start..] });
    } else return error.MissingCertificateFunction;
    return emitBuild(init.gpa, init.io, stdout, .{
        .target = .{ .positional = path },
        .build_target = if (arch == .x86_64_sfi) .x86_64_linux else arch,
        .out = guest_path,
        .bundle = bundle_path,
        .native_bundle = true,
        .cert_source = rooted,
        .stats = false,
        .load = .{ .environ = init.minimal.environ, .compute_content_hashes = false },
    });
}

pub fn cmdBuild(init: std.process.Init, args: []const []const u8, stdout: anytype) !u8 {
    const gpa = init.gpa;
    const io = init.io;
    var patches = try @import("check_cmd.zig").PatchOptions.init(init.minimal.environ);
    var shared: CommandOptions = .{ .command = .build };
    defer shared.deinit(gpa);
    const options = try @import("target.zig").parseBuild(init, args, &shared, &patches);
    return emitBuild(gpa, io, stdout, options) catch |err| {
        if (err != error.FileNotFound) return err;
        for ([_]?Bytes{ options.out, options.packet, options.bundle, common.cfg.report_html }) |candidate| {
            const dest = candidate orelse continue;
            const parent = std.fs.path.dirname(dest) orelse continue;
            Io.Dir.cwd().access(io, parent, .{}) catch |cause| {
                common.cfg.report_html = null;
                return diagnose("cannot access output directory '{s}' for '{s}' ({t})", .{ parent, dest, cause });
            };
        }
        return err;
    };
}

pub const BuildOptions = struct {
    patch_policy: manifest.patches.PatchPolicy = .{},
    cache_dir: ?Io.Dir = null,
    cache_stats: ?*artifact_cache.Stats = null,
    verify: bool = false,
    ix_bin: ?Bytes = null,
    super_path: ?Bytes = null,
    silent: bool = false,
    release: bool = false,
    build_target: BuildTarget = .aarch64_macos,
    target: Target,
    out: ?Bytes,
    packet: ?Bytes = null,
    bundle: ?Bytes = null,
    native_bundle: bool = false,
    cert_source: ?Bytes = null,
    function_map: bool = false,
    dsym: bool = false,
    sfi: bool = false,
    bti: bool = false,
    stats: bool,
    load: workspace.LoadOptions = .{},
    exporting: bool = false,
};

pub fn absolute(tmp: Allocator, io: Io, path: Bytes) !Bytes {
    if (path.len == 0) return diagnose("empty output path", .{});
    if (std.fs.path.isAbsolute(path)) return path;
    return std.fs.path.join(tmp, &.{ try std.process.currentPathAlloc(io, tmp), path });
}

const bzfn = @import("../store/dep_fn_cache.zig");

fn matchLeaves(cache: *bzfn.Build, ws: *const workspace.Workspace, lowered: *const lower.LoweredModule, origins: []const u32, jobs: u32) !void {
    cache.lookup = .batched;
    try @import("../sema/lower/core/driver/mod.zig").matchRegistryLeaves(cache, ws, lowered, origins);
    try cache.matchBatch(&lowered.module, jobs);
}

pub fn emitBuild(gpa: Allocator, io: Io, stdout: anytype, options: BuildOptions) !u8 {
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const target = options.target;
    const sfi_mode = switch (options.build_target) {
        .aarch64_macos => options.sfi or (!options.native_bundle and options.bundle != null and options.out == null),
        .x86_64_sfi => true,
        .x86_64_linux, .x86_64_windows => false,
    };
    const strict_bundle = options.bundle != null and !options.native_bundle;
    if (options.build_target == .x86_64_windows and (strict_bundle or options.packet != null or options.sfi))
        return diagnose("x86_64-windows does not support --emit-ixtb, --emit-ixtv or --sfi", .{});
    if (strict_bundle and options.build_target == .x86_64_linux)
        return diagnose("--emit-ixtb requires --target x86_64-sfi or aarch64", .{});
    if (strict_bundle and !sfi_mode)
        return diagnose("--emit-ixtb requires --sfi when combined with -o", .{});
    if (options.build_target == .x86_64_linux and options.packet != null)
        return diagnose("--emit-ixtv requires --target x86_64-sfi or aarch64", .{});
    if (options.dsym and (sfi_mode or options.build_target != .aarch64_macos or options.out == null)) return diagnose("--dsym requires native Mach-O output via -o", .{});
    const sfi_bti = options.bti;
    const unified = !options.silent and common.cfg.unified() and !target.json_errors;
    const show_stats = !options.silent and options.stats and !unified;
    const input = try Input.select(target, scratch.allocator(), io, options.load.environ, .build);
    const path = input.path;
    const output = if (options.out) |out| try absolute(scratch.allocator(), io, out) else null;
    const packet_path = if (options.packet) |out| try absolute(scratch.allocator(), io, out) else null;
    const bundle_path = if (options.bundle) |out| try absolute(scratch.allocator(), io, out) else null;
    const tmp = scratch.allocator();
    const sidecar = if (options.verify) try std.mem.concat(tmp, u8, &.{ bundle_path.?[0 .. bundle_path.?.len - std.fs.path.extension(bundle_path.?).len], ".ixcs.json" }) else null;
    const paths = [_]?Bytes{ sidecar, if (options.verify or options.native_bundle) try absolute(tmp, io, path) else null, output, packet_path, bundle_path, if (common.cfg.report_html) |dest| try absolute(scratch.allocator(), io, dest) else null };
    for (paths, 0..) |candidate, idx| {
        const dest = candidate orelse continue;
        const resolved = try std.fs.path.resolveAlloc(scratch.allocator(), &.{dest});
        for (paths[0..idx]) |prior| {
            const other = prior orelse continue;
            if (eq(resolved, try std.fs.path.resolveAlloc(scratch.allocator(), &.{other}))) {
                common.cfg.report_html = null;
                return diagnose("outputs must have distinct paths", .{});
            }
        }
    }
    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var local_stats: artifact_cache.Stats = .{};
    const stats = options.cache_stats orelse &local_stats;
    stats.* = .{};
    const eligible = !options.dsym and !options.patch_policy.disable_all and options.patch_policy.disabled_crates.len == 0 and input.id == null and output != null and packet_path == null and bundle_path == null and options.super_path == null and !options.function_map and !options.exporting and !target.reporting() and !target.refresh;
    const dir = if (eligible) blk: {
        if (options.cache_dir) |d| break :blk d;
        if (builtin.is_test) break :blk null;
        const home = workspace.lookupEnv(options.load.environ, "HOME") orelse return error.MissingHome;
        const parent = Io.Dir.openDirAbsolute(io, home, .{}) catch |err|
            return diagnose("cannot open cache home '{s}' ({t})", .{ home, err });
        defer parent.close(io);
        break :blk try artifact_cache.ArtifactCache.openDir(io, parent);
    } else null;
    defer if (dir) |d| if (options.cache_dir == null) d.close(io);
    const cache: ?artifact_cache.ArtifactCache = if (dir) |d| .{ .a = gpa, .io = io, .dir = d } else null;
    const executable = !sfi_mode;
    const mode = try std.fmt.allocPrint(tmp, "build/patches-v1/{s}/{}/{}/{}/{x}", .{ @tagName(options.build_target), sfi_mode, sfi_bti, options.release, options.load.featureKey() });
    var load = options.load;
    load.target = options.build_target.triple();
    if (!input.json_errors) load.missing_path = @import("target.zig").missingSource;
    // The emitter consumes ASTs only. Avoid initializing Metal solely to
    // compute an unused digest and structural count after parsing.
    load.auto_lex_telemetry = false;
    var probe = if (cache) |c| try artifact_cache.Probe.init(c, tmp, path, std.fs.path.basename(output.?), mode, load) else null;
    if (probe) |*p| {
        p.timings = stats;
        if (builtin.os.tag == .macos and !builtin.is_test) p.socket = try std.fs.path.join(tmp, &.{ try valid_store.resolveCacheDir(tmp, options.load.environ), "daemon.sock" });
    }
    if (probe) |p| if (try p.lookup()) |key| {
        const c = p.c;
        if (try artifact_cache.restore(c, key, output.?, executable, stats)) {
            stats.preparse_hits += 1;
            const end = Io.Clock.Timestamp.now(io, .boot);
            if (show_stats) try stdout.print("blaze build: preparse_hits=1 lex_parse_ms=0.000 sema_ms=0.000 lower_ms=0.000 opt_ms=0.000 codegen_ms=0.000 emit_ms={d:.3} inputs={d} discovery_ns={d} hash_ns={d} daemon_ns={d} daemon_hit={} cache_hit_ns={d} reused={d} raw={d} disk={d} total_ms={d:.3}\n", .{ @as(f64, @floatFromInt(stats.materialize_ns)) / 1e6, stats.file_count, stats.discovery_ns, stats.hash_ns, stats.daemon_ns, stats.daemon_hit, stats.hit_ns.?, stats.reused, stats.raw, stats.disk, elapsedMs(t0, end) });
            if (unified) try emitReport(io, .{ .header = .{ .command = "build", .subject = std.fs.path.basename(output.?), .summary = "Restored cached binary", .status = .ok, .total_ms = elapsedMs(t0, end) } });
            return 0;
        }
    };
    const contracts = @import("../lang/contracts.zig");
    const lowered_source = if (options.verify) blk: {
        const src = Io.Dir.cwd().readFileAlloc(io, path, tmp, .limited(32 * 1024 * 1024)) catch |err|
            return diagnose("cannot read '{s}' ({t})", .{ path, err });
        break :blk try contracts.lower(tmp, src);
    } else null;
    var ws = try @import("check_cmd.zig").loadPatched(input, gpa, io, load, options.patch_policy, if (lowered_source) |unit| unit.source else options.cert_source);
    defer ws.deinit(gpa);
    if (show_stats) {
        var source_bytes: usize = 0;
        for (ws.files.items(.src)) |src| source_bytes += src.len;
        try stdout.print("global_registry_hits={d} source_bytes={d} lex_batch_us={d:.1}\n", .{ ws.global_registry_hits, source_bytes, if (ws.lex_telemetry) |t| t.elapsed_us else @as(f64, 0) });
        try stdout.print("dep_probe_ns={d} parse_expand_ns={d} dep_pack_misses={d}\n", .{ ws.dep_probe_ns, ws.parse_expand_ns, ws.dep_pack_misses });
        try reportPatchMatches(tmp, io, stdout, &ws, options);
    }
    const t1 = Io.Clock.Timestamp.now(io, .boot);
    const parse_ms = input.parseMs(t0, t1);
    const hint = try input.hint(scratch.allocator(), ws.files.len, parse_ms, show_stats or unified);
    if (show_stats) if (hint) |h| try legacyHint(io, h);
    const artifact = if (probe) |p| blk: {
        try artifact_cache.cacheExports(p.c, &ws, p.index.features_hash, mode, stats);
        if (show_stats) try stdout.print("reused_deps={d}\n", .{stats.dep_reused});
        break :blk try p.record(&ws);
    } else null;

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    try @import("../sema/check/run.zig").checkForEmission(gpa, &ws, &res, &tctx);
    if (try frontendFailed(scratch.allocator(), io, path, &ws, &res, &tctx, unified, target.json_errors, options.silent)) return 1;
    const t2 = Io.Clock.Timestamp.now(io, .boot);

    const lowering = @import("../sema/lower/core/driver/mod.zig");
    var profile = lowering.Profile{ .io = io };
    var exports: std.ArrayList(ssa.FnId) = .empty;
    defer exports.deinit(gpa);
    var lowered = lowering.lowerWithRoots(gpa, &ws, &res, &tctx, .{
        .jobs = options.load.jobs,
        .mode = if (sfi_mode) .sfi else .native,
        .emit_macho_entry = options.build_target == .aarch64_macos and !sfi_mode,
        .print_error = !options.silent and !unified and !target.reporting(),
        .collect_errors = target.collect_errors,
        .json_errors = target.json_errors,
    }, &exports, if (show_stats) &profile else null) catch |err| {
        if (target.json_errors and err != error.OutOfMemory) return 1;
        if (unified) return diagnose("cannot lower {s} ({s})", .{ path, @errorName(err) });
        return err;
    };
    defer lowered.deinit(gpa);
    if (lowered.diagnostics.items.len != 0) {
        if (options.silent) return 1;
        if (unified and !target.json_errors) {
            const diagnostics = try checkDiagnostics(scratch.allocator(), &ws, lowered.diagnostics.items, lowered.diagnostics.items.len);
            try emitReport(io, report.errorReport(common.command, path, "Lowering failed", diagnostics));
        } else try emitDiagnostics(io, lowered.diagnostics.items, target.json_errors);
        return 1;
    }
    if (output == null and packet_path == null and bundle_path == null) return 0;
    const t3 = Io.Clock.Timestamp.now(io, .boot);
    if (show_stats) try stdout.print("lower_waves={d} serial_bodies={d} retries={d} serial_ns={d} parallel_ns={d} publish_ns={d} retry_ns={d}\n", .{ profile.waves, profile.serial_count, profile.retries, profile.serial_ns, profile.parallel_ns, profile.publish_ns, profile.retry_ns });

    var fn_idx = lowered.main_fn orelse lowered.entry_fn orelse 0;
    if (packet_path != null and fn_idx >= lowered.module.functions.items.len) return diagnose("no function to emit", .{});
    const packet_id: ?*ssa.FnId = if (packet_path != null) &fn_idx else null;
    const before_prune = lowered.module.functions.items.len;
    var deps: ?bzfn.Build = if (options.build_target == .aarch64_macos and !sfi_mode and ws.dep_packs.count() != 0 and
        packet_path == null and bundle_path == null and options.super_path == null and workspace.lookupEnv(load.environ, "BLAZE_NO_DEP_HEAP") == null)
    blk: {
        const d = try bzfn.openDir(io, workspace.lookupEnv(load.environ, "HOME") orelse return error.MissingHome);
        errdefer d.close(io);
        const cpu = @import("../cpu_features.zig").nativeMask();
        const cpu_id = @import("../cas.zig").hashDomain("blaze.bzfn.compiler.v1", std.mem.asBytes(&cpu));
        // Keep compiler revisions separate even when the artifact probe is disabled.
        const compiler = if (probe) |p| p.index.features_hash else try artifact_cache.compilerId(io);
        const identity = @import("../store/fn_summary.zig").depKey(compiler, mode, cpu_id, options.build_target.triple(), @intFromBool(options.release));
        break :blk .{ .store = .{ .io = io, .dir = d }, .arena = tmp, .compiler = identity, .tier = @intFromBool(options.release) };
    } else null;
    defer if (deps) |*b| b.deinit();
    const origins = if (options.dsym or deps != null) try tmp.alloc(u32, before_prune) else null;
    if (origins) |ids| for (ids, 0..) |*id, i| {
        id.* = @intCast(i);
    };
    try pruneBuild(gpa, &lowered, &exports, packet_id, null, origins);
    if (builtin.mode == .debug) try opt.validateModule(gpa, &lowered.module);
    const pre_fns = if (bundle_path != null) try verify_bundle.cloneModuleFunctions(gpa, &lowered.module) else null;
    defer if (pre_fns) |fns| verify_bundle.freeClonedFunctions(gpa, fns);
    var pre = if (packet_path != null) try verify_packet.cloneFunction(gpa, &lowered.module.functions.items[fn_idx]) else null;
    defer if (pre) |*f| f.deinit(gpa);
    const optimization_inputs = lowered.module.functions.items.len;
    const prune_release = options.release and packet_path == null and bundle_path == null;
    var after_opt: usize = undefined;
    if (!options.release) if (deps) |*b| {
        const start = if (show_stats) Io.Clock.Timestamp.now(io, .boot) else undefined;
        try matchLeaves(b, &ws, &lowered, origins.?, options.load.jobs);
        if (show_stats) try stdout.print("prune_ms={d:.3} bzfn_match_ms={d:.3}\n", .{ elapsedMs(t3, start), elapsedMs(start, Io.Clock.Timestamp.now(io, .boot)) });
    };
    const opt_stats = if (prune_release) optimized: {
        const driver = @import("../ir/opt/driver.zig");
        var dirty: []bool = undefined;
        var totals = try driver.rounds(gpa, &lowered.module, .{ .jobs = options.load.jobs }, &dirty);
        defer gpa.free(dirty);
        after_opt = lowered.module.functions.items.len;
        try pruneBuild(gpa, &lowered, &exports, null, dirty, origins);
        const remaining = dirty[0..lowered.module.functions.items.len];
        if (std.mem.findScalar(bool, remaining, true) != null) {
            const final = try driver.runBatch(.release, gpa, &lowered.module, remaining, options.load.jobs, null, null, true);
            inline for (.{ "folded", "cse_hits", "strength_reduced", "dce_removed", "blocks_reordered", "l1_slab_hits", "l1_overflow_allocs" }) |name| @field(totals, name) += @field(final, name);
            // Final cleanup can remove additional indirect references.
            try pruneBuild(gpa, &lowered, &exports, null, null, origins);
        }
        break :optimized totals;
    } else if (deps) |*b| try @import("../ir/opt/driver.zig").runBatch(.dev, gpa, &lowered.module, b.pending, options.load.jobs, null, null, true) else try opt.optimizeModuleWithOptions(gpa, &lowered.module, .{
        .level = if (options.release) .release else .dev,
        .hot_cold_layout = packet_path == null and bundle_path == null,
        .jobs = options.load.jobs,
    });
    if (!prune_release) after_opt = lowered.module.functions.items.len;
    if (builtin.mode == .debug) try opt.validateModule(gpa, &lowered.module);
    const t4 = Io.Clock.Timestamp.now(io, .boot);
    const build_view: build_output.BuildView = .{
        .arena = scratch.allocator(),
        .io = io,
        .path = output orelse packet_path orelse bundle_path.?,
        .triple = load.target,
        .mode = if (sfi_mode) "SFI" else switch (options.build_target) {
            .aarch64_macos => "native arm64 Mach-O",
            .x86_64_linux => "native x86_64 ELF",
            .x86_64_windows => "native x86_64 PE",
            .x86_64_sfi => unreachable,
        },
        .files = ws.files.len,
        .hits = opt_stats.l1_slab_hits,
        .total = opt_stats.l1_slab_hits + opt_stats.l1_overflow_allocs,
        .hint = hint,
        .times = .{ t0, t1, t2, t3, t4 },
    };

    if (options.super_path) |cache_path| {
        const s = try wire.runSuperoptPass(gpa, io, &lowered.module, cache_path);
        if (!unified) try stdout.print("superopt: eligible_fns={d} rewritten_fns={d} cache_hits={d} cache_misses={d} saved_cycles={d} superopt_ms={d:.3}\n", .{ s.eligible_fns, s.rewritten_fns, s.cache_hits, s.cache_misses, s.saved_cycles, s.superopt_ms });
    }
    if (options.build_target != .aarch64_macos) {
        if (bundle_path) |dest| {
            const bundle = try verify_bundle.emitX86_64Bundle(gpa, pre_fns.?, &lowered.module);
            defer gpa.free(bundle);
            const generated_bundle = Io.Clock.Timestamp.now(io, .boot);
            try build_output.writeBundle(gpa, io, dest, bundle, show_stats);
            if (sidecar) |json| try build_output.verifyContracts(tmp, io, dest, bundle, json, lowered_source.?.specs, options.ix_bin);
            if (output == null and packet_path == null) {
                if (unified) try build_view.emit(io, generated_bundle);
                return 0;
            }
        }
        var x86 = try x86_64.compileModule(gpa, &lowered.module, if (sfi_mode) .sfi_x86_64_v1_strict else if (options.build_target == .x86_64_windows) .native_win64 else .native);
        defer x86.deinit(gpa);
        const generated = Io.Clock.Timestamp.now(io, .boot);
        if (packet_path) |dest| {
            const packet = try x86_64.emitIxtv1Packet(gpa, &pre.?, &lowered.module.functions.items[fn_idx], x86.functionBytes(fn_idx), x86.fn_frame_sizes.items[fn_idx]);
            defer gpa.free(packet);
            _ = try x86_64.verifyIxtv1Packet(packet);
            const file = try Io.Dir.createFileAbsolute(io, dest, .{});
            defer file.close(io);
            try file.writeStreamingAll(io, packet);
        }
        if (output) |abs_out| {
            if (sfi_mode) {
                const file = try Io.Dir.createFileAbsolute(io, abs_out, .{});
                defer file.close(io);
                try file.writeStreamingAll(io, x86.asBytes());
                if (artifact) |key| try cache.?.put(key, x86.asBytes(), true);
            } else {
                const entry_id = lowered.main_fn orelse lowered.entry_fn orelse
                    return diagnose("no `fn main` found in {s}", .{path});
                const image_bytes = try wire.linkX86(gpa, &x86, entry_id, lowered.module.functions.items[entry_id].ret_type == .void, options.build_target == .x86_64_windows);
                defer gpa.free(image_bytes);
                const file = try Io.Dir.createFileAbsolute(io, abs_out, if (builtin.os.tag == .windows) .{} else .{ .permissions = .fromMode(0o755) });
                defer file.close(io);
                try file.writeStreamingAll(io, image_bytes);
                if (artifact) |key| try cache.?.putExecutable(key, image_bytes);
                if (builtin.os.tag != .windows) try file.setPermissions(io, .fromMode(0o755));
            }
        }
        if (unified) try build_view.emit(io, generated);
        if (show_stats) {
            const emitted = Io.Clock.Timestamp.now(io, .boot);
            try stdout.print(
                "blaze build: mode={s} out={s} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} emit_ms={d:.3} total_ms={d:.3} sysroot_crates={d} code_bytes={d} l1_hits={d}/{d} hot_cold={d}\n",
                .{
                    @tagName(options.build_target),                        output orelse packet_path.?,   parse_ms,
                    elapsedMs(t1, t2),                                     elapsedMs(t2, t3),             elapsedMs(t3, t4),
                    elapsedMs(t4, generated),                              elapsedMs(generated, emitted), elapsedMs(t0, emitted),
                    ws.sysrootCrateCount(),                                x86.asBytes().len,             opt_stats.l1_slab_hits,
                    opt_stats.l1_slab_hits + opt_stats.l1_overflow_allocs, opt_stats.blocks_reordered,
                },
            );
        }
        return 0;
    }

    const cg_mode: aarch64.CodegenMode = if (!sfi_mode)
        .native
    else if (sfi_bti)
        .sfi_aarch64_v1
    else
        .sc_sfi_guard4g;
    if (options.release) if (deps) |*b| try matchLeaves(b, &ws, &lowered, origins.?, options.load.jobs);
    var compiled = if (deps) |*b| try @import("../codegen/aarch64/module.zig").compileWithDeps(gpa, &lowered.module, b) else try aarch64.compileModule(gpa, &lowered.module, cg_mode);
    defer compiled.deinit(gpa);
    if (show_stats) try stdout.print("bzfn_hits={d} files={d} functions_lowered={d} optimization_inputs={d} functions_before_prune={d} functions_after_prune={d} functions_emitted={d}\n", .{ if (deps) |b| b.count else 0, ws.files.len, before_prune, optimization_inputs, after_opt, lowered.module.functions.items.len, compiled.fn_byte_offsets.items.len });
    if (options.function_map) for (lowered.module.functions.items, compiled.fn_byte_offsets.items) |func, off| std.debug.print("fn {x} {s}\n", .{ off, func.name });
    const t5 = Io.Clock.Timestamp.now(io, .boot);

    if (bundle_path) |dest| {
        const bundle = if (sfi_mode) try verify_bundle.emitAarch64Bundle(gpa, pre_fns.?, &lowered.module, &compiled) else try verify_bundle.emitArmForNative(gpa, pre_fns.?, &lowered.module, lowered.entry_fn);
        defer gpa.free(bundle);
        try build_output.writeBundle(gpa, io, dest, bundle, show_stats);
        if (sidecar) |json| try build_output.verifyContracts(tmp, io, dest, bundle, json, lowered_source.?.specs, options.ix_bin);
    }
    if (packet_path) |dest| {
        const offsets = compiled.fn_byte_offsets.items;
        if (fn_idx >= offsets.len) return error.InvalidFunctionOffset;
        const start_word = offsets[fn_idx] / 4;
        const end_word = if (fn_idx + 1 < offsets.len) offsets[fn_idx + 1] / 4 else compiled.code_words;
        if (start_word > end_word or end_word > compiled.words.items.len) return error.InvalidFunctionOffset;
        const packet = try verify_packet.emitFromSsa(gpa, &pre.?, &lowered.module.functions.items[fn_idx], compiled.words.items[start_word..end_word], compiled.fn_frame_sizes.items[fn_idx]);
        defer gpa.free(packet);
        const summary = try verify_packet.verifyPacket(packet);
        const file = try Io.Dir.createFileAbsolute(io, dest, .{});
        defer file.close(io);
        try file.writeStreamingAll(io, packet);
        if (show_stats) std.debug.print("blaze ixtv1: out={s} bytes={d} pre_blocks={d} post_blocks={d} code_len={d}\n", .{ dest, packet.len, summary.pre_blocks, summary.post_blocks, summary.code_len });
    }
    if (output) |abs_out| {
        if (sfi_mode) {
            // Emit raw verified ARM64 SFI machine code bytes.
            const f = try Io.Dir.createFileAbsolute(io, abs_out, .{});
            defer f.close(io);
            try f.writeStreamingAll(io, compiled.asBytes());
            if (artifact) |key| try cache.?.put(key, compiled.asBytes(), true);
        } else {
            const entry_id = lowered.entry_fn orelse return diagnose("no `fn main` found in {s}", .{path});
            const ident = std.fs.path.basename(abs_out);
            if (builtin.os.tag == .macos and artifact != null) {
                if (try @import("../store/exec.zig").buildMachO(tmp, io, cache.?.dir, probe.?.index.valId(), artifact.?.valId(), abs_out, &compiled, entry_id)) |pages| {
                    stats.delta_applied = true;
                    stats.dirty_pages = pages;
                }
            } else {
                const bytes = try macho.emitExecutable(gpa, &compiled, entry_id, ident);
                defer gpa.free(bytes);
                const signed = if (show_stats) Io.Clock.Timestamp.now(io, .boot) else undefined;
                try macho.publishImage(tmp, io, abs_out, bytes);
                if (show_stats) try stdout.print("image_ms={d:.3} publish_ms={d:.3}\n", .{ elapsedMs(t5, signed), elapsedMs(signed, Io.Clock.Timestamp.now(io, .boot)) });
                if (options.dsym) try build_output.saveDebug(tmp, io, options.load.environ, abs_out, bytes, &ws, &res, &lowered, origins.?, compiled.fn_byte_offsets.items);
                if (artifact) |key| try cache.?.putExecutable(key, bytes);
            }
        }
    }
    if (show_stats) try stdout.print("delta_applied={} dirty_pages={d}\n", .{ stats.delta_applied, stats.dirty_pages });
    if (options.exporting and !unified) try stdout.print("exported macho {s} ({d} code words)\n", .{ options.out.?, compiled.code_words });
    const t6 = Io.Clock.Timestamp.now(io, .boot);
    if (unified) try build_view.emit(io, t5);

    if (show_stats) {
        try stdout.print(
            "blaze build: mode={s} out={s} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} emit_ms={d:.3} total_ms={d:.3} sysroot_crates={d} code_words={d} l1_hits={d}/{d} hot_cold={d}\n",
            .{
                if (!sfi_mode) "macho_arm64" else if (sfi_bti) "sfi_aarch64_v1" else "sc_sfi_guard4g",
                output orelse packet_path orelse bundle_path.?,
                parse_ms,
                elapsedMs(t1, t2),
                elapsedMs(t2, t3),
                elapsedMs(t3, t4),
                elapsedMs(t4, t5),
                elapsedMs(t5, t6),
                elapsedMs(t0, t6),
                ws.sysrootCrateCount(),
                compiled.code_words,
                opt_stats.l1_slab_hits,
                opt_stats.l1_slab_hits + opt_stats.l1_overflow_allocs,
                opt_stats.blocks_reordered,
            },
        );
    }

    return 0;
}

pub fn cmdPatches(init: std.process.Init, args: []const Bytes, stdout: anytype) !u8 {
    var options = try @import("check_cmd.zig").PatchOptions.init(init.minimal.environ);
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        if (!try options.consume(args, &i)) return diagnose("unexpected patches argument '{s}'", .{args[i]});
    }
    const registry = @import("../lang/mod.zig").registry;
    const policy = options.policy();
    for (registry.PatchRegistry.entries, 0..) |entry, index| {
        if (index != 0 and eq(entry.crate_name, registry.PatchRegistry.entries[index - 1].crate_name)) continue;
        const active = registry.enabled(.{ .disable_all = policy.disable_all, .disabled_crates = policy.disabled_crates }, entry.crate_name);
        try stdout.print("{s}\t{s} comptime\n", .{ entry.crate_name, if (active) "active" else "disabled" });
    }
    for (manifest.patches.entries) |entry| {
        try stdout.print("{s}\t{s}", .{ entry.name, if (options.policy().disabled(entry.name)) "disabled" else "active" });
        for (entry.versions) |version| try stdout.print(" {s}", .{version});
        try stdout.writeAll("\n");
    }
    return 0;
}

fn reportPatchMatches(tmp: Allocator, io: Io, stdout: anytype, ws: *const workspace.Workspace, options: BuildOptions) !void {
    if (options.build_target == .x86_64_sfi) return;
    const triple = options.build_target.triple();
    for (ws.crates.items(.name), ws.crates.items(.root_file)) |name, root| {
        if (root >= ws.files.len) continue;
        const file = ws.interner.get(ws.files.items(.path)[root]);
        const dir = std.fs.path.dirname(file) orelse continue;
        const pkg: manifest.PackageInfo = if (eq(std.fs.path.basename(dir), "src")) blk: {
            const path = try std.fs.path.join(tmp, &.{ std.fs.path.dirname(dir) orelse ".", "Cargo.toml" });
            const src = Io.Dir.cwd().readFileAlloc(io, path, tmp, .limited(32 * 1024 * 1024)) catch |err| switch (err) {
                error.FileNotFound => continue,
                else => return err,
            };
            break :blk (try manifest.parse(tmp, src)).package;
        } else .{
            .name = ws.interner.get(name),
            .version = ws.files.items(.ast)[root].cfg_env.package_version orelse continue,
        };
        const cfgs = pkg.buildScriptCfgs(triple, options.patch_policy) orelse continue;
        try stdout.print("patch_candidate={s}@{s}", .{ pkg.name, pkg.version });
        for (cfgs) |cfg| try stdout.print(" cfg={s}", .{cfg});
        try stdout.writeAll("\n");
    }
}

pub fn cmdDebugInfo(init: std.process.Init, args: []const Bytes, stdout: anytype) !u8 {
    const emit = args.len == 2 and eq(args[1], "--emit-dsym");
    if (!emit and !(args.len == 3 and eq(args[1], "--pc"))) return diagnose("expected debug-info <bin> (--pc <hex> | --emit-dsym)", .{});
    const a = init.arena.allocator();
    const io = init.io;
    const img = Io.Dir.cwd().readFileAlloc(io, args[0], a, .limited(1 << 30)) catch |err|
        return diagnose("cannot read '{s}' ({t})", .{ args[0], err });
    const layout = try macho.debugLayout(img);
    const index = try build_output.readDebug(a, io, init.minimal.environ, args[0], img, layout);
    if (emit) try build_output.writeDsym(a, io, args[0], layout.uuid, index) else {
        const hex = args[2];
        const pc = std.fmt.parseInt(u64, if (std.mem.startsWith(u8, hex, "0x")) hex[2..] else hex, 16) catch return diagnose("invalid hexadecimal PC", .{});
        const loc = index.symbolize(pc) orelse return diagnose("unmapped PC 0x{x}", .{pc});
        try stdout.print("{s}:{d}:{d} {s}\n", .{ loc.file, loc.line, loc.col, loc.fn_name });
    }
    return 0;
}
