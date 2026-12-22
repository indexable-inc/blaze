//! Zig 0.17.1. Use `zig build check` for analysis or `zig build test -Dfilter=ixtb`
//! for a focused run. Repeat -Dfilter to select the union of matching tests.
const std = @import("std");
const zig = @import("builtin").zig_version;

// Select before analysis so another Zig reports this line, not an API mismatch.
pub const build = if (zig.major == 0 and zig.minor == 17) buildBlaze else @compileError(std.fmt.comptimePrint(
    "blaze needs Zig 0.17.1, but this is {d}.{d}.{d}. Run `which -a zig` and put 0.17.1 first on PATH (~/.local/zig on the shared Mac).",
    .{ zig.major, zig.minor, zig.patch },
));

/// The name prefixes of the correctness suite, one to a line. `tools/fast.sh test gate` reads it too.
const gate_tests: []const []const u8 = blk: {
    var names: []const []const u8 = &.{};
    var lines = std.mem.tokenizeAny(u8, @embedFile("gate_tests.txt"), "\r\n");
    @setEvalBranchQuota(10_000);
    while (lines.next()) |line| names = names ++ .{line};
    break :blk names;
};

fn buildBlaze(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const strip = b.option(bool, "strip", "Strip debug information") orelse
        (optimize == .fast or optimize == .small);
    // Zig 0.17.1 aarch64-macos: -fno-llvm leaks until OOM.
    // -fincremental panics with TODO(MachO2): load archive.
    const filters = b.option([]const []const u8, "filter", "Test name substring (repeatable)") orelse &.{};

    // The digests that name store entries; it reads the whole tree, so it always runs.
    const digests = b.addRunArtifact(b.addExecutable(.{ .name = "sources", .root_module = b.createModule(.{ .root_source_file = b.path("sources.zig"), .target = b.graph.host }) }));
    digests.addDirectoryArg(b.path("src"));
    const digest_file = digests.addOutputFileArg("sources.zig");
    digests.has_side_effects = true;
    const sources: std.Build.Module.Import = .{ .name = "sources", .module = b.createModule(.{ .root_source_file = digest_file }) };

    const main = b.createModule(.{
        .root_source_file = b.path("src/main.zig"),
        .imports = &.{sources},
        .target = target,
        .optimize = optimize,
        .strip = strip,
        .link_libc = true,
    });
    const exe = b.addExecutable(.{ .name = "blaze", .root_module = main });
    exe.stack_size = stack_bytes;
    b.installArtifact(exe);
    const run = b.addRunArtifact(exe);
    run.step.dependOn(b.getInstallStep());
    run.addPassthruArgs();
    b.step("run", "Run blaze CLI").dependOn(&run.step);

    // Unoptimised builds in 20 s and runs the library in 15 s, so an edit is judged with it.
    // Rounds use the checked optimised one. Never .fast: it scored freed memory.
    const dev = ladderTool(b, target, sources, "blaze-ladder-dev", .debug);
    const dev_step = b.step("ladder-dev", "Install the unoptimised ladder");
    dev_step.dependOn(&b.addInstallArtifact(dev, .{}).step);
    const try_ = b.addRunArtifact(dev);
    b.step("ladder", "Score the front end over a directory of crates").dependOn(&try_.step);
    const split = b.addExecutable(.{ .name = "split", .root_module = b.createModule(.{ .root_source_file = b.path("tools/split/main.zig"), .target = b.graph.host, .optimize = .safe }) });
    // One LLVM thread needs 2 min for it.
    const ladder = if (target.result.os.tag == .macos) splitTool(b, target, digest_file, split, "blaze-ladder", "src/ladder_main.zig") else ladderTool(b, target, sources, "blaze-ladder", .safe);
    const score_step = b.step("ladder-score", "Install the optimised, checked ladder that tools/round.sh runs");
    score_step.dependOn(&b.addInstallArtifact(ladder, .{}).step);
    const user = if (target.result.os.tag == .macos) splitTool(b, target, digest_file, split, "blaze-user", "src/main.zig") else b.addExecutable(.{ .name = "blaze-user", .root_module = b.createModule(.{ .root_source_file = b.path("src/main.zig"), .imports = &.{sources}, .target = target, .optimize = .safe, .link_libc = true }) });
    const user_step = b.step("user", "Install the optimised, checked blaze that tools/commands.sh judges, with the tools that confine scripts");
    user_step.dependOn(&b.addInstallArtifact(user, .{}).step);

    if (target.result.os.tag == .macos) {
        const worker = b.addExecutable(.{ .name = "blaze-host-worker", .root_module = b.createModule(.{ .target = target, .optimize = .fast, .link_libc = true }) });
        worker.root_module.addCSourceFile(.{ .file = b.path("src/rust/host/worker.c") });
        const tools = b.step("host-scripts", "Install the optimised ladder with the worker and the tool shim it needs for --scripts");
        // Runs inside the build-script sandbox; see src/rust/host/README.md.
        // It compiles programs, so an unoptimised one takes minutes for each.
        // Its bytes are in the names of all outputs. Symbols have numbers that change with unrelated code.
        const shim = b.addExecutable(.{ .name = "blaze-host-tool", .root_module = b.createModule(.{ .root_source_file = b.path("src/host_tool_main.zig"), .imports = &.{sources}, .target = target, .optimize = .safe, .link_libc = true, .strip = true }) });
        tools.dependOn(&b.addInstallArtifact(ladder, .{}).step);
        for ([_]*std.Build.Step.Compile{ worker, shim }) |tool| {
            const put = b.addInstallArtifact(tool, .{});
            tools.dependOn(&put.step);
            user_step.dependOn(&put.step);
        }
        // Beside the programs, where --scripts and blaze look for them.
        const macros = b.addLibrary(.{ .name = "blaze-macro-host", .linkage = .dynamic, .root_module = b.createModule(.{ .root_source_file = b.path("src/macro_host_main.zig"), .imports = &.{sources}, .target = target, .optimize = .safe, .link_libc = true }) });
        macros.root_module.addCSourceFile(.{ .file = b.path("src/rust/host/macro_parents.c") });
        const beside = b.addInstallArtifact(macros, .{ .dest_dir = .{ .override = .bin } });
        tools.dependOn(&beside.step);
        user_step.dependOn(&beside.step);
        // Loaded into each script, so it holds nothing but its own four functions.
        const parents = b.addLibrary(.{ .name = "blaze-host-parents", .linkage = .dynamic, .root_module = b.createModule(.{ .target = target, .optimize = .fast, .link_libc = true, .strip = true }) });
        parents.root_module.addCSourceFile(.{ .file = b.path("src/rust/host/parents.c") });
        const loaded = b.addInstallArtifact(parents, .{ .dest_dir = .{ .override = .bin } });
        tools.dependOn(&loaded.step);
        user_step.dependOn(&loaded.step);
        b.step("host-macros", "Install the library that macro programs open").dependOn(&beside.step);
    }

    try_.addPassthruArgs();

    // Compile steps without output consumers use -fno-emit-bin.
    const check = b.step("check", "Typecheck blaze and both test suites without linking");
    check.dependOn(&b.addExecutable(.{ .name = "blaze", .root_module = main }).step);
    // Converts Zig to Blaze: `-- convert src --out=DIR`, `-- count src`, `-- compare tools/to_blaze/cases --out=DIR --blaze=PROGRAM`.
    const to_blaze = b.createModule(.{ .root_source_file = b.path("tools/to_blaze/main.zig"), .target = target, .optimize = optimize });
    const converted = b.addRunArtifact(b.addExecutable(.{ .name = "to_blaze", .root_module = to_blaze }));
    converted.addPrefixedFileArg("--zig=", .{ .cwd_relative = b.graph.zig_exe });
    converted.addPassthruArgs();
    b.step("to-blaze", "Convert Zig to Blaze").dependOn(&converted.step);
    const converter_tests = b.addTest(.{ .name = "to_blaze", .root_module = to_blaze });
    check.dependOn(&converter_tests.step);
    const split_tests = b.addTest(.{ .name = "split", .root_module = split.root_module });
    check.dependOn(&b.addRunArtifact(split_tests).step);
    // The order of the parts; it reads the whole tree, so it always runs.
    const layers = b.addRunArtifact(b.addExecutable(.{ .name = "layers", .root_module = b.createModule(.{ .root_source_file = b.path("layers.zig"), .target = b.graph.host }) }));
    layers.addDirectoryArg(b.path("src"));
    layers.has_side_effects = true;
    check.dependOn(&layers.step);
    check.dependOn(&b.addRunArtifact(b.addTest(.{ .name = "sources", .root_module = b.createModule(.{ .root_source_file = b.path("sources.zig"), .target = b.graph.host }) })).step);
    const lists = b.addRunArtifact(b.addExecutable(.{ .name = "lists", .root_module = b.createModule(.{ .root_source_file = b.path("lists.zig"), .target = b.graph.host }) }));
    lists.addDirectoryArg(b.path("src"));
    lists.has_side_effects = true;
    check.dependOn(&lists.step);
    // Everything a change needs before landing, in one parallel run.
    const gate = b.step("gate", "Format check, correctness tests, and Linux and Windows type checks");
    gate.dependOn(&b.addRunArtifact(converter_tests).step);
    gate.dependOn(&layers.step);
    gate.dependOn(&lists.step);
    gate.dependOn(&b.addFmt(.{ .check = true, .paths = &.{ b.path("src"), b.path("tools/to_blaze"), b.path("build.zig"), b.path("layers.zig"), b.path("lists.zig"), b.path("sources.zig"), b.path("test_runner.zig") } }).step);
    for ([_]std.Target.Query{
        .{ .cpu_arch = .x86_64, .os_tag = .linux, .abi = .gnu },
        .{ .cpu_arch = .aarch64, .os_tag = .linux, .abi = .gnu },
        .{ .cpu_arch = .x86_64, .os_tag = .windows, .abi = .gnu },
    }) |query| for ([_][]const u8{ "main", "all_tests" }) |root| {
        const foreign = b.createModule(.{
            .root_source_file = b.path(b.fmt("src/{s}.zig", .{root})),
            .imports = &.{sources},
            .target = b.resolveTargetQuery(query),
            .optimize = optimize,
            .link_libc = true,
        });
        const compile = if (std.mem.eql(u8, root, "main"))
            b.addExecutable(.{ .name = "blaze", .root_module = foreign })
        else
            b.addTest(.{ .name = root, .root_module = foreign });
        gate.dependOn(&compile.step);
    };
    inline for (.{
        .{ "test", "all_tests", "Run compiler correctness tests" },
        .{ "test-bench", "bench_tests", "Run hardware and performance tests" },
    }) |suite| {
        const step, const name, const description = suite;
        const tests = b.createModule(.{
            .root_source_file = b.path("src/" ++ name ++ ".zig"),
            .imports = &.{sources},
            .target = target,
            .optimize = optimize,
            .strip = strip,
            .link_libc = true,
        });
        check.dependOn(&b.addTest(.{ .name = name, .root_module = tests }).step);
        // Zig discovers tests in transitive imports too. Scope full runs by
        // namespace so shared code does not run hardware tests in the PR gate.
        const correctness = comptime std.mem.eql(u8, step, "test");
        const selected: []const []const u8 = if (filters.len != 0) filters else if (correctness) gate_tests else &.{ "accel.", "codegen.sfi.", "codegen.neon_kernels", "store benchmark" };
        const binary = b.addTest(.{
            .name = name,
            .root_module = tests,
            .filters = selected,
            .test_runner = .{ .path = b.path("test_runner.zig"), .mode = .simple },
        });
        binary.stack_size = stack_bytes;
        const runner = b.addRunArtifact(binary);
        if (correctness) b.step("test-link", "Link the correctness suite without running it").dependOn(&binary.step);
        runner.has_side_effects = true;
        for (selected) |filter| runner.addArg(b.fmt("--filter={s}", .{filter}));
        // Timings need the machine to themselves.
        if (!correctness) runner.setEnvironmentVariable("BLAZE_TEST_JOBS", "1");
        if (correctness) gate.dependOn(&runner.step);
        const run_step = b.step(step, description);
        run_step.dependOn(&runner.step);
        // CI runs only this step.
        if (correctness and filters.len == 0) {
            run_step.dependOn(&layers.step);
            run_step.dependOn(&lists.step);
        }
    }
}

/// Of a first thread: src/fast/work_pool.zig says why.
const stack_bytes = 256 * 1024 * 1024;

fn ladderTool(b: *std.Build, target: std.Build.ResolvedTarget, sources: std.Build.Module.Import, name: []const u8, optimize: std.builtin.OptimizeMode) *std.Build.Step.Compile {
    const exe = b.addExecutable(.{ .name = name, .root_module = b.createModule(.{
        .root_source_file = b.path("src/ladder_main.zig"),
        .imports = &.{sources},
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    }) });
    exe.stack_size = stack_bytes;
    return exe;
}

/// The same program as one of .safe, with LLVM at work on all parts at once. See tools/split.
fn splitTool(b: *std.Build, target: std.Build.ResolvedTarget, digests: std.Build.LazyPath, split: *std.Build.Step.Compile, name: []const u8, root: []const u8) *std.Build.Step.Compile {
    const triple = target.query.zigTriple(b.allocator) catch @panic("OOM");
    // Without a program to write, Zig stops before LLVM, 5 s in. It writes the module only when its own cache has no
    // answer, so the cache is a new directory each time.
    const front = b.addSystemCommand(&.{ b.graph.zig_exe, "build-exe", "-Osafe", "-lc", "-fno-emit-bin", "-target", triple });
    front.addArgs(&.{ "--dep", "sources" });
    front.addPrefixedFileArg("-Mroot=", b.path(root));
    front.addPrefixedFileArg("-Msources=", digests);
    front.addArg("--cache-dir");
    _ = front.addOutputDirectoryArg("cache");
    const whole = front.addPrefixedOutputFileArg("--verbose-llvm-bc=", b.fmt("{s}.bc", .{name}));
    // It names one source file of many.
    front.has_side_effects = true;
    const parts = 10;
    const run = b.addRunArtifact(split);
    run.addFileArg(whole);
    const dir = run.addOutputDirectoryArg("parts");
    run.addArgs(&.{ b.fmt("--parts={d}", .{parts}), "--inline=300" });
    const exe = b.addExecutable(.{ .name = name, .root_module = b.createModule(.{ .target = target, .optimize = .safe, .link_libc = true }) });
    exe.link_gc_sections = true;
    exe.stack_size = stack_bytes;
    for (0..parts) |i| {
        // The module names the processor's features itself.
        const cc = b.addSystemCommand(&.{ b.graph.zig_exe, "cc", "-O3", "-Wno-override-module", "-target", triple, "-c", "-o" });
        cc.setName(b.fmt("optimise part {d}", .{i}));
        exe.root_module.addObjectFile(cc.addOutputFileArg(b.fmt("{s}{d}.o", .{ name, i })));
        cc.addFileArg(dir.path(b, b.fmt("{d}.bc", .{i})));
    }
    return exe;
}
