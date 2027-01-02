//! Zig 0.17.1. Use `zig build check` for analysis or `zig build test -Dfilter=ixtb`
//! for a focused run. Repeat -Dfilter to select the union of matching tests.
const std = @import("std");
const zig = @import("builtin").zig_version;
const Build = std.Build;
const mem = std.mem;

// Select before analysis so another Zig reports this line, not an API mismatch.
pub const build = if (zig.major == 0 and zig.minor == 17) buildBlaze else @compileError(std.fmt.comptimePrint(
    "blaze needs Zig 0.17.1, but this is {d}.{d}.{d}. Run `which -a zig` and put 0.17.1 first on PATH (~/.local/zig on the shared Mac).",
    .{ zig.major, zig.minor, zig.patch },
));

fn buildBlaze(b: *Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const strip = b.option(bool, "strip", "Strip debug information") orelse
        (optimize == .fast or optimize == .small);
    // Zig 0.17.1 aarch64-macos: -fno-llvm leaks until OOM.
    // -fincremental panics with TODO(MachO2): load archive.
    const filters = b.option([]const []const u8, "filter", "Test name substring (repeatable)") orelse &.{};

    // The digests that name store entries; it reads the whole tree, so it always runs.
    const digests = b.addRunArtifact(b.addExecutable(.{
        .name = "sources",
        .root_module = b.createModule(.{ .root_source_file = b.path("sources.zig"), .target = b.graph.host }),
    }));
    digests.addDirectoryArg(b.path("src"));
    const digest_file = digests.addOutputFileArg("sources.zig");
    digests.addArg(b.option([]const u8, "version", "The release's version, which blaze --version prints") orelse
        "0.0.0-dev");
    if (b.option(bool, "keep-bounds", "Keep proved subscript assertions for differential runs") orelse false) {
        digests.addArg("--keep-bounds");
    }
    digests.has_side_effects = true;
    const sources: Build.Module.Import = .{
        .name = "sources",
        .module = b.createModule(.{ .root_source_file = digest_file }),
    };

    const main = b.createModule(.{
        .root_source_file = b.path("src/main.zig"),
        .imports = &.{sources},
        .target = target,
        .optimize = optimize,
        .strip = strip,
        .link_libc = true,
    });
    const exe = b.addExecutable(.{ .name = "blaze", .root_module = main });
    claim(exe, 11);
    exe.stack_size = stack_bytes;
    b.installArtifact(exe);
    const run = b.addRunArtifact(exe);
    run.step.dependOn(b.getInstallStep());
    run.addPassthruArgs();
    b.step("run", "Run blaze CLI").dependOn(&run.step);
    if (target.result.os.tag == .macos or target.result.os.tag == .linux) liveHostTest(b, target, sources, exe);

    // Unoptimised builds in 20 s and runs the library in 15 s, so an edit is judged with it.
    // Rounds use the checked optimised one. Never .fast: it scored freed memory.
    const dev = ladderTool(b, target, sources, "blaze-ladder-dev", .debug, null);
    const dev_step = b.step("ladder-dev", "Install the unoptimised ladder");
    dev_step.dependOn(&b.addInstallArtifact(dev, .{}).step);
    const try_ = b.addRunArtifact(dev);
    const try_step = b.step("ladder", "Score the front end over a directory of crates");
    try_step.dependOn(&try_.step);
    const split = b.addExecutable(.{
        .name = "split",
        .root_module = b.createModule(.{
            .root_source_file = b.path("tools/split/main.zig"),
            .target = b.graph.host,
            .optimize = .safe,
        }),
    });
    const zig_lib = b.addExecutable(.{
        .name = "zig-lib",
        .root_module = b.createModule(.{
            .root_source_file = b.path("tools/zig_lib/main.zig"),
            .target = b.graph.host,
            .optimize = .safe,
        }),
    });
    const lib = zigLib(b, zig_lib);
    // One LLVM thread needs 2 min for it.
    const ladder = if (target.result.os.tag == .macos)
        splitTool(b, target, digest_file, split, lib, "blaze-ladder", "src/ladder_main.zig")
    else
        ladderTool(b, target, sources, "blaze-ladder", .safe, lib);
    const score_step = b.step("ladder-score", "Install the optimised, checked ladder that dev round runs");
    score_step.dependOn(&b.addInstallArtifact(ladder, .{}).step);
    const user = if (target.result.os.tag == .macos)
        splitTool(b, target, digest_file, split, lib, "blaze-user", "src/main.zig")
    else
        b.addExecutable(.{
            .name = "blaze-user",
            .zig_lib_dir = lib,
            .root_module = b.createModule(.{
                .root_source_file = b.path("src/main.zig"),
                .imports = &.{sources},
                .target = target,
                .optimize = .safe,
                .link_libc = true,
            }),
        });
    // Compile steps without output consumers use -fno-emit-bin.
    const check_all = b.step("check", "Typecheck the compiler and test its tools");
    const check = b.step(
        "check-native",
        "Typecheck blaze, the programs that scripts run in, and both test suites without linking",
    );
    const tools_check = b.step("quick-tools", "Check the maintainer and release tools");
    check_all.dependOn(check);
    check_all.dependOn(tools_check);
    confining(b, check, sources, target, optimize);
    const user_step = b.step(
        "user",
        "Install the optimised, checked blaze that dev commands judges, with the tools that confine scripts",
    );
    user_step.dependOn(&b.addInstallArtifact(user, .{}).step);

    // What a script needs of Blaze lies beside it. The big two are unoptimised here: the one script compiles no C.
    const usable = b.addWriteFiles();
    const asked = usable.addCopyFile(exe.getEmittedBin(), exe.out_filename);
    if (target.result.os.tag == .macos or target.result.os.tag == .linux or target.result.os.tag == .windows) {
        const mac = target.result.os.tag == .macos;
        const win = target.result.os.tag == .windows;
        // The bytes of the worker, the shim and the two libraries are in the names of what scripts and macros gave.
        // Symbols hold the checkout's path and numbers that change with unrelated code, so none has any.
        const worker = if (mac)
            b.addExecutable(.{
                .name = "blaze-host-worker",
                .root_module = b.createModule(.{
                    .target = target,
                    .optimize = .fast,
                    .link_libc = true,
                    .strip = true,
                }),
            })
        else
            b.addExecutable(.{
                .name = "blaze-host-worker",
                .root_module = b.createModule(.{
                    .root_source_file = b.path(if (win)
                        "src/windows_worker_main.zig"
                    else
                        "src/rust/host/linux_worker.zig"),
                    .target = target,
                    .optimize = .safe,
                    .link_libc = if (win) true else null,
                    .strip = true,
                }),
            });
        if (mac) worker.root_module.addCSourceFile(.{ .file = b.path("src/rust/host/worker.c") });
        const tools = b.step(
            "host-scripts",
            "Install the optimised ladder with the worker and the tool shim it needs for --scripts",
        );
        // Runs inside the build-script sandbox; see src/rust/host/README.md.
        // It compiles programs, so an unoptimised one takes minutes for each.
        const shim = b.addExecutable(.{
            .name = "blaze-host-tool",
            .root_module = b.createModule(.{
                .root_source_file = b.path("src/host_tool_main.zig"),
                .imports = &.{sources},
                .target = target,
                .optimize = .safe,
                .link_libc = true,
                .strip = true,
            }),
        });
        tools.dependOn(&b.addInstallArtifact(ladder, .{}).step);
        _ = usable.addCopyFile(worker.getEmittedBin(), worker.out_filename);
        const fixture = b.step("host-fixture", "Install the command shim and macro library for dev host");
        for ([_]*Build.Step.Compile{ worker, shim }) |tool| {
            const put = b.addInstallArtifact(tool, .{});
            if (tool == shim) fixture.dependOn(&put.step);
            tools.dependOn(&put.step);
            user_step.dependOn(&put.step);
        }
        // Beside the programs, where --scripts and blaze look for them.
        const macros = b.addLibrary(.{
            .name = "blaze-macro-host",
            .linkage = .dynamic,
            .root_module = b.createModule(.{
                .root_source_file = b.path("src/macro_host_main.zig"),
                .imports = &.{sources},
                .target = target,
                .optimize = .safe,
                .link_libc = true,
                .strip = true,
            }),
        });
        if (mac) macros.root_module.addCSourceFile(.{ .file = b.path("src/rust/host/macro_parents.c") });
        const quick_shim = b.addExecutable(.{
            .name = "blaze-host-tool",
            .root_module = b.createModule(.{
                .root_source_file = b.path("src/host_tool_main.zig"),
                .imports = &.{sources},
                .target = target,
                .optimize = .debug,
                .link_libc = true,
            }),
        });
        const quick_macros = b.addLibrary(.{
            .name = "blaze-macro-host",
            .linkage = .dynamic,
            .root_module = b.createModule(.{
                .root_source_file = b.path("src/macro_host_main.zig"),
                .imports = &.{sources},
                .target = target,
                .optimize = .debug,
                .link_libc = true,
            }),
        });
        if (mac) quick_macros.root_module.addCSourceFile(.{ .file = b.path("src/rust/host/macro_parents.c") });
        for ([_]*Build.Step.Compile{ quick_shim, quick_macros }) |part| {
            _ = usable.addCopyFile(part.getEmittedBin(), part.out_filename);
        }
        const beside = b.addInstallArtifact(macros, .{ .dest_dir = .{ .override = .bin } });
        fixture.dependOn(&beside.step);
        tools.dependOn(&beside.step);
        user_step.dependOn(&beside.step);
        // A changed bridge needs a new library but no script again, so a score brings its own.
        score_step.dependOn(&beside.step);
        // Loaded into each script, so it holds nothing but its own few functions.
        if (!win) {
            const parents = b.addLibrary(.{
                .name = "blaze-host-parents",
                .linkage = .dynamic,
                .root_module = b.createModule(.{
                    .target = target,
                    .optimize = .fast,
                    .link_libc = true,
                    .strip = true,
                }),
            });
            parents.root_module.addCSourceFile(.{
                .file = b.path(if (mac) "src/rust/host/parents.c" else "src/rust/host/linux_shells.c"),
            });
            _ = usable.addCopyFile(parents.getEmittedBin(), parents.out_filename);
            const loaded = b.addInstallArtifact(parents, .{ .dest_dir = .{ .override = .bin } });
            tools.dependOn(&loaded.step);
            user_step.dependOn(&loaded.step);
        }
        b.step("host-macros", "Install the library that macro programs open").dependOn(&beside.step);
    }

    try_.addPassthruArgs();

    const release = releaseTool(b, b.graph.host);
    const releasing = b.addRunArtifact(b.addExecutable(.{ .name = "release", .root_module = release }));
    releasing.setCwd(b.path("."));
    releasing.has_side_effects = true;
    releasing.addPassthruArgs();
    b.step("release", "Make or test what a release holds").dependOn(&releasing.step);

    // One conversation with the real program.
    const talk = b.createModule(.{ .root_source_file = b.path("tools/mcp/main.zig"), .target = b.graph.host });
    const talker = b.addExecutable(.{ .name = "mcp", .root_module = talk });
    const talking = b.addRunArtifact(talker);
    const given = b.option(
        []const u8,
        "blaze",
        "The program that test-mcp and test-first-cell talk to, in place of building one",
    );
    if (given) |path| talking.addArg(path) else talking.addArtifactArg(exe);
    _ = talking.addOutputDirectoryArg("asked");
    talking.has_side_effects = true;
    b.step("test-mcp", "Talk to blaze mcp as an agent does").dependOn(&talking.step);
    const starting = b.addRunArtifact(talker);
    if (given) |path| starting.addArg(path) else starting.addArtifactArg(exe);
    _ = starting.addOutputDirectoryArg("started");
    starting.addArg("first");
    starting.has_side_effects = true;
    b.step(
        "test-first-cell",
        "Give a published blaze a cell as its first command, in an empty home folder",
    ).dependOn(&starting.step);
    const greeting = b.addRunArtifact(talker);
    greeting.addArtifactArg(exe);
    _ = greeting.addOutputDirectoryArg("greeted");
    greeting.addArg("few");
    greeting.has_side_effects = true;
    check.dependOn(&talker.step);

    // What "main works" means: works.yml runs it on main.
    const works = b.createModule(.{ .root_source_file = b.path("tools/works/main.zig"), .target = b.graph.host });
    const working = b.addRunArtifact(b.addExecutable(.{ .name = "works", .root_module = works }));
    working.addFileArg(asked);
    _ = working.addOutputDirectoryArg("works");
    working.addDirectoryArg(b.path("."));
    working.has_side_effects = true;
    b.step("works", "Ask blaze for three cells, a program and a package of each kind").dependOn(&working.step);
    check.dependOn(&b.addExecutable(.{ .name = "works", .root_module = works }).step);

    const dev_tests = devTool(b, target, &.{ dev_step, try_step, score_step, user_step, tools_check });
    tools_check.dependOn(dev_tests);
    // Fail on stale manifests and import violations before typechecking large roots.
    const structure = b.step("structure", "Check source lists and import layers without building the compiler");
    const cli_check = b.addExecutable(.{ .name = "blaze", .root_module = main });
    cli_check.step.dependOn(structure);
    check.dependOn(&cli_check.step);
    // Converts Zig to Blaze: `-- convert src --out=DIR`, `-- count src`, `-- compare tools/to_blaze/cases --out=DIR --blaze=PROGRAM`.
    const to_blaze = b.createModule(.{
        .root_source_file = b.path("tools/to_blaze/main.zig"),
        .target = target,
        .optimize = optimize,
    });
    const converted = b.addRunArtifact(b.addExecutable(.{ .name = "to_blaze", .root_module = to_blaze }));
    converted.addPrefixedFileArg("--zig=", .{ .cwd_relative = b.graph.zig_exe });
    converted.addPassthruArgs();
    b.step("to-blaze", "Convert Zig to Blaze").dependOn(&converted.step);
    const converter_tests = b.addTest(.{ .name = "to_blaze", .root_module = to_blaze });
    check.dependOn(&converter_tests.step);
    const split_tests = b.addTest(.{ .name = "split", .root_module = split.root_module });
    tools_check.dependOn(&b.addRunArtifact(split_tests).step);
    tools_check.dependOn(&b.addRunArtifact(b.addTest(.{ .name = "release", .root_module = release })).step);
    tools_check.dependOn(&b.addRunArtifact(b.addTest(.{ .name = "zig-lib", .root_module = zig_lib.root_module })).step);
    // The order of the parts; it reads the whole tree, so it always runs.
    const layers = b.addRunArtifact(b.addExecutable(.{
        .name = "layers",
        .root_module = b.createModule(.{ .root_source_file = b.path("layers.zig"), .target = b.graph.host }),
    }));
    layers.addDirectoryArg(b.path("src"));
    layers.has_side_effects = true;
    structure.dependOn(&layers.step);
    for ([_][]const u8{ "layers", "lists", "sources", "test_runner" }) |name| {
        const root = b.createModule(.{ .root_source_file = b.path(b.fmt("{s}.zig", .{name})), .target = b.graph.host });
        check.dependOn(&b.addRunArtifact(b.addTest(.{ .name = name, .root_module = root })).step);
    }
    const lists = b.addRunArtifact(b.addExecutable(.{
        .name = "lists",
        .root_module = b.createModule(.{ .root_source_file = b.path("lists.zig"), .target = b.graph.host }),
    }));
    lists.addDirectoryArg(b.path("src"));
    lists.has_side_effects = true;
    structure.dependOn(&lists.step);
    // main runs the tests after the merge, so a change waits only for this.
    const quick_all = b.step("quick", "Run every pull request check");
    const quick = b.step("quick-native", "Layers, native type checks and cache and generated smoke tests");
    const cross = b.step("quick-cross", "Typecheck the compiler, tests and tools for every other system");
    for ([_]*Build.Step{ quick, tools_check, cross }) |part| quick_all.dependOn(part);
    quick.dependOn(check);
    quick.dependOn(&b.addRunArtifact(converter_tests).step);
    const gate = b.step("gate", "Everything that quick checks, and the correctness tests");
    gate.dependOn(quick_all);
    const systems = [_]std.Target.Query{
        .{ .cpu_arch = .x86_64, .os_tag = .linux, .abi = .gnu },
        .{ .cpu_arch = .aarch64, .os_tag = .linux, .abi = .gnu },
        .{ .cpu_arch = .x86_64, .os_tag = .windows, .abi = .gnu },
    };
    for (systems) |query| confining(b, cross, sources, b.resolveTargetQuery(query), optimize);
    // Its lists differ by system, so an error in one can hide from the others.
    for (systems) |query| {
        cross.dependOn(&b.addExecutable(.{
            .name = "release",
            .root_module = releaseTool(b, b.resolveTargetQuery(query)),
        }).step);
    }
    for (systems) |query| {
        for ([_][]const u8{ "main", "all_tests" }) |root| {
            const foreign = b.createModule(.{
                .root_source_file = b.path(b.fmt("src/{s}.zig", .{root})),
                .imports = &.{sources},
                .target = b.resolveTargetQuery(query),
                .optimize = optimize,
                .link_libc = true,
            });
            const compile = if (mem.eql(u8, root, "main"))
                b.addExecutable(.{ .name = "blaze", .root_module = foreign })
            else
                b.addTest(.{ .name = root, .root_module = foreign });
            cross.dependOn(&compile.step);
        }
    }
    inline for (.{
        .{ "test", "all_tests", "Run compiler correctness tests" },
        .{ "test-ir", "ir_tests", "Run the tests of the optimizer alone, a part of test" },
        .{ "test-codegen", "codegen_tests", "Run the tests of the optimizer and the code generators, a part of test" },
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
        if (target.result.os.tag == .linux and target.result.cpu.arch == .x86_64)
            tests.addCSourceFile(.{ .file = b.path("src/rust/code/variadic_caller.c") });
        const correctness = comptime mem.eql(u8, step, "test");
        const bench = comptime mem.eql(u8, step, "test-bench");
        if (correctness or bench) {
            const suite_check = b.addTest(.{ .name = name, .root_module = tests });
            suite_check.step.dependOn(structure);
            check.dependOn(&suite_check.step);
        }
        const run_step = b.step(step, description);
        // The integration checks build a second copy of the compiler. CI can run them
        // independently even on a runner that cannot fit both compiles in memory.
        const suite_step = if (correctness) b.step("test-suite", "Run the compiler test binary") else run_step;
        if (correctness) run_step.dependOn(suite_step);
        // Zig discovers fuzz targets through its server protocol. Our parallel runner
        // speaks a different protocol and replays the corpus in ordinary runs.
        if (correctness) {
            // A new backend can typecheck and still disagree with package selection
            // or the scorer about which targets are supported.
            const targets = b.addTest(.{
                .name = "targets",
                .root_module = tests,
                .filters = &.{ "rust.package.cfg.test.", "ladder.system.test." },
            });
            cross.dependOn(&b.addRunArtifact(targets).step);
            const swarm = b.addTest(.{ .name = "swarm", .root_module = tests, .filters = &.{"test.swarm "} });
            claim(swarm, 5);
            swarm.stack_size = stack_bytes;
            const replay = b.addRunArtifact(swarm);
            quick.dependOn(&replay.step);
            // The full test-suite already replays the corpus. Only quick needs
            // a separate filtered binary because it does not run that suite.
            const tools = b.step("test-tools", "Run the MCP conversation and maintainer tests");
            tools.dependOn(&greeting.step);
            tools.dependOn(dev_tests);
            if (filters.len == 0) run_step.dependOn(tools);
            const simulation = "rust.world cache simulation";
            const smoke = b.addTest(.{
                .name = "cache-smoke",
                .root_module = tests,
                .filters = &.{simulation},
                .test_runner = .{ .path = b.path("test_runner.zig"), .mode = .simple },
            });
            smoke.stack_size = stack_bytes;
            const smoke_run = b.addRunArtifact(smoke);
            smoke_run.addArg("--one=" ++ simulation);
            smoke_run.setEnvironmentVariable("BLAZE_EDIT_FUEL", "8");
            smoke_run.setEnvironmentVariable("BLAZE_SEED", "5087");
            quick.dependOn(&smoke_run.step);
        }
        // Without a filter test_runner.zig leaves the hardware tests out.
        const selected: []const []const u8 = if (filters.len != 0 or !bench)
            filters
        else
            &.{ "accel.", "codegen.sfi.", "store benchmark" };
        const binary = b.addTest(.{
            .name = name,
            .root_module = tests,
            .filters = selected,
            .test_runner = .{ .path = b.path("test_runner.zig"), .mode = .simple },
        });
        binary.stack_size = stack_bytes;
        claim(binary, 15);
        // Compiled code calls routines that a test exports, and finds them with dlsym. ELF hides them from it
        // otherwise.
        binary.rdynamic = true;
        const runner = b.addRunArtifact(binary);
        if (correctness) {
            if (b.option([]const u8, "shard", "Run part I/N of the selected compiler tests (1-based)")) |part|
                runner.addArg(b.fmt("--shard={s}", .{part}));
        }
        if (correctness) b.step("test-link", "Link the correctness suite without running it").dependOn(&binary.step);
        runner.has_side_effects = true;
        for (selected) |filter| runner.addArg(b.fmt("--filter={s}", .{filter}));
        // Timings need the machine to themselves.
        if (bench) runner.setEnvironmentVariable("BLAZE_TEST_JOBS", "1");
        if (correctness) gate.dependOn(&runner.step);
        suite_step.dependOn(&runner.step);
        if (correctness and filters.len == 0) binary.step.dependOn(structure);
    }
}

fn liveHostTest(b: *Build, target: Build.ResolvedTarget, sources: Build.Module.Import, exe: *Build.Step.Compile) void {
    const driver = b.createModule(.{
        .root_source_file = b.path("src/live_host_test.zig"),
        .target = target,
        .imports = &.{sources},
        .link_libc = true,
    });
    const run = b.addRunArtifact(b.addExecutable(.{ .name = "live-host-test", .root_module = driver }));
    run.addArtifactArg2(exe, .{ .make_absolute = true });
    const Fixture = enum { first, fail, crash, loop, increment, killed, forks, threads };
    for ([_]Fixture{ .first, .fail, .crash, .loop, .increment, .killed, .forks, .threads }) |which| {
        const module = b.createModule(.{
            .root_source_file = b.path("test/live_cell.zig"),
            .target = target,
            .optimize = .small,
            .link_libc = true,
        });
        const options = b.addOptions();
        options.addOption(Fixture, "which", which);
        module.addOptions("fixture", options);
        const lib = b.addLibrary(.{
            .name = b.fmt("cell-{s}", .{@tagName(which)}),
            .linkage = .dynamic,
            .root_module = module,
        });
        run.addArtifactArg2(lib, .{ .make_absolute = true });
        if (which == .increment) {
            const copies = b.addWriteFiles();
            for (0..10) |i| {
                run.addFileArg2(copies.addCopyFile(
                    lib.getEmittedBin(),
                    b.fmt("increment-{d}", .{i}),
                ), .{ .make_absolute = true });
            }
        }
    }
    b.step("test-live-host", "Exercise REPL cells in a confined Blaze process").dependOn(&run.step);
}

/// Says that a step needs up to so many gigabytes, so that Zig starts it only beside steps that leave them. On Linux
/// for arm64 LLVM compiles the tests without optimization in 13 and `blaze` in 9, and a runner of CI has 16. Elsewhere
/// Zig's own generator does it in 3, and no claim is made: a machine that has less than a step claims refuses the
/// build.
fn claim(step: *Build.Step.Compile, gigabytes: u64) void {
    const target = step.root_module.resolved_target.?.result;
    if (target.os.tag == .linux and target.cpu.arch == .aarch64 and (step.root_module.optimize orelse .debug) == .debug)
        step.step.max_rss = gigabytes * 1000 * 1000 * 1000;
}

/// The maintainer's tools, in compiler/tools/bin of the checkout. `users` bring them along, so that a new checkout has
/// them after its first build. Returns the step that runs their tests.
fn devTool(b: *Build, target: Build.ResolvedTarget, users: []const *Build.Step) *Build.Step {
    const root = b.path("tools/dev/main.zig");
    const host = b.createModule(.{
        .root_source_file = root,
        .target = b.graph.host,
        .optimize = .safe,
        .link_libc = true,
    });
    host.addImport(
        "rust_lexer",
        b.createModule(.{ .root_source_file = b.path("src/dev_lexer.zig"), .target = b.graph.host }),
    );
    host.addImport(
        "sample_report",
        b.createModule(.{ .root_source_file = b.path("src/project/sample_report.zig"), .target = b.graph.host }),
    );
    const exe = b.addExecutable(.{ .name = "dev", .root_module = host });
    const put = b.addUpdateSourceFiles();
    const windows = b.graph.host.result.os.tag == .windows;
    // A program that runs cannot be replaced there, and no build waits for a slot.
    put.addCopyFileToSource(exe.getEmittedBin(), if (windows) "tools/bin/dev.exe" else "tools/bin/dev");
    if (!windows) put.addCopyFileToSource(exe.getEmittedBin(), "tools/bin/zig");
    if (b.graph.host.result.os.tag == .macos and b.graph.host.result.cpu.arch == .aarch64) {
        // `dev asm-diff --run` has the system load it into the program that it measures.
        const sampler = b.addLibrary(.{
            .name = "dev-sampler",
            .linkage = .dynamic,
            .root_module = b.createModule(.{
                .root_source_file = b.path("tools/dev/asm_sampler.zig"),
                .target = b.graph.host,
                .optimize = .fast,
                .link_libc = true,
            }),
        });
        put.addCopyFileToSource(sampler.getEmittedBin(), "tools/bin/libdev-sampler.dylib");
    }
    b.step("dev", "Install the maintainer's tools in compiler/tools/bin").dependOn(&put.step);
    if (!windows) for (users) |user| user.dependOn(&put.step);
    const tests = b.addRunArtifact(b.addTest(.{ .name = "dev", .root_module = host }));
    const there = b.createModule(.{ .root_source_file = root, .target = target, .link_libc = true });
    there.addImport(
        "rust_lexer",
        b.createModule(.{ .root_source_file = b.path("src/dev_lexer.zig"), .target = target }),
    );
    there.addImport(
        "sample_report",
        b.createModule(.{ .root_source_file = b.path("src/project/sample_report.zig"), .target = target }),
    );
    tests.step.dependOn(&b.addExecutable(.{ .name = "dev", .root_module = there }).step);
    const rules = b.addRunArtifact(exe);
    rules.addPrefixedDirectoryArg("--root=", b.path(".."));
    rules.addArg("rules");
    // It reads the whole checkout.
    rules.has_side_effects = true;
    tests.step.dependOn(&rules.step);
    // What it accepts, `zig fmt --check` accepts too.
    const tidy = b.addRunArtifact(exe);
    tidy.addPrefixedDirectoryArg("--root=", b.path(".."));
    tidy.addArgs(&.{ "tidy", "--check" });
    tidy.has_side_effects = true;
    tests.step.dependOn(&tidy.step);
    return &tests.step;
}

/// Of a first thread: src/fast/work_pool.zig says why.
const stack_bytes = 256 * 1024 * 1024;

fn ladderTool(
    b: *Build,
    target: Build.ResolvedTarget,
    sources: Build.Module.Import,
    name: []const u8,
    optimize: std.builtin.OptimizeMode,
    lib: ?Build.LazyPath,
) *Build.Step.Compile {
    const exe = b.addExecutable(.{ .name = name, .zig_lib_dir = lib, .root_module = b.createModule(.{
        .root_source_file = b.path("src/ladder_main.zig"),
        .imports = &.{sources},
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    }) });
    exe.stack_size = stack_bytes;
    return exe;
}

/// Zig's library with a limit to how much memory a checked build fills. See tools/zig_lib. Null, for the library
/// itself, on Windows: a link takes a privilege there.
fn zigLib(b: *Build, tool: *Build.Step.Compile) ?Build.LazyPath {
    if (b.graph.host.result.os.tag == .windows) return null;
    const run = b.addRunArtifact(tool);
    run.addDirectoryArg(.zig_lib);
    run.addFileArg(.{ .relative = .{ .base = .zig_lib, .sub_path = "std/mem/Allocator.zig" } });
    return run.addOutputDirectoryArg("lib");
}

/// The same program as one of .safe, with LLVM at work on all parts at once. See tools/split.
fn splitTool(
    b: *Build,
    target: Build.ResolvedTarget,
    digests: Build.LazyPath,
    split: *Build.Step.Compile,
    lib: ?Build.LazyPath,
    name: []const u8,
    root: []const u8,
) *Build.Step.Compile {
    const triple = target.query.zigTriple(b.allocator) catch @panic("OOM");
    // Without a program to write, Zig stops before LLVM, 5 s in. It writes the module only when its own cache has no
    // answer, so the cache is a new directory each time.
    const front = b.addSystemCommand(&.{
        b.graph.zig_exe, "build-exe", "-Osafe", "-lc", "-fno-emit-bin", "-target",
        triple,
    });
    front.addArgs(&.{ "--dep", "sources" });
    front.addPrefixedFileArg("-Mroot=", b.path(root));
    front.addPrefixedFileArg("-Msources=", digests);
    if (lib) |l| {
        front.addArg("--zig-lib-dir");
        front.addDirectoryArg(l);
    }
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
    const exe = b.addExecutable(.{
        .name = name,
        .root_module = b.createModule(.{ .target = target, .optimize = .safe, .link_libc = true }),
    });
    exe.link_gc_sections = true;
    exe.stack_size = stack_bytes;
    for (0..parts) |i| {
        // The module names the processor's features itself.
        const cc = b.addSystemCommand(&.{
            b.graph.zig_exe, "cc",   "-O3", "-Wno-override-module",
            "-target",       triple, "-c",  "-o",
        });
        cc.setName(b.fmt("optimise part {d}", .{i}));
        exe.root_module.addObjectFile(cc.addOutputFileArg(b.fmt("{s}{d}.o", .{ name, i })));
        cc.addFileArg(dir.path(b, b.fmt("{d}.bc", .{i})));
    }
    return exe;
}

/// Type checks what a script and a macro run in, which no other program holds. These steps are apart from those that `user`
/// installs, because one with a user of its output is also linked.
fn confining(
    b: *Build,
    step: *Build.Step,
    sources: Build.Module.Import,
    target: Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
) void {
    const os = target.result.os.tag;
    step.dependOn(&b.addExecutable(.{
        .name = "host_tool_main",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/host_tool_main.zig"),
            .imports = &.{sources},
            .target = target,
            .optimize = optimize,
            .link_libc = true,
        }),
    }).step);
    step.dependOn(&b.addLibrary(.{
        .name = "macro_host_main",
        .linkage = .dynamic,
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/macro_host_main.zig"),
            .imports = &.{sources},
            .target = target,
            .optimize = optimize,
            .link_libc = true,
        }),
    }).step);
    // That of macOS is worker.c.
    if (os == .linux) {
        step.dependOn(&b.addExecutable(.{
            .name = "linux_worker",
            .root_module = b.createModule(.{
                .root_source_file = b.path("src/rust/host/linux_worker.zig"),
                .target = target,
                .optimize = optimize,
            }),
        }).step);
    }
    if (os == .windows) {
        step.dependOn(&b.addExecutable(.{
            .name = "windows_worker",
            .root_module = b.createModule(.{
                .root_source_file = b.path("src/windows_worker_main.zig"),
                .target = target,
                .optimize = optimize,
                .link_libc = true,
            }),
        }).step);
    }
}

fn releaseTool(b: *Build, target: Build.ResolvedTarget) *Build.Module {
    return b.createModule(.{
        .root_source_file = b.path("tools/release/main.zig"),
        .target = target,
        .optimize = .safe,
        .imports = &.{
            .{ .name = "pins", .module = b.createModule(.{ .root_source_file = releasePins(b), .target = target }) },
            .{ .name = "library.patch", .module = b.createModule(.{ .root_source_file = b.path("library.patch") }) },
        },
    });
}

// A merge can leave the two generated hashes in conflict before release can run.
fn releasePins(b: *Build) Build.LazyPath {
    const name = "src/store/pins.zig";
    b.dependOnFileContents(b.path(name));
    const text = std.Io.Dir.cwd().readFileAlloc(b.graph.io, name, b.allocator, .unlimited) catch return b.path(name);
    if (mem.find(u8, text, "<<<<<<<") == null) return b.path(name);
    return b.addSystemCommand(&.{
        "git",
        "show",
        "HEAD:compiler/src/store/pins.zig",
    }).captureStdOut(.{ .basename = "pins.zig" });
}
