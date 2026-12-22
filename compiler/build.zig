//! Zig 0.17.1. Use `zig build check` for analysis or `zig build test -Dfilter=ixtb`
//! for a focused run. Repeat -Dfilter to select the union of matching tests.
const std = @import("std");
const zig = @import("builtin").zig_version;

// Select before analysis so another Zig reports this line, not an API mismatch.
pub const build = if (zig.major == 0 and zig.minor == 17) buildBlaze else @compileError(std.fmt.comptimePrint(
    "blaze needs Zig 0.17.1, but this is {d}.{d}.{d}. Run `which -a zig` and put 0.17.1 first on PATH (~/.local/zig on the shared Mac).",
    .{ zig.major, zig.minor, zig.patch },
));

fn buildBlaze(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const strip = b.option(bool, "strip", "Strip debug information") orelse
        (optimize == .fast or optimize == .small);
    // Zig 0.17.1 aarch64-macos: -fno-llvm leaks until OOM.
    // -fincremental panics with TODO(MachO2): load archive.
    const filters = b.option([]const []const u8, "filter", "Test name substring (repeatable)") orelse &.{};

    const indexer = b.addExecutable(.{ .name = "library-index", .root_module = b.createModule(.{
        .root_source_file = b.path("src/library_index.zig"),
        .target = b.graph.host,
        .link_libc = true,
    }) });
    const index = b.addRunArtifact(indexer);
    for ([_][]const u8{ "num/mod.rs", "num/uint_macros.rs", "num/int_macros.rs", "intrinsics/mod.rs", "num/f32.rs", "num/f64.rs", "../../std/src/num/f32.rs", "../../std/src/num/f64.rs", "option.rs", "result.rs", "char/methods.rs", "slice/mod.rs" }) |file|
        index.addFileArg(b.path(b.fmt("../library/core/src/{s}", .{file})));
    const outlines = b.createModule(.{ .root_source_file = index.addOutputFileArg("outlines.zig") });

    const main = b.createModule(.{
        .root_source_file = b.path("src/main.zig"),
        .target = target,
        .optimize = optimize,
        .strip = strip,
        .link_libc = true,
    });
    main.addImport("outlines", outlines);
    const exe = b.addExecutable(.{ .name = "blaze", .root_module = main });
    b.installArtifact(exe);
    const run = b.addRunArtifact(exe);
    run.step.dependOn(b.getInstallStep());
    run.addPassthruArgs();
    b.step("run", "Run blaze CLI").dependOn(&run.step);

    const ladder = b.addExecutable(.{ .name = "blaze-ladder", .root_module = b.createModule(.{
        .root_source_file = b.path("src/ladder_main.zig"),
        .target = target,
        .optimize = .fast,
        .link_libc = true,
    }) });
    const climb = b.addRunArtifact(ladder);
    climb.addPassthruArgs();
    b.step("ladder", "Score the front end over a directory of crates (optimised)").dependOn(&climb.step);

    // Run by path inside the build-script sandbox; see src/rust/host/README.md.
    const probe = b.addExecutable(.{ .name = "blaze-rustc", .root_module = b.createModule(.{
        .root_source_file = b.path("src/host_rustc_main.zig"),
        .target = target,
        .optimize = .fast,
        .link_libc = true,
    }) });
    b.step("host-rustc", "Install the compiler probe that confined build scripts call").dependOn(&b.addInstallArtifact(probe, .{}).step);
    if (target.result.os.tag == .macos) {
        const worker = b.addExecutable(.{ .name = "blaze-host-worker", .root_module = b.createModule(.{ .target = target, .optimize = .fast, .link_libc = true }) });
        worker.root_module.addCSourceFile(.{ .file = b.path("src/rust/host/worker.c") });
        const scripts = b.addRunArtifact(ladder);
        scripts.addArg("--scripts");
        scripts.addPrefixedArtifactArg("--host-worker=", worker);
        scripts.addPrefixedArtifactArg("--host-rustc=", probe);
        scripts.addPassthruArgs();
        b.step("host-scripts", "Compile and run, confined, the build scripts a corpus needs").dependOn(&scripts.step);
    }

    // A single cached host step supplies both suites, including cross builds.
    const fetch = b.addRunArtifact(b.addExecutable(.{
        .name = "ripgrep-fixture",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ripgrep_fixture.zig"),
            .target = b.graph.host,
            .link_libc = true,
        }),
    }));
    const fixtures = b.addOptions();
    fixtures.addOptionPathUntracked("ripgrep_root", fetch.addOutputDirectoryArg2("ripgrep", .{}));
    const cargo_home = fetch.addOutputDirectoryArg2("cargo", .{});
    b.step("fixtures", "Fetch the pinned ripgrep tree and locked registry sources").dependOn(&fetch.step);

    // Compile steps without output consumers use -fno-emit-bin.
    const check = b.step("check", "Typecheck blaze and both test suites without linking");
    check.dependOn(&b.addExecutable(.{ .name = "blaze", .root_module = main }).step);
    check.dependOn(&b.addExecutable(.{ .name = "blaze-rustc", .root_module = probe.root_module }).step);
    // Everything a change needs before landing, in one parallel run.
    const gate = b.step("gate", "Format check, correctness tests, and Linux and Windows type checks");
    gate.dependOn(&b.addFmt(.{ .check = true, .paths = &.{ b.path("src"), b.path("build.zig"), b.path("test_runner.zig") } }).step);
    for ([_]std.Target.Query{
        .{ .cpu_arch = .x86_64, .os_tag = .linux, .abi = .gnu },
        .{ .cpu_arch = .aarch64, .os_tag = .linux, .abi = .gnu },
        .{ .cpu_arch = .x86_64, .os_tag = .windows, .abi = .gnu },
    }) |query| for ([_][]const u8{ "main", "all_tests" }) |root| {
        const foreign = b.createModule(.{
            .root_source_file = b.path(b.fmt("src/{s}.zig", .{root})),
            .target = b.resolveTargetQuery(query),
            .optimize = optimize,
            .link_libc = true,
        });
        foreign.addImport("outlines", outlines);
        foreign.addOptions("fixtures", fixtures);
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
            .target = target,
            .optimize = optimize,
            .strip = strip,
            .link_libc = true,
        });
        tests.addImport("outlines", outlines);
        tests.addOptions("fixtures", fixtures);
        check.dependOn(&b.addTest(.{ .name = name, .root_module = tests }).step);
        // Zig discovers tests in transitive imports too. Scope full runs by
        // namespace so shared code does not run hardware tests in the PR gate.
        const correctness = comptime std.mem.eql(u8, step, "test");
        const selected: []const []const u8 = if (filters.len != 0) filters else if (correctness) &.{
            "front.",             "front_tests.",     "climb.",                 "report.",              "backend_tests.",
            "e2e_tests.",         "store.daemon.",    "store.gh_fetch.",        "store.history_tests.", "store.item_",
            "store.store_tests.", "tier0.",           "fast.",                  "x86_64_tests.",        "ir.",
            "main.",              "codegen.aarch64.", "codegen.pe_coff_tests.", "lang.",                "cli.accel_wire.",
            "sema.",              "l1_frontier.",     "know.",                  "rust.",
        } else &.{ "accel.", "codegen.neon_kernels", "valid_store.", "store benchmark" };
        const binary = b.addTest(.{
            .name = name,
            .root_module = tests,
            .filters = selected,
            .test_runner = .{ .path = b.path("test_runner.zig"), .mode = .simple },
        });
        const runner = b.addRunArtifact(binary);
        runner.addDirectoryArg2(cargo_home, .{ .make_absolute = true });
        if (correctness) b.step("test-link", "Link the correctness suite without running it").dependOn(&binary.step);
        // Tests drive the installed CLI and projects on disk, which are not build inputs.
        runner.has_side_effects = true;
        // Timings need the machine to themselves.
        if (!correctness) runner.setEnvironmentVariable("BLAZE_TEST_JOBS", "1");
        if (correctness) {
            if (needsCli(b, filters)) runner.step.dependOn(b.getInstallStep());
        }
        if (correctness) gate.dependOn(&runner.step);
        b.step(step, description).dependOn(&runner.step);
    }
}

fn needsCli(b: *std.Build, filters: []const []const u8) bool {
    if (filters.len == 0) return true;
    // Match descriptions too (e.g. "JIT arena"). The CLI UX test also uses zig-out.
    inline for (.{ "lang/lang_tests", "e2e_tests/cli", "climb/tests", "e2e_tests/library" }) |suite| {
        const namespace = comptime blk: {
            var name = suite.*;
            for (&name) |*c| {
                if (c.* == '/') c.* = '.';
            }
            break :blk name;
        };
        const source = @embedFile("src/" ++ suite ++ ".zig");
        var lines = std.mem.tokenizeScalar(u8, source, '\n');
        while (lines.next()) |line| {
            const prefix = "test \"";
            if (!std.mem.startsWith(u8, line, prefix)) continue;
            const end = std.mem.findScalarLast(u8, line, '"') orelse return true;
            const description = line[prefix.len..end];
            const name = b.fmt("{s}.test.{s}", .{ &namespace, description });
            for (filters) |filter| if (std.mem.find(u8, name, filter) != null) return true;
        }
    }
    return false;
}
