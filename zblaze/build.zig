//! Zig `0.17.1` Native Build Graph for `zblaze`.
//!
//! - `zig build [-Doptimize=ReleaseFast]` builds `zig-out/bin/zblaze`.
//! - `zig build test` runs ALL unit & end-to-end suites:
//!     1. `src/front_tests.zig`   (CAS, SIMD BLAKE3, Lexer, Parser, Macros, Manifests, Ripgrep 105 files)
//!     2. `src/backend_tests.zig` (Braun SSA, aegraph opt, AArch64, MAP_JIT, Mach-O, SFI, 10k bench)
//!     3. `src/e2e_tests.zig`     (Real Rust -> Sema -> SSA -> ARM64 MAP_JIT / Mach-O / SFI / Ripgrep)

const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});

    const exe = b.addExecutable(.{
        .name = "zblaze",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/main.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    b.installArtifact(exe);

    const run_step = b.step("run", "Run zblaze CLI");
    const run_cmd = b.addRunArtifact(exe);
    run_step.dependOn(&run_cmd.step);
    run_cmd.step.dependOn(b.getInstallStep());
    run_cmd.addPassthruArgs();

    const front_tests = b.addTest(.{
        .name = "front_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/front_tests.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_front_tests = b.addRunArtifact(front_tests);

    const backend_tests = b.addTest(.{
        .name = "backend_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/backend_tests.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_backend_tests = b.addRunArtifact(backend_tests);

    const e2e_tests = b.addTest(.{
        .name = "e2e_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/e2e_tests.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_e2e_tests = b.addRunArtifact(e2e_tests);

    const test_step = b.step("test", "Run all zblaze unit & live Apple Silicon E2E tests");
    test_step.dependOn(&run_front_tests.step);
    test_step.dependOn(&run_backend_tests.step);
    test_step.dependOn(&run_e2e_tests.step);
}
