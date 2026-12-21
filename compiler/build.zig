//! Zig `0.17.1` Native Build Graph for `blaze`.
//!
//! - `zig build [-Doptimize=ReleaseFast]` builds `zig-out/bin/blaze`.
//! - `zig build test` runs ALL unit & end-to-end suites:
//!     1. `src/front_tests.zig`   (CAS, SIMD BLAKE3, Lexer, Parser, Macros, Manifests, Ripgrep 105 files)
//!     2. `src/backend_tests.zig` (Braun SSA, aegraph opt, AArch64, MAP_JIT, Mach-O, SFI, 10k bench)
//!     3. `src/e2e_tests.zig`     (Real Rust -> Sema -> SSA -> ARM64 MAP_JIT / Mach-O / SFI / Ripgrep)

const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});

    const exe = b.addExecutable(.{
        .name = "blaze",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/main.zig"),
            .link_libc = true,
            .target = target,
            .optimize = optimize,
        }),
    });
    b.installArtifact(exe);

    const run_step = b.step("run", "Run blaze CLI");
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

    const climb_tests = b.addTest(.{
        .name = "climb_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/climb_tests.zig"),
            .target = target,
            .link_libc = true,
            .optimize = optimize,
        }),
    });
    const run_climb_tests = b.addRunArtifact(climb_tests);

    const report_tests = b.addTest(.{
        .name = "report_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/report/report_tests.zig"),
            .target = target,
            .link_libc = true,
            .optimize = optimize,
        }),
    });
    const run_report_tests = b.addRunArtifact(report_tests);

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
            .link_libc = true,
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_e2e_tests = b.addRunArtifact(e2e_tests);

    const store_tests = b.addTest(.{
        .name = "store_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/store/store_tests.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_store_tests = b.addRunArtifact(store_tests);

    const gh_fetch_tests = b.addTest(.{
        .name = "gh_fetch_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/store/gh_fetch.zig"),
            .target = target,
            .optimize = optimize,
            .link_libc = true,
        }),
    });
    const run_gh_fetch_tests = b.addRunArtifact(gh_fetch_tests);

    const tier0_tests = b.addTest(.{
        .name = "tier0_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/tier0/tier0_tests.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_tier0_tests = b.addRunArtifact(tier0_tests);

    const fast_tests = b.addTest(.{
        .name = "fast_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/fast/fast_tests.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_fast_tests = b.addRunArtifact(fast_tests);

    const ood_tests = b.addTest(.{
        .name = "ood_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ood/ood_tests.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_ood_tests = b.addRunArtifact(ood_tests);

    const pgo_tier_up_tests = b.addTest(.{
        .name = "pgo_tier_up_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ood/pgo_tier_up_tests.zig"),
            .link_libc = true,
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_pgo_tier_up_tests = b.addRunArtifact(pgo_tier_up_tests);

    const ood_lazy_speculative_tests = b.addTest(.{
        .name = "ood_lazy_speculative_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ood/lazy_speculative.zig"),
            .link_libc = true,
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_ood_lazy_speculative_tests = b.addRunArtifact(ood_lazy_speculative_tests);

    const ood_ssa_futamura_tests = b.addTest(.{
        .name = "ood_ssa_futamura_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ood/ssa_futamura_tests.zig"),
            .link_libc = true,
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_ood_ssa_futamura_tests = b.addRunArtifact(ood_ssa_futamura_tests);

    const ood_hw_floor_tests = b.addTest(.{
        .name = "ood_hw_floor_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ood/hw_floor_tests.zig"),
            .link_libc = true,
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_ood_hw_floor_tests = b.addRunArtifact(ood_hw_floor_tests);

    const ood_egraph_superopt_tests = b.addTest(.{
        .name = "ood_egraph_superopt_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ood/egraph_superopt_tests.zig"),
            .link_libc = true,
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_ood_egraph_superopt_tests = b.addRunArtifact(ood_egraph_superopt_tests);

    const x86_64_tests = b.addTest(.{
        .name = "x86_64_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/x86_64_tests.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_x86_64_tests = b.addRunArtifact(x86_64_tests);

    const ixtv1_tests = b.addTest(.{
        .name = "ixtv1_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ir/ixtv1.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_ixtv1_tests = b.addRunArtifact(ixtv1_tests);

    const ixtb_tests = b.addTest(.{
        .name = "ixtb_tests",
        // Keep both src/ir/ixtb.zig and its sibling code generators in the module.
        .filters = &.{"ir.ixtb"},
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/main.zig"),
            .link_libc = true,
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_ixtb_tests = b.addRunArtifact(ixtb_tests);

    const valid_store_tests = b.addTest(.{
        .name = "valid_store_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/valid_store.zig"),
            .target = target,
            .optimize = optimize,
            .link_libc = true,
        }),
    });
    const run_valid_store_tests = b.addRunArtifact(valid_store_tests);

    const neon_kernels_tests = b.addTest(.{
        .name = "neon_kernels_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/codegen/neon_kernels.zig"),
            .target = target,
            .optimize = optimize,
            .link_libc = true,
        }),
    });
    const run_neon_kernels_tests = b.addRunArtifact(neon_kernels_tests);

    const ood2_mod_tests = b.addTest(.{
        .name = "ood2_mod_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ood2/mod.zig"),
            .target = target,
            .optimize = optimize,
            .link_libc = true,
        }),
    });
    const run_ood2_mod_tests = b.addRunArtifact(ood2_mod_tests);

    const ood2_sme2_metal_tests = b.addTest(.{
        .name = "ood2_sme2_metal_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ood2/sme2_metal_tests.zig"),
            .target = target,
            .optimize = optimize,
            .link_libc = true,
        }),
    });
    const run_ood2_sme2_metal_tests = b.addRunArtifact(ood2_sme2_metal_tests);

    const ood2_ipra_nop_tests = b.addTest(.{
        .name = "ood2_ipra_nop_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ood2/ipra_nop_tests.zig"),
            .target = target,
            .optimize = optimize,
            .link_libc = true,
        }),
    });
    const run_ood2_ipra_nop_tests = b.addRunArtifact(ood2_ipra_nop_tests);

    const ood2_pmull_sfi_tests = b.addTest(.{
        .name = "ood2_pmull_sfi_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ood2/pmull_sfi_tests.zig"),
            .target = target,
            .optimize = optimize,
            .link_libc = true,
        }),
    });
    const run_ood2_pmull_sfi_tests = b.addRunArtifact(ood2_pmull_sfi_tests);

    const ood2_incremental_exec_tests = b.addTest(.{
        .name = "ood2_incremental_exec_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/ood2/incremental_exec_tests.zig"),
            .target = target,
            .optimize = optimize,
            .link_libc = true,
        }),
    });
    const run_ood2_incremental_exec_tests = b.addRunArtifact(ood2_incremental_exec_tests);

    const win64_pe_coff_tests = b.addTest(.{
        .name = "win64_pe_coff_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/codegen/pe_coff_tests.zig"),
            .target = target,
            .optimize = optimize,
        }),
    });
    const run_win64_pe_coff_tests = b.addRunArtifact(win64_pe_coff_tests);

    const lang_tests = b.addTest(.{
        .name = "lang_tests",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/lang/lang_tests.zig"),
            .target = target,
            .optimize = optimize,
            .link_libc = true,
        }),
    });
    const run_lang_tests = b.addRunArtifact(lang_tests);
    run_lang_tests.step.dependOn(b.getInstallStep());

    const test_step = b.step("test", "Run all blaze unit & live Apple Silicon E2E tests");
    test_step.dependOn(&run_front_tests.step);
    test_step.dependOn(&run_climb_tests.step);
    test_step.dependOn(&run_report_tests.step);
    test_step.dependOn(&run_backend_tests.step);
    test_step.dependOn(&run_e2e_tests.step);
    test_step.dependOn(&run_store_tests.step);
    test_step.dependOn(&run_gh_fetch_tests.step);
    test_step.dependOn(&run_tier0_tests.step);
    test_step.dependOn(&run_fast_tests.step);
    test_step.dependOn(&run_ood_tests.step);
    test_step.dependOn(&run_pgo_tier_up_tests.step);
    test_step.dependOn(&run_ood_lazy_speculative_tests.step);
    test_step.dependOn(&run_ood_ssa_futamura_tests.step);
    test_step.dependOn(&run_ood_hw_floor_tests.step);
    test_step.dependOn(&run_ood_egraph_superopt_tests.step);
    test_step.dependOn(&run_x86_64_tests.step);
    test_step.dependOn(&run_ixtv1_tests.step);
    test_step.dependOn(&run_ixtb_tests.step);
    const cli_ood_wire_tests = b.addTest(.{
        .name = "cli_ood_wire_tests",
        .filters = &.{"cli_ood_wire.test."},
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/cli_ood_wire.zig"),
            .link_libc = true,
            .target = target,
            .optimize = optimize,
        }),
    });
    test_step.dependOn(&b.addRunArtifact(cli_ood_wire_tests).step);
    test_step.dependOn(&run_valid_store_tests.step);
    test_step.dependOn(&run_neon_kernels_tests.step);
    test_step.dependOn(&run_ood2_mod_tests.step);
    test_step.dependOn(&run_ood2_sme2_metal_tests.step);
    test_step.dependOn(&run_ood2_ipra_nop_tests.step);
    test_step.dependOn(&run_ood2_pmull_sfi_tests.step);
    test_step.dependOn(&run_ood2_incremental_exec_tests.step);
    test_step.dependOn(&run_win64_pe_coff_tests.step);
    test_step.dependOn(&run_lang_tests.step);
}
