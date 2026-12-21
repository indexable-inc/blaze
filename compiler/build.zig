//! Zig 0.17.1. Use `zig build check` for analysis or `zig build test -Dfilter=ixtb`
//! for a focused run. Repeat -Dfilter to select the union of matching tests.
const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const strip = b.option(bool, "strip", "Strip debug information") orelse
        (optimize == .fast or optimize == .small);
    const llvm = b.option(bool, "use-llvm", "Override Zig's backend selection");
    const filters = b.option([]const []const u8, "filter", "Test name substring (repeatable)") orelse &.{};

    const main = b.createModule(.{
        .root_source_file = b.path("src/main.zig"),
        .target = target,
        .optimize = optimize,
        .strip = strip,
        .link_libc = true,
    });
    const tests = b.createModule(.{
        .root_source_file = b.path("src/all_tests.zig"),
        .target = target,
        .optimize = optimize,
        .strip = strip,
        .link_libc = true,
    });

    const exe = b.addExecutable(.{ .name = "blaze", .root_module = main, .use_llvm = llvm });
    b.installArtifact(exe);
    const run = b.addRunArtifact(exe);
    run.step.dependOn(b.getInstallStep());
    run.addPassthruArgs();
    b.step("run", "Run blaze CLI").dependOn(&run.step);

    const all_tests = b.addTest(.{
        .name = "all_tests",
        .root_module = tests,
        .filters = filters,
        .use_llvm = llvm,
    });
    const run_all_tests = b.addRunArtifact(all_tests);
    if (needsCli(b, filters)) run_all_tests.step.dependOn(b.getInstallStep());
    b.step("test", "Run blaze tests").dependOn(&run_all_tests.step);

    // Separate compile steps with no output consumers produce -fno-emit-bin.
    const check = b.step("check", "Typecheck blaze and all tests without linking");
    check.dependOn(&b.addExecutable(.{ .name = "blaze", .root_module = main, .use_llvm = llvm }).step);
    check.dependOn(&b.addTest(.{ .name = "all_tests", .root_module = tests, .use_llvm = llvm }).step);
}

fn needsCli(b: *std.Build, filters: []const []const u8) bool {
    if (filters.len == 0) return true;
    // Match descriptions too (e.g. "JIT arena"). The CLI UX test also uses zig-out.
    inline for (.{ "lang/lang_tests", "e2e_tests" }) |suite| {
        const source = @embedFile("src/" ++ suite ++ ".zig");
        var lines = std.mem.tokenizeScalar(u8, source, '\n');
        while (lines.next()) |line| {
            const prefix = "test \"";
            if (!std.mem.startsWith(u8, line, prefix)) continue;
            const end = std.mem.findScalarLast(u8, line, '"') orelse return true;
            const description = line[prefix.len..end];
            if (std.mem.eql(u8, suite, "e2e_tests") and !std.mem.startsWith(u8, description, "e2e 16:")) continue;
            const name = b.fmt("{s}.test.{s}", .{ if (std.mem.eql(u8, suite, "e2e_tests")) "e2e_tests" else "lang.lang_tests", description });
            for (filters) |filter| if (std.mem.find(u8, name, filter) != null) return true;
        }
    }
    return false;
}
