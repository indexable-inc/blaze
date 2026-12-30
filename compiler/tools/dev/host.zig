//! What `zig build test -Dfilter=rust.host` skips without programs that only rustc and Zig make: this makes them, in a
//! folder of its own, and runs those tests against them. Nothing of a downloaded crate takes part.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const slot = @import("slot.zig");
const rustc = @import("rustc.zig");
const foreign = @import("foreign.zig");
const Dev = r.Dev;
const S = []const u8;
const Io = std.Io;
const mem = std.mem;
const process = std.process;

const src = "src";
const zig_name = "zig";
const two_jobs = "-j2";
const optimized = "-O2";
const shims_folder = "shims";

pub const usage =
    \\dev host                      the tests of rust.host with real programs, their start time, and the workers of Linux and Windows
    \\  On a Mac on power, 3 minutes. The answers to compiler probes: zig build ladder -- --probes
    \\
;

const tools = [_]S{
    "rustc", "pkg-config", "cc",                   "c++",
    "clang", "clang++",    "gcc",                  "g++",
    "ar",    "ranlib",     "x86_64-linux-gnu-gcc",
};

/// It keeps nothing for other programs, as this is a check.
const bounds: @import("host_bounds").Bounds = .{
    .cpu_s = 5,
    .file_bytes = 64 << 20,
    .wall_ns = 5 * std.time.ns_per_s,
    .all_ns = 900 * std.time.ns_per_s,
    .memory_bytes = 256 << 20,
    .processes = 16,
    .awaited_bytes = 256 << 20,
    .spare_bytes = 0,
};

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 0) return error.Usage;
    if (builtin.os.tag != .macos) {
        try d.note("host: only on a Mac\n", .{});
        return .usage;
    }
    const top = try d.scratch();
    defer d.discard(top);
    const f: Fixture = .{
        .d = d,
        .top = top,
        .host = try d.path(&.{ d.compiler, src, "rust", "host" }),
        .rustc = try rustc.program(d),
    };
    try f.libraries();
    try f.toolbox();
    try f.macroProgram();
    try f.features();
    try f.instructions();
    try f.base();
    try startup(d, f);

    const zig = try slot.real(d);
    const env = [_][2]S{
        .{ "BLAZE_HOST_FIXTURE", top },
        // Not the wrapper in compiler/tools/bin: a tool runs confined and opens this directory only.
        .{ "BLAZE_HOST_ZIG", zig },
        .{ "BLAZE_HOST_LIBC", try d.path(&.{ std.fs.path.dirname(zig).?, "lib", "libc" }) },
        .{ "BLAZE_HOST_SDK", try d.text(.{ .argv = &.{ "xcrun", "--show-sdk-path" } }) },
        .{ "BLAZE_TEST_JOBS", "2" },
    };
    try d.run(.{
        .cwd = d.compiler,
        .argv = &.{ zig_name, "build", "test", two_jobs, "-Dfilter=rust.host" },
        .env = &env,
    });
    try d.run(.{
        .argv = &.{
            "/usr/bin/env",           "-i",          try f.at("worker"), try bounds.text(d.a),
            try f.at("client.dylib"), try f.at(src), try f.at("macros"), try f.at("dependency"),
        },
        .log = try f.at("client.log"),
        .tail = 20,
    });
    try d.run(.{
        .cwd = d.compiler,
        .argv = &.{ zig_name, "run", two_jobs, "-OReleaseFast", "src/rust/host/bench.zig" },
    });
    try f.elsewhere();
    return .ok;
}

const Fixture = struct {
    d: *Dev,
    top: S,
    host: S,
    rustc: S,

    fn at(f: Fixture, name: S) !S {
        return f.d.path(&.{ f.top, name });
    }

    fn source(f: Fixture, name: S) !S {
        return f.d.path(&.{ f.host, name });
    }

    fn put(f: Fixture, name: S, text: S) !void {
        try f.d.write(try f.at(name), text);
    }

    fn zig(f: Fixture, args: []const S) !void {
        try f.d.run(.{ .cwd = f.top, .argv = try mem.concat(f.d.a, S, &.{ &.{zig_name}, args }) });
    }

    fn rust(f: Fixture, args: []const S, env: []const [2]S) !void {
        try f.d.run(.{
            .cwd = f.top,
            .argv = try mem.concat(f.d.a, S, &.{ &.{ f.rustc, "-Ccodegen-units=1" }, args }),
            .env = env,
        });
    }

    /// The worker, and what it loads.
    fn libraries(f: Fixture) !void {
        for ([_]S{ "macros", src, "out", "dependency" }) |dir| _ = try f.d.makeDir(try f.at(dir));
        try f.put("dependency/data", "bundled");
        try f.put("src/Cargo.toml", "[package]\nname=\"caller\"\n");
        try f.put("src/input", "declared");
        try f.zig(&.{ "cc", optimized, try f.source("worker.c"), "-o", "worker" });
        try f.rust(
            &.{ "--crate-type=cdylib", try f.source("hostile.rs"), "-o", "script.dylib" },
            &.{.{ "CARGO_MANIFEST_DIR", try f.at("dependency") }},
        );
        // The root of a program is above all that it imports.
        try Io.Dir.cwd().symLink(f.d.io, try f.d.path(&.{ f.d.compiler, src }), try f.at("compiler"), .{});
        try f.put("entry.zig", "comptime { _ = @import(\"compiler/rust/host/oracle.zig\"); }\n");
        try f.zig(&.{ "build-obj", two_jobs, "-OReleaseFast", "-fPIC", "-lc", "entry.zig", "-femit-bin=oracle.o" });
        try f.rust(
            &.{ "-O", "--crate-type=cdylib", try f.source("client.rs"), "-Clink-arg=oracle.o", "-o", "client.dylib" },
            &.{},
        );
        try f.rust(&.{ "--edition=2021", try f.source("program.rs"), "-o", "program" }, &.{});
        try f.d.run(.{
            .cwd = f.d.compiler,
            .argv = &.{ zig_name, "build", "host-fixture", two_jobs, "-p", try f.at("tools") },
        });
        try Io.Dir.cwd().rename(
            try f.at("tools/bin/libblaze-macro-host.dylib"),
            Io.Dir.cwd(),
            try f.at("macros.dylib"),
            f.d.io,
        );
    }

    /// The tools that a build script finds, ours and a hostile one, and C sources for them.
    fn toolbox(f: Fixture) !void {
        for ([_]S{ "csrc", shims_folder, "hostile", "hostile/lib" }) |dir| _ = try f.d.makeDir(try f.at(dir));
        try f.zig(&.{ "cc", optimized, try f.source("tool_fixture.c"), "-o", "tool_fixture" });
        try f.d.copy(try f.at("tool_fixture"), try f.at("hostile/zig"));
        const shims = try mem.concat(f.d.a, S, &.{ &tools, try f.programs() });
        for (shims) |name| {
            try f.d.copy(try f.at("tools/bin/blaze-host-tool"), try f.d.path(&.{ f.top, shims_folder, name }));
        }
        try f.zig(&.{
            "cc",      optimized,
            "-shared", try f.source("parents.c"),
            "-o",      "shims/libblaze-host-parents.dylib",
        });
        try f.put("secret", "SECRET\n");
        try f.put("csrc/t.c", "int f(int x) { return x + 1; }\n");
        try f.put("csrc/t.S", "#define A f\n.globl A\nA:\n");
        try f.put("csrc/bad.c", "int f(\n");
        try f.put(
            "csrc/libc.c",
            "#include <stdio.h>\n#ifndef __linux__\n#error host\n#endif\nint g(void) { return puts(\"x\"); }\n",
        );
        try f.put("csrc/sdk.c", "#include <os/log.h>\n");
        try f.put("csrc/big.c", "char big[1500000000] = {1};\n");
    }

    /// The macros of fixture_macros.rs behind a table, as the driver writes it for a macro crate. Its order is that of
    /// the functions in the file.
    fn macroProgram(f: Fixture) !void {
        var macros: Io.Writer.Allocating = .init(f.d.a);
        var entries: Io.Writer.Allocating = .init(f.d.a);
        var count: usize = 0;
        var attribute: ?bool = null;
        var it = r.lines(try f.d.read(try f.source("fixture_macros.rs")));
        while (it.next()) |line| {
            if (r.starts(line, "#[proc_macro")) {
                attribute = r.starts(line, "#[proc_macro_attribute]");
                continue;
            }
            try macros.writer.print("{s}\n", .{line});
            const after = mem.cutPrefix(u8, line, "pub fn ") orelse continue;
            const is = attribute orelse return error.MacroWithoutAttribute;
            const name, _ = mem.cutScalar(u8, after, '(') orelse return error.MacroWithoutAttribute;
            try entries.writer.print("    Entry {{ client: Client::expand{d}(macros::{s}), attribute: {d} }},\n", .{
                @as(u8, if (is) 2 else 1),
                name,
                @intFromBool(is),
            });
            count += 1;
            attribute = null;
        }
        try f.put("macros.rs", macros.written());
        try f.put(
            "macro_program.rs",
            try f.d.fmt("#![feature(proc_macro_span)]\n{s}static ENTRIES: [Entry; {d}] = [\n{s}];\nmod macros;\n", .{
                try f.d.read(try f.source("macro_program.rs")),
                count,
                entries.written(),
            }),
        );
        try f.rust(&.{ "--edition=2024", "macro_program.rs", "-o", "macro_program" }, &.{});
    }

    /// Our own copy of what rustc prints about each architecture.
    fn features(f: Fixture) !void {
        try f.put("version", try f.d.fmt("{s}\n", .{try f.d.text(.{ .argv = &.{ f.rustc, "-vV" } })}));
        var stale = false;
        for ([_][2]S{
            .{ "aarch64-unknown-linux-gnu", "aarch64" },
            .{ "x86_64-unknown-linux-gnu", "x86" },
            .{ "i686-unknown-linux-gnu", "x86" },
        }) |pair| {
            const theirs = try f.d.text(.{ .argv = &.{ f.rustc, "--print", "target-features", "--target", pair[0] } });
            const ours = try f.d.read(try f.d.path(&.{
                f.host,                             "target_features",
                try f.d.fmt("{s}.txt", .{pair[1]}),
            }));
            if (r.eql(mem.trimEnd(u8, ours, "\n"), mem.trimEnd(u8, theirs, "\n"))) continue;
            stale = true;
            try f.d.note("host: target_features/{s}.txt is not what rustc prints for {s}\n", .{ pair[1], pair[0] });
        }
        if (stale) return error.StaleTargetFeatures;
    }

    /// The names in base/names.zig, one a line.
    fn programs(f: Fixture) ![]const S {
        var names: std.ArrayList(S) = .empty;
        var it = r.lines(try f.d.read(try f.d.path(&.{ f.d.compiler, src, "base", "names.zig" })));
        while (it.next()) |line| {
            if (r.starts(line, "    \"")) {
                try names.append(f.d.a, r.between(line, "\"", "\"") orelse return error.UnreadableNames);
            }
        }
        return if (names.items.len == 0) error.UnreadableNames else names.items;
    }

    /// Our own copy of the names that the pinned compiler refuses on other processors.
    fn instructions(f: Fixture) !void {
        for (foreign.recorded, try foreign.ask(f.d, f.rustc)) |cpu, now| {
            if (r.eql(now, try f.d.read(try foreign.place(f.d, cpu)))) continue;
            try f.d.note("host: foreign_instructions/{s}.txt is not what rustc refuses: dev foreign\n", .{cpu.name});
            return error.StaleForeignInstructions;
        }
    }

    /// Our shell and its programs against what the Mac's own printed: see base/record.zig.
    fn base(f: Fixture) !void {
        const cases = try f.d.path(&.{ f.d.compiler, src, "base", "cases" });
        var differs = false;
        for ([_]S{ "shell", "scope", "files", "make", "patch", "m4", "bash" }) |case| {
            const dir = try f.d.makeDir(try f.at(try f.d.fmt("base_{s}", .{case})));
            const shell = try f.d.path(&.{ f.top, shims_folder, if (r.eql(case, "bash")) "bash" else "sh" });
            // A case may end with a program that fails.
            _, const ours = try f.d.textFor(
                .{
                    .cwd = dir,
                    .argv = &.{
                        "/usr/bin/env",
                        "-i",
                        "HOME=/",
                        try f.d.fmt("PATH={s}", .{try f.at(shims_folder)}),
                        shell,
                        try f.d.path(&.{ cases, try f.d.fmt("{s}.in", .{case}) }),
                    },
                },
                &.{ 0, 1 },
            );
            const theirs = try f.d.read(try f.d.path(&.{ cases, try f.d.fmt("{s}.out", .{case}) }));
            if (r.eql(mem.trimEnd(u8, theirs, "\n"), mem.trimEnd(u8, ours, "\n"))) continue;
            differs = true;
            try f.d.note("host: base/cases/{s}.in prints something else than the Mac's own programs\n", .{case});
        }
        if (differs) return error.BaseToolsDiffer;
        try f.turns();
    }

    /// The shell keeps nothing of a command that ended: 2000 turns once held 100 MB, and each fork copied them.
    fn turns(f: Fixture) !void {
        try f.put("turns.in", "i=0\nwhile test $i -lt 2000; do x=`echo a$i | sed s/a/b/`; i=`expr $i + 1`; done\n");
        var env: process.Environ.Map = .init(f.d.a);
        try env.put("PATH", try f.at(shims_folder));
        var child = try process.spawn(f.d.io, .{
            .argv = &.{ try f.at("shims/sh"), try f.at("turns.in") },
            .environ_map = &env,
            .stdin = .ignore,
            .request_resource_usage_statistics = true,
        });
        defer child.kill(f.d.io);
        if (!(try child.wait(f.d.io)).success()) return error.ShellFailed;
        const held = child.resource_usage_statistics.getMaxRss() orelse return error.NoResourceUsage;
        if (held < 20_000_000) return;
        try f.d.note("host: the shell held {d} bytes after 2000 commands\n", .{held});
        return error.ShellKeepsMemory;
    }

    /// The workers of the other systems, as far as this one can check them.
    fn elsewhere(f: Fixture) !void {
        try f.put("spawn_test.zig", "test { _ = @import(\"compiler/rust/host/spawn.zig\"); }\n");
        for ([_]S{ "x86_64-linux-gnu", "aarch64-linux-gnu" }) |target| {
            try f.zig(&.{
                "cc",      "-target",                      target,
                optimized, "-Wall",                        "-Werror",
                "-c",      try f.source("linux_shells.c"), "-o",
                "linux.o",
            });
            try f.zig(&.{ "test", two_jobs, "-target", target, "-lc", "-fno-emit-bin", "spawn_test.zig" });
        }
    }
};

/// From the start of a worker to the first byte that its library prints.
fn startup(d: *Dev, f: Fixture) !void {
    var samples: [21]i96 = undefined;
    var env: process.Environ.Map = .init(d.a);
    for (&samples) |*sample| {
        const start = Io.Clock.awake.now(d.io);
        var child = try process.spawn(d.io, .{
            .argv = &.{
                try f.at("worker"), try bounds.text(d.a), try f.at("script.dylib"), try f.at(src),
                try f.at("out"),    "CASE=ready",
            },
            .environ_map = &env,
            .stdin = .ignore,
            .stdout = .pipe,
        });
        defer child.kill(d.io);
        var buffer: [1]u8 = undefined;
        var reader = child.stdout.?.readerStreaming(d.io, &buffer);
        const byte = try reader.interface.takeByte();
        sample.* = start.durationTo(Io.Clock.awake.now(d.io)).nanoseconds;
        if (byte != 'R' or !(try child.wait(d.io)).success()) return error.NeverReachedTheLibrary;
    }
    const warm = samples[1..];
    mem.sort(i96, warm, {}, std.sort.asc(i96));
    try d.say("first start {d} us, median of {d} more {d} us\n", .{
        @divTrunc(samples[0], 1000),
        warm.len,
        @divTrunc(warm[warm.len / 2], 1000),
    });
}
