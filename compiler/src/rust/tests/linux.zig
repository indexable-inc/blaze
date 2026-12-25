const std = @import("std");
const debug = std.debug;
const mem = std.mem;
const testing = std.testing;

test "a C main's result is the exit status on Linux" {
    const mono = @import("../mono/mod.zig");
    const prefix = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
    for ([_]struct { []const u8, u8 }{
        .{ "fn status()->i32 { 0 }", 0 },
        .{ "fn status()->i32 { let mut i=0; let mut n=0; while i<10 {i=i+1; n=n+i;} n }", 55 },
    }) |row| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{};
        try @import("../compile.zig").single(
            a,
            try mem.concat(
                a,
                u8,
                &.{ prefix, row[0], "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { status() }" },
            ),
            null,
            &product,
        );
        try @import("../../codegen/tests/linux.zig").expectRun(a, &product.module, product.entry, .{ .code = row[1] });
    }
}

test "a program for Linux loads ALSA of its machine and hears its errors" {
    const mono = @import("../mono/mod.zig");
    const elf64 = @import("../../codegen/elf64.zig");
    const x86_64 = @import("../../codegen/x86_64.zig");
    const aarch64 = @import("../../codegen/aarch64.zig");
    const images = @import("../../codegen/tests/linux.zig");
    // The second block says no library, as a crate whose build script does. Before 0.9.0rc4 `get_channels_max` gave the
    // number back and wrote nothing, and a program without a version would get that one.
    const source = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?] ++
        \\#[link(name = "asound")] unsafe extern "C" { fn snd_pcm_open(pcm: *mut *mut u8, name: *const u8, stream: i32, mode: i32) -> i32; }
        \\unsafe extern "C" {
        \\    fn snd_pcm_hw_params_malloc(to: *mut *mut u8) -> i32;
        \\    fn snd_pcm_hw_params_any(pcm: *mut u8, params: *mut u8) -> i32;
        \\    fn snd_pcm_hw_params_get_channels_max(params: *const u8, to: *mut u32) -> i32;
        \\}
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
        \\    let mut pcm = 0usize as *mut u8;
        \\    let mut params = 0usize as *mut u8;
        \\    let mut channels = 0u32;
        \\    // `?` and `null`.
        \\    let none = [63u8, 0u8];
        \\    let null = [110u8, 117u8, 108u8, 108u8, 0u8];
        \\    unsafe {
        \\        if snd_pcm_open(&mut pcm as *mut *mut u8, &none as *const [u8; 2] as *const u8, 0, 0) >= 0 { return 1; }
        \\        if snd_pcm_open(&mut pcm as *mut *mut u8, &null as *const [u8; 5] as *const u8, 0, 0) < 0 { return 36; }
        \\        if snd_pcm_hw_params_malloc(&mut params as *mut *mut u8) < 0 { return 2; }
        \\        if snd_pcm_hw_params_any(pcm, params) < 0 { return 3; }
        \\        if snd_pcm_hw_params_get_channels_max(params as *const u8, &mut channels as *mut u32) != 0 { return 4; }
        \\    }
        \\    if channels == 0 { 5 } else { 37 }
        \\}
    ;
    for (std.enums.values(elf64.Machine)) |machine| {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{ .target = switch (machine) {
            .x86_64 => .sysv,
            .aarch64 => .aapcs64,
        } };
        errdefer debug.print("{?s}\n", .{product.fault});
        try @import("../compile.zig").single(a, source, null, &product);
        const asked = [_][]const u8{"libasound.so.2"};
        const bytes = switch (machine) {
            .x86_64 => blk: {
                var code = try x86_64.compileModule(a, &product.module, .native);
                code.libraries = &asked;
                break :blk try elf64.emitExecutable(a, .{ .x86_64 = &code }, product.entry);
            },
            .aarch64 => blk: {
                var code = try aarch64.compileModule(a, &product.module, .linux, .{});
                code.libraries = &asked;
                break :blk try elf64.emitExecutable(a, .{ .aarch64 = &code }, product.entry);
            },
        };
        try (try images.Reader.init(bytes)).check(machine);
        if (images.here != machine) continue;
        var tmp = testing.tmpDir(.{});
        defer tmp.cleanup();
        try tmp.dir.writeFile(testing.io, .{
            .sub_path = "program",
            .data = bytes,
            .flags = .{ .permissions = .executable_file },
        });
        const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(testing.io, ".", a), "program" });
        const got = try std.process.run(a, testing.io, .{ .argv = &.{path} });
        errdefer debug.print("{any}: {s}\n", .{ got.term, got.stderr });
        if (mem.find(u8, got.stderr, "libasound.so.2: cannot open shared object file") != null) {
            try testing.expectEqual(127, got.term.exited);
            continue;
        }
        try testing.expect(mem.find(u8, got.stderr, "ALSA lib ") != null);
        // The description of `null` is a file of ALSA's own data.
        const described = if (std.Io.Dir.cwd().access(testing.io, "/usr/share/alsa/alsa.conf", .{})) |_|
            true
        else |_|
            false;
        try testing.expectEqual(@as(u8, if (described) 37 else 36), got.term.exited);
    }
}

test "a program for Linux has its own copy of what only the static part of the C library has" {
    const mono = @import("../mono/mod.zig");
    const elf64 = @import("../../codegen/elf64.zig");
    const images = @import("../../codegen/tests/linux.zig");
    const declared = mono.fixture[0..comptime mem.find(u8, mono.fixture, "fn leaf").?] ++
        \\unsafe extern "C" {
        \\    fn atexit(f: extern "C" fn()) -> i32;
        \\    fn at_quick_exit(f: extern "C" fn()) -> i32;
        \\    fn pthread_atfork(before: extern "C" fn(), parent: extern "C" fn(), child: extern "C" fn()) -> i32;
        \\    fn quick_exit(code: i32) -> !;
        \\    fn _exit(code: i32) -> !;
        \\    fn fork() -> i32;
        \\}
        \\extern "C" fn bye() { unsafe { _exit(41) } }
        \\extern "C" fn never() { unsafe { _exit(3) } }
        \\
    ;
    for ([_]struct { []const u8, []const u8, []const u8 }{
        .{ "atexit", "__cxa_atexit", "if atexit(bye) != 0 { return 1; } 2" },
        .{ "at_quick_exit", "__cxa_at_quick_exit", "if at_quick_exit(bye) != 0 { return 1; } quick_exit(2)" },
        .{ "pthread_atfork", "__register_atfork", "if pthread_atfork(bye, never, never) != 0 { return 1; } fork(); 2" },
        // The address of one is the program's own too.
        .{
            "atexit",
            "__cxa_atexit",
            "let f: unsafe extern \"C\" fn(extern \"C\" fn()) -> i32 = atexit; if f(bye) != 0 { return 1; } 2",
        },
    }) |case| {
        for (std.enums.values(elf64.Machine)) |machine| {
            var arena = std.heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var product: mono.Product = .{ .target = switch (machine) {
                .x86_64 => .sysv,
                .aarch64 => .aapcs64,
            } };
            errdefer debug.print("{s} {t} {?s}\n", .{ case[0], machine, product.fault });
            const source = try mem.concat(
                a,
                u8,
                &.{ declared, "#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { unsafe { ", case[2], " } }" },
            );
            try @import("../compile.zig").single(a, source, null, &product);
            const bytes = switch (machine) {
                .x86_64 => try elf64.emitExecutable(
                    a,
                    .{ .x86_64 = &try @import("../../codegen/x86_64.zig").compileModule(a, &product.module, .native) },
                    product.entry,
                ),
                .aarch64 => try elf64.emitExecutable(
                    a,
                    .{ .aarch64 = &try @import("../../codegen/aarch64.zig").compileModule(
                        a,
                        &product.module,
                        .linux,
                        .{},
                    ) },
                    product.entry,
                ),
            };
            try (try images.Reader.init(bytes)).check(machine);
            try testing.expect(mem.find(u8, bytes, try mem.concat(a, u8, &.{ "\x00", case[0], "\x00" })) == null);
            try testing.expect(mem.find(u8, bytes, try mem.concat(a, u8, &.{ "\x00", case[1], "\x00" })) != null);
            if (images.here != machine) continue;
            var tmp = testing.tmpDir(.{});
            defer tmp.cleanup();
            try tmp.dir.writeFile(testing.io, .{
                .sub_path = "program",
                .data = bytes,
                .flags = .{ .permissions = .executable_file },
            });
            const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(testing.io, ".", a), "program" });
            const got = try std.process.run(a, testing.io, .{ .argv = &.{path} });
            errdefer debug.print("{any}: {s}\n", .{ got.term, got.stderr });
            try testing.expectEqual(41, got.term.exited);
        }
    }
}
