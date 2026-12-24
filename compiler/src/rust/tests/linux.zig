const std = @import("std");

test "a C main's result is the exit status on Linux" {
    const mono = @import("../mono/mod.zig");
    const prefix = mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?];
    for ([_]struct { []const u8, u8 }{
        .{ "fn status()->i32 { 0 }", 0 },
        .{ "fn status()->i32 { let mut i=0; let mut n=0; while i<10 {i=i+1; n=n+i;} n }", 55 },
    }) |row| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{};
        try @import("../compile.zig").single(a, try std.mem.concat(a, u8, &.{ prefix, row[0], "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { status() }" }), null, &product);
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
    const source = mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?] ++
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
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{ .target = switch (machine) {
            .x86_64 => .sysv,
            .aarch64 => .aapcs64,
        } };
        errdefer std.debug.print("{?s}\n", .{product.fault});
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
        var tmp = std.testing.tmpDir(.{});
        defer tmp.cleanup();
        try tmp.dir.writeFile(std.testing.io, .{ .sub_path = "program", .data = bytes, .flags = .{ .permissions = .executable_file } });
        const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(std.testing.io, ".", a), "program" });
        const got = try std.process.run(a, std.testing.io, .{ .argv = &.{path} });
        errdefer std.debug.print("{any}: {s}\n", .{ got.term, got.stderr });
        if (std.mem.find(u8, got.stderr, "libasound.so.2: cannot open shared object file") != null) {
            try std.testing.expectEqual(127, got.term.exited);
            continue;
        }
        try std.testing.expect(std.mem.find(u8, got.stderr, "ALSA lib ") != null);
        // The description of `null` is a file of ALSA's own data.
        const described = if (std.Io.Dir.cwd().access(std.testing.io, "/usr/share/alsa/alsa.conf", .{})) |_| true else |_| false;
        try std.testing.expectEqual(@as(u8, if (described) 37 else 36), got.term.exited);
    }
}
