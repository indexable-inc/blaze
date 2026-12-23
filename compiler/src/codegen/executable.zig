//! From machine code to a program on disk, for every system that has native programs.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../ir/ssa/mod.zig");
const aarch64 = @import("aarch64.zig");
const x86_64 = @import("x86_64.zig");
const elf64 = @import("elf64.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

pub const Target = enum {
    aarch64_macos,
    aarch64_linux,
    x86_64_linux,
    x86_64_windows,

    /// The machine that runs this compiler.
    pub const host: ?Target = switch (builtin.os.tag) {
        .macos => if (builtin.cpu.arch == .aarch64) .aarch64_macos else null,
        .linux => switch (builtin.cpu.arch) {
            .aarch64 => .aarch64_linux,
            .x86_64 => .x86_64_linux,
            else => null,
        },
        .windows => if (builtin.cpu.arch == .x86_64) .x86_64_windows else null,
        else => null,
    };

    pub fn triple(t: Target) S {
        return switch (t) {
            .aarch64_macos => "aarch64-apple-darwin",
            .aarch64_linux => "aarch64-unknown-linux-gnu",
            .x86_64_linux => "x86_64-unknown-linux-gnu",
            .x86_64_windows => "x86_64-pc-windows-msvc",
        };
    }
    pub fn parse(text: S) ?Target {
        for (std.enums.values(Target)) |t| if (std.mem.eql(u8, text, t.triple())) return t;
        return null;
    }
    pub fn convention(t: Target) ssa.convention.Target {
        return switch (t) {
            .aarch64_macos => .apple_arm64,
            .aarch64_linux => .aapcs64,
            .x86_64_linux => .sysv,
            .x86_64_windows => .win64,
        };
    }
    /// Of a program's file. Windows starts none without it.
    pub fn ending(t: Target) S {
        return if (t == .x86_64_windows) ".exe" else "";
    }
    /// A program for this machine may use all of it, one for another only the baseline.
    pub fn features(t: Target) aarch64.CpuFeatures {
        return if (host == t) .native() else .{};
    }
};

pub const Image = union(Target) {
    aarch64_macos: aarch64.CompiledModule,
    aarch64_linux: aarch64.CompiledModule,
    x86_64_linux: x86_64.CompiledModule,
    x86_64_windows: x86_64.CompiledModule,

    pub fn deinit(image: *Image, a: A) void {
        switch (image.*) {
            inline else => |*c| c.deinit(a),
        }
    }

    /// `entry` is a C `main`. `identifier` goes into the signature of a macOS program.
    pub fn link(image: *const Image, a: A, entry: ssa.FnId, identifier: S) ![]u8 {
        return switch (image.*) {
            .aarch64_macos => |*c| try @import("macho.zig").emitExecutable(a, c, entry, identifier),
            .aarch64_linux => |*c| try elf64.emitExecutable(a, .{ .aarch64 = c }, entry),
            .x86_64_linux => |*c| try elf64.emitExecutable(a, .{ .x86_64 = c }, entry),
            .x86_64_windows => |*c| try @import("pe_coff.zig").emitExecutable(a, c, entry),
        };
    }

    pub fn write(image: *const Image, a: A, io: Io, path: S, entry: ssa.FnId, identifier: S) !void {
        a.free(try image.install(a, io, path, entry, identifier));
    }

    /// Returns the bytes actually published, even if another writer follows.
    pub fn install(image: *const Image, a: A, io: Io, path: S, entry: ssa.FnId, identifier: S) ![]u8 {
        const clock = @import("../accel/platform.zig");
        const linking = clock.Timer.start();
        const bytes = try image.link(a, entry, identifier);
        errdefer a.free(bytes);
        const writing = clock.Timer.start();
        try publish(a, io, path, bytes);
        if (writing.started != 0) std.debug.print("us link incl sign {d} write {d} bytes {d} program {s}\n", .{ (writing.started - linking.started) / 1000, (clock.now() - writing.started) / 1000, bytes.len, identifier });
        return bytes;
    }
};

pub fn publish(a: A, io: Io, path: S, bytes: []const u8) !void {
    // Write to a fresh sibling temporary file and atomically rename into `path`.
    // This preserves any existing binary on failure AND guarantees a brand-new inode
    // so macOS never reuses a stale kernel code-signature (`csblob`) cache entry.
    const pid = @import("../store/gc.zig").processId();
    const tmp_path = try std.fmt.allocPrint(a, "{s}.blaze-tmp.{d}", .{ path, pid });
    defer a.free(tmp_path);

    // `path` can be relative, like the user's `-o`.
    const cwd = Io.Dir.cwd();
    {
        const file = try cwd.createFile(io, tmp_path, .{
            .exclusive = true,
            .permissions = if (builtin.os.tag == .windows) .default_file else .fromMode(0o755),
        });
        errdefer cwd.deleteFile(io, tmp_path) catch {};
        defer file.close(io);
        try file.writeStreamingAll(io, bytes);
        // Creation normally supplied the final mode. Only change metadata
        // when the caller's umask removed permissions.
        if (builtin.os.tag != .windows and (try file.stat(io)).permissions.toMode() & 0o7777 != 0o755)
            try file.setPermissions(io, .fromMode(0o755));
    }
    errdefer cwd.deleteFile(io, tmp_path) catch {};
    try cwd.rename(tmp_path, cwd, path, io);
}
