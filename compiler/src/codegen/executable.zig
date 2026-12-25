//! From machine code to a program on disk, for every system that has native programs.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../ir/ssa/mod.zig");
const aarch64 = @import("aarch64.zig");
const x86_64 = @import("x86_64.zig");
const wasm = @import("wasm.zig");
const elf64 = @import("elf64.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;

/// What `Target.vectors` says of the CPU that this compiler runs on.
pub const host_vectors = if (builtin.cpu.arch == .x86_64) x86_64.VECTOR_VALUES else aarch64.VECTOR_VALUES;

pub const Target = enum {
    aarch64_macos,
    aarch64_linux,
    x86_64_linux,
    x86_64_windows,
    /// A module for a host that calls its exports. It has no system, so a library is all that can be made for it.
    wasm32,

    /// Those that run programs.
    pub const systems = [_]Target{ .aarch64_macos, .aarch64_linux, .x86_64_linux, .x86_64_windows };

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
            .wasm32 => "wasm32-unknown-unknown",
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
            .wasm32 => .wasm32,
        };
    }

    /// The optimizer may make vectors that are values.
    pub fn vectors(t: Target) bool {
        return switch (t) {
            .aarch64_macos, .aarch64_linux => aarch64.VECTOR_VALUES,
            .x86_64_linux, .x86_64_windows => x86_64.VECTOR_VALUES,
            .wasm32 => wasm.VECTOR_VALUES,
        };
    }

    /// Of a program's file. Windows starts none without it.
    pub fn ending(t: Target) S {
        return switch (t) {
            .aarch64_macos, .aarch64_linux, .x86_64_linux => "",
            .x86_64_windows => ".exe",
            .wasm32 => ".wasm",
        };
    }

    /// Whether a program is what is made for it. Otherwise it is a library, which its host calls.
    pub fn programs(t: Target) bool {
        return t != .wasm32;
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
    wasm32: wasm.CompiledModule,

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
            .wasm32 => |*c| try a.dupe(u8, c.bytes),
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
        if (writing.started != 0) {
            std.debug.print("us link incl sign {d} write {d} bytes {d} program {s}\n", .{
                (writing.started - linking.started) / 1000,
                (clock.now() - writing.started) / 1000,
                bytes.len,
                identifier,
            });
        }
        return bytes;
    }

    /// Code for a running program. `functions` are its entry and what gives its description, and `given` names the
    /// imports that the program defines. `loads` says for which images this is.
    pub fn writeLibrary(
        image: *const Image,
        a: A,
        io: Io,
        path: S,
        functions: [2]ssa.FnId,
        given: []const S,
        identifier: S,
    ) !void {
        const macho = @import("macho.zig");
        const c = switch (image.*) {
            .aarch64_macos => |*c| c,
            .aarch64_linux, .x86_64_linux, .x86_64_windows, .wasm32 => return error.GapModuleTarget,
        };
        var slots: std.ArrayList(macho.Library.Slot) = .empty;
        for (c.extern_syms.items, 0..) |text, i| {
            const import = try ssa.Import.parse(text);
            if (import.weak and import.library == null) for (given) |name| if (std.mem.eql(u8, name, import.name))
                try slots.append(a, .{
                    .name = try std.mem.concat(a, u8, &.{ exports.need, name }),
                    .sym = @intCast(i),
                });
        }
        const bytes = try macho.emitLibrary(
            a,
            c,
            .{
                .functions = &.{
                    .{ .name = exports.entry, .id = functions[0] },
                    .{ .name = exports.about, .id = functions[1] },
                },
                .slots = slots.items,
            },
            identifier,
        );
        try publish(a, io, path, bytes);
    }
};

/// What `Image.writeLibrary` exports: the functions by these names, and `need` with a symbol's name after it for each
/// slot that the program has to fill.
pub const exports = struct {
    pub const entry = "blaze_module_entry";
    pub const about = "blaze_module_type";
    pub const need = "blaze_module_needs_";
};

/// Where a library can be loaded. Others are refused before anything is built.
pub fn loads(t: Target) bool {
    return switch (t) {
        .aarch64_macos => true,
        .aarch64_linux, .x86_64_linux, .x86_64_windows, .wasm32 => false,
    };
}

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

/// A cell owns its runtime and exports only its C entry. Give every image a
/// fresh path so that the loader can keep older versions of its functions.
pub fn writeCell(image: *const Image, a: A, io: Io, path: S, entry: ssa.FnId) !void {
    const code = switch (image.*) {
        .aarch64_macos => |*c| c,
        .aarch64_linux, .x86_64_linux, .x86_64_windows, .wasm32 => return error.GapModuleTarget,
    };
    const bytes = try @import("macho.zig").emitLibrary(a, code, .{
        .functions = &.{.{ .name = "cell", .id = entry }},
        .slots = &.{},
        .lifetime = .process,
    }, path);
    defer a.free(bytes);
    try publish(a, io, path, bytes);
}
