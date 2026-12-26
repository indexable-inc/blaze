//! What a confined build script starts. As `sh`, `make`, `sed` and the other names of `base/names.zig` it is that
//! program (`base/`). As `rustc`, `cc`, `c++`, `ar` or `ranlib` it
//! compiles nothing: it hands its command line, and the sources that a `rustc`
//! command names (or standard input for a C/C++ compiler `-` operand), to the driver, waits for the
//! answer and repeats it. See src/rust/host/tool_broker.zig.
const std = @import("std");
const builtin = @import("builtin");
const os_fast = @import("fast/os_fast.zig");
const Io = std.Io;
const S = []const u8;
const native_tool = @import("rust/host/native_tool.zig");
const Request = native_tool.Request;
const File = @import("rust/host/probes.zig").File;
const fmt = std.fmt;
const process = std.process;
const fs = std.fs;
const mem = std.mem;
const assert = std.debug.assert;

pub fn main(init: process.Init) !void {
    if (builtin.os.tag != .windows) try base(init);
    ask(init) catch |err| {
        // Its own fault is no answer either.
        std.debug.print("tool request: {t}\n", .{err});
        while (true) try Io.sleep(init.io, .fromSeconds(60), .awake);
    };
}

/// Returns when the name is not one of the base set.
fn base(init: process.Init) !void {
    const programs = @import("base/programs.zig");
    const shell = @import("base/sh.zig");
    const tool = @import("base/tool.zig");
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    const kind = programs.find(fs.path.basename(args[0])) orelse return;
    const words = try a.alloc(S, args.len);
    for (words, args) |*to, word| to.* = word;
    words[0] = fs.path.basename(args[0]);
    var env: tool.Env = .empty;
    for (init.environ_map.keys(), init.environ_map.values()) |name, value| try env.put(a, name, value);
    // The shell runs every program of the set in itself. `"$0" "$@"` is the program with its own words.
    const line = if (kind == .shell)
        words
    else
        try mem.concat(a, S, &.{ &.{ "sh", "-c", "\"$0\" \"$@\"" }, words });
    process.exit(shell.run(a, line, &env, @import("base/refuse.zig").now));
}

fn programName(arg0: S) S {
    const name = fs.path.basename(arg0);
    if (builtin.os.tag == .windows and std.ascii.endsWithIgnoreCase(name, ".exe")) {
        return name[0 .. name.len - 4];
    }
    return name;
}

fn nameEql(x: S, y: S) bool {
    return if (builtin.os.tag == .windows) std.ascii.eqlIgnoreCase(x, y) else mem.eql(u8, x, y);
}

fn isBaseTool(name: S) bool {
    for (@import("base/names.zig").all) |entry| {
        if (nameEql(name, entry)) return true;
    }
    return false;
}

fn ask(init: process.Init) !void {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    // Without the directory no refusal could reach the driver, and a failed
    // status would be a wrong answer. Wait for the supervisor's limit.
    const root = init.environ_map.get("BLAZE_TOOLS") orelse while (true) try Io.sleep(io, .fromSeconds(60), .awake);
    const cwd = Io.Dir.cwd();
    const program = programName(args[0]);
    const raw_args: []const S = @ptrCast(args[1..]);
    const here = try cwd.realPathFileAlloc(io, ".", a);
    const unsupported_base = builtin.os.tag == .windows and isBaseTool(program);
    var files: std.ArrayList(File) = .empty;
    var stdin_b64: ?S = null;
    var stdin_too_large = false;
    if (!unsupported_base and nameEql(program, "rustc")) {
        for (raw_args) |arg| {
            if (mem.eql(u8, arg, "-")) {
                try files.append(a, .{ .name = arg, .text = try readStdin(a, io) });
            } else if (arg.len != 0 and arg[0] != '-') {
                // A name that is no file is no source: the driver says so if it needed one.
                const info = cwd.statFile(io, arg, .{}) catch continue;
                if (info.kind == .file) {
                    try files.append(
                        a,
                        .{
                            .name = arg,
                            .text = try cwd.readFileAlloc(io, arg, a, .limited(native_tool.stdin_limit_bytes)),
                        },
                    );
                }
            }
        }
    } else if (!unsupported_base and shimReadsStdin(a, io, program, raw_args)) {
        if (readStdin(a, io)) |raw| {
            const encoded = try a.alloc(u8, std.base64.standard.Encoder.calcSize(raw.len));
            stdin_b64 = std.base64.standard.Encoder.encode(encoded, raw);
        } else |err| switch (err) {
            error.StreamTooLong => stdin_too_large = true,
            else => return err,
        }
    }
    const base_args = [_]S{program};
    const request: Request = if (unsupported_base) .{
        .files = &.{},
        .program = "+unsupported",
        .cwd = here,
        .args = &base_args,
    } else .{
        .files = files.items,
        .stdin_b64 = stdin_b64,
        .stdin_too_large = stdin_too_large,
        .program = program,
        .cwd = here,
        .args = raw_args,
    };
    const pid = if (builtin.os.tag == .windows) os_fast.Win.GetCurrentProcessId() else std.c.getpid();
    const name = try fmt.allocPrint(a, "{d}-{d}", .{ pid, Io.Clock.awake.now(io).nanoseconds });
    const part = try fmt.allocPrint(a, "{s}/ask/{s}.part", .{ root, name });
    try cwd.writeFile(io, .{
        .sub_path = part,
        .data = try fmt.allocPrint(a, "{f}", .{std.json.fmt(request, .{})}),
        .flags = .{ .exclusive = true },
    });
    try cwd.rename(part, cwd, try fmt.allocPrint(a, "{s}/ask/{s}.json", .{ root, name }), io);
    const status = while (true) {
        break cwd.readFileAlloc(
            io,
            try fmt.allocPrint(a, "{s}/answer/{s}.status", .{ root, name }),
            a,
            .limited(16),
        ) catch |err| switch (err) {
            error.FileNotFound => {
                try Io.sleep(io, .fromMilliseconds(1), .awake);
                continue;
            },
            else => return err,
        };
    };
    for ([_]S{ "out", "err" }, [_]Io.File{ .stdout(), .stderr() }) |kind, to| {
        const text = cwd.readFileAlloc(
            io,
            try fmt.allocPrint(a, "{s}/answer/{s}.{s}", .{ root, name, kind }),
            a,
            .limited(64 << 20),
        ) catch |err| switch (err) {
            // A refused command has only a status.
            error.FileNotFound => continue,
            else => return err,
        };
        try to.writeStreamingAll(io, text);
    }
    process.exit(try fmt.parseInt(u8, status, 10));
}

fn readStdin(a: mem.Allocator, io: Io) !S {
    var buffer: [4096]u8 = undefined;
    var in = Io.File.stdin().readerStreaming(io, &buffer);
    return in.interface.allocRemaining(a, .limited(native_tool.stdin_limit_bytes));
}

fn readShimResponseFile(a: mem.Allocator, io: Io, raw_path: S, max_bytes: usize) ?struct { real: S, bytes: S } {
    assert(max_bytes <= native_tool.response_file_limit_bytes);
    if (raw_path.len == 0 or mem.findScalar(u8, raw_path, 0) != null) return null;
    const f: Io.File = if (builtin.os.tag != .windows) blk: {
        const fd = std.posix.openat(
            std.posix.AT.FDCWD,
            raw_path,
            .{ .ACCMODE = .RDONLY, .NONBLOCK = true, .CLOEXEC = true },
            0,
        ) catch return null;
        break :blk .{ .handle = fd, .flags = .{ .nonblocking = true } };
    } else Io.Dir.cwd().openFile(io, raw_path, .{}) catch return null;
    defer f.close(io);
    const info = f.stat(io) catch return null;
    if (info.kind != .file or info.size > max_bytes) return null;
    var real_buf: [fs.max_path_bytes]u8 = undefined;
    const real_len = f.realPath(io, &real_buf) catch return null;
    var out: std.ArrayList(u8) = .empty;
    out.ensureTotalCapacityPrecise(a, @intCast(info.size)) catch return null;
    var chunk: [4096]u8 = undefined;
    var offset: u64 = 0;
    // Terminates: offset advances by at least 1 byte per step and stops at EOF or `max_bytes`.
    while (out.items.len < max_bytes) {
        const want = @min(chunk.len, max_bytes - out.items.len);
        const n = f.readPositionalAll(io, chunk[0..want], offset) catch return null;
        if (n == 0) break;
        if (out.items.len + n > out.capacity) out.ensureTotalCapacityPrecise(a, out.items.len + n) catch return null;
        out.appendSliceAssumeCapacity(chunk[0..n]);
        offset += n;
    } else {
        var extra: [1]u8 = undefined;
        if ((f.readPositionalAll(io, &extra, offset) catch return null) != 0) return null;
    }
    assert(out.items.len <= max_bytes);
    assert(out.capacity <= max_bytes);
    const real = a.dupe(u8, real_buf[0..real_len]) catch return null;
    return .{ .real = real, .bytes = out.items };
}

/// Checks whether a compiler invocation will read stdin after bounded `@<file>` expansion.
/// The driver expands response files independently; on any read/parse/limit error here we
/// return `false` so the request reaches the broker for authoritative refusal.
fn shimReadsStdin(a: mem.Allocator, io: Io, program: S, raw_args: []const S) bool {
    if (!native_tool.isCompiler(program)) return false;
    const has_at = for (raw_args) |arg| {
        if (mem.startsWith(u8, arg, "@")) break true;
    } else false;
    if (!has_at) return native_tool.readsStdin(program, raw_args);
    const Frame = struct { args: []const S, index: usize = 0, path: ?S = null };
    var stack: [native_tool.response_depth_limit + 1]Frame = undefined;
    var depth: usize = 0;
    stack[0] = .{ .args = raw_args };
    var expanded: std.ArrayList(S) = .empty;
    var expanded_bytes: usize = 0;
    var total_read_bytes: usize = 0;
    var files_opened: u32 = 0;
    // Terminates: each step advances an index, pops a frame, or opens a file (bounded by response_files_limit).
    while (true) {
        assert(depth <= native_tool.response_depth_limit);
        assert(total_read_bytes <= native_tool.response_total_bytes_limit);
        if (stack[depth].index == stack[depth].args.len) {
            if (depth == 0) break;
            depth -= 1;
            continue;
        }
        const arg = stack[depth].args[stack[depth].index];
        stack[depth].index += 1;
        if (!mem.startsWith(u8, arg, "@")) {
            if (expanded.items.len >= native_tool.response_args_limit) return false;
            if (arg.len > native_tool.response_total_bytes_limit - expanded_bytes) return false;
            expanded_bytes += arg.len;
            expanded.append(a, arg) catch return false;
            continue;
        }
        if (depth >= native_tool.response_depth_limit or files_opened >= native_tool.response_files_limit) return false;
        files_opened += 1;
        const max_read = @min(
            native_tool.response_file_limit_bytes,
            native_tool.response_total_bytes_limit - total_read_bytes,
        );
        const loaded = readShimResponseFile(a, io, arg[1..], max_read) orelse return false;
        for (stack[0 .. depth + 1]) |frame| {
            if (frame.path) |active| {
                const same = if (builtin.os.tag == .windows)
                    std.ascii.eqlIgnoreCase(active, loaded.real)
                else
                    mem.eql(u8, active, loaded.real);
                if (same) return false;
            }
        }
        total_read_bytes += loaded.bytes.len;
        var why: S = "";
        const tokens = native_tool.tokenizeResponseFile(
            a,
            loaded.bytes,
            native_tool.response_args_limit + native_tool.response_files_limit,
            native_tool.response_total_bytes_limit,
            &why,
        ) catch return false;
        depth += 1;
        stack[depth] = .{ .args = tokens, .path = loaded.real };
    }
    return native_tool.readsStdin(program, expanded.items);
}
