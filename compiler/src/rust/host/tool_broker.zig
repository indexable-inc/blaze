//! Answers the commands that a confined script starts. `rustc` is answered by
//! the driver itself (probes.zig), `pkg-config` too (libraries.zig), and the C
//! toolchain is run. The script can start only a shim (`src/host_tool_main.zig`), which writes a request and waits.
//! The driver checks it and starts the pinned Zig as a guest of its own, which
//! reads what the script reads and writes to OUT_DIR and a cache that is
//! deleted after the script. Neither has a network.
//!   DIR/ask     the script writes <name>.json here, and nowhere else in DIR
//!   DIR/answer  <name>.out, <name>.err, and last <name>.status
//!   DIR/cache   only the tool sees it
//! A command that is refused, or that hits a limit, fails the script by name.
//! The script would take a failed status alone for the tool's answer.
const std = @import("std");
const host = @import("mod.zig");
const native_tool = @import("native_tool.zig");
const cache = @import("cache.zig");
const probes = @import("probes.zig");
const libraries = @import("libraries.zig");
const apple_sdk = @import("apple_sdk.zig");
const Env = @import("../package/model.zig").Env;
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const Dir = Io.Dir;
const join = std.fs.path.join;
const ArrayList = std.ArrayList;
const debug = std.debug;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const posix = std.posix;
const process = std.process;
const json = std.json;
const base64 = std.base64;

/// The pinned toolchain. `digest` covers the program, its library and the shim.
pub const Tools = struct {
    /// Holds `zig` and `lib`.
    zig: S,
    /// Holds one shim for each of `names`.
    shims: S,
    digest: [32]u8,
    /// The system libraries that a script may link.
    libraries: []const libraries.Library = &.{},
    /// Whether the script builds for this machine, which may then answer for a library that `libraries` lacks.
    machine: bool = false,

    /// What a script can start.
    pub const names = native_tool.names ++ [_]S{ "rustc", "pkg-config" } ++ @import("../../base/names.zig").all;

    pub fn measure(a: A, io: Io, zig: S) ![32]u8 {
        var h = std.crypto.hash.Blake3.init(.{});
        cache.add(&h, &try cache.fileHash(io, Dir.cwd(), try join(a, &.{ zig, "zig" })));
        cache.add(&h, &try cache.snapshot(a, io, try join(a, &.{ zig, "lib" }), .{ .made = &.{} }, null));
        return cache.finish(&h);
    }
};

/// The name in a request of `base/refuse.zig`, which only macOS compiles.
pub const unsupported = "+unsupported";

pub const Options = struct {
    worker: S,
    tools: Tools,
    source: S,
    out: S,
    reads: []const S,
    env: []const Env,
    probes: ?probes.Records,
};

pub const Broker = struct {
    io: Io,
    o: Options,
    dir: S,
    host: S,
    target: S,
    ask: Dir,
    answer: Dir,
    done: std.atomic.Value(bool) = .init(false),
    task: ?Io.Future(void) = null,
    failed: ?anyerror = null,
    why: S = "",
    /// Commands of the C toolchain so far.
    commands: usize = 0,
    /// What the last command that failed wrote. Read it after `finish`.
    said: S = "",
    /// Every command of the C toolchain and what it said, for `<out>.log` of a run that fails.
    log: Io.Writer.Allocating,
    /// What the script asked `rustc`, each once. Read it after `finish`.
    asked: ArrayList(probes.Asked) = .empty,
    /// Says which compiles read the Apple SDK. Made for the first one.
    finder: ?apple_sdk.Finder = null,
    /// The system libraries that it wanted and that are not here, each once. Read it after `finish`.
    missing: ArrayList(S) = .empty,
    /// Whether `pkg-config` answered with a library of this machine, and the `-I` directories of its answers: the C
    /// compiler may then read them and the system's headers. The script itself never reads them.
    headers: bool = false,
    includes: ArrayList(S) = .empty,
    /// One for a request, one for what outlives it. The runner's own allocator belongs to another thread.
    kept: heap.ArenaAllocator,
    arena: heap.ArenaAllocator,
    tool_limits: host.Limits = host.Limits.tool,

    const suffix = ".json";
    const max_request_bytes: usize = 4 << 20;

    comptime {
        const max_stdin_encoded = base64.standard.Encoder.calcSize(native_tool.stdin_limit_bytes);
        debug.assert(max_stdin_encoded + (1 << 20) <= max_request_bytes);
    }

    pub fn init(a: A, io: Io, o: Options) !Broker {
        const dir = try mem.concat(a, u8, &.{ o.out, ".tools" });
        // One that is left belongs to a run that was stopped.
        try Dir.cwd().deleteTree(io, dir);
        for ([_]S{ "ask", "answer", "cache" }) |name| try Dir.cwd().createDirPath(io, try join(a, &.{ dir, name }));
        return .{
            .io = io,
            .o = o,
            .dir = dir,
            .host = try variable(o.env, "HOST"),
            .target = try variable(o.env, "TARGET"),
            .ask = try Dir.cwd().openDir(io, try join(a, &.{ dir, "ask" }), .{ .iterate = true }),
            .answer = try Dir.cwd().openDir(io, try join(a, &.{ dir, "answer" }), .{}),
            .kept = .init(heap.smp_allocator),
            .log = .init(heap.smp_allocator),
            .arena = .init(heap.smp_allocator),
        };
    }

    fn variable(env: []const Env, name: S) !S {
        for (env) |v| if (mem.eql(u8, v.name, name)) return v.value;
        return error.MissingTarget;
    }

    pub fn deinit(b: *Broker) void {
        b.finish();
        b.ask.close(b.io);
        b.answer.close(b.io);
        Dir.cwd().deleteTree(b.io, b.dir) catch |err| debug.print("{s}: {t}\n", .{ b.dir, err });
        b.arena.deinit();
        b.kept.deinit();
        b.log.deinit();
    }

    /// `text`: what the script said. A configure script asks a hundred things, and a refusal has room for the last.
    pub fn keepLog(b: *Broker, a: A, text: []const S) !void {
        for (text) |part| try b.log.writer.writeAll(part);
        try Dir.cwd().writeFile(b.io, .{
            .sub_path = try mem.concat(a, u8, &.{ b.o.out, ".log" }),
            .data = b.log.written(),
        });
    }

    pub fn start(b: *Broker) !void {
        b.task = try b.io.concurrent(serve, .{b});
    }

    /// Returns once no tool runs.
    pub fn finish(b: *Broker) void {
        b.done.store(true, .release);
        if (b.task) |*task| task.await(b.io);
        b.task = null;
    }

    fn serve(b: *Broker) void {
        while (!b.done.load(.acquire)) {
            const found = b.next() catch |err| {
                b.fail(err, "requests");
                // Else the script's clock stands still until the last limit.
                b.ask.deleteTree(b.io, ".") catch {};
                return;
            };
            // Without an answer the script waits, and its supervisor would too.
            if (!found) Io.sleep(b.io, .fromMilliseconds(1), .awake) catch return;
        }
    }

    fn fail(b: *Broker, err: anyerror, why: S) void {
        if (b.failed != null) return;
        b.failed = err;
        b.why = b.kept.allocator().dupe(u8, why[0..@min(why.len, 4096)]) catch "";
    }

    fn next(b: *Broker) !bool {
        _ = b.arena.reset(.retain_capacity);
        const a = b.arena.allocator();
        var it = b.ask.iterate();
        while (try it.next(b.io)) |entry| {
            if (!mem.endsWith(u8, entry.name, suffix)) continue;
            const file = try a.dupe(u8, entry.name);
            const name = file[0 .. file.len - suffix.len];
            var why: S = file;
            const status: S = if (b.answered(a, file, name, &why)) |code| code else |err| blk: {
                b.fail(err, why);
                break :blk "1";
            };
            try b.write(a, name, ".status", status);
            // The script's clock runs again from here.
            try b.ask.deleteFile(b.io, file);
            return true;
        }
        return false;
    }

    /// The script writes every byte of a request, so nothing in it is followed or trusted.
    fn answered(b: *Broker, a: A, file: S, name: S, why: *S) !S {
        // Later commands of a script that failed already.
        if (b.failed != null) return "1";
        const text = blk: {
            const f = try b.ask.openFile(b.io, file, .{ .follow_symlinks = false });
            defer f.close(b.io);
            const info = try f.stat(b.io);
            if (info.kind != .file or info.size > max_request_bytes) return error.InvalidToolRequest;
            const bytes = try a.alloc(u8, @intCast(info.size));
            if (try f.readPositionalAll(b.io, bytes, 0) != bytes.len) return error.InvalidToolRequest;
            break :blk bytes;
        };
        const request = json.parseFromSliceLeaky(native_tool.Request, a, text, .{}) catch
            return error.InvalidToolRequest;
        if (mem.eql(u8, request.program, unsupported)) {
            why.* = if (request.args.len == 1) request.args[0] else return error.InvalidToolRequest;
            return error.UnsupportedBaseProgram;
        }
        why.* = request.cwd;
        if (!try b.granted(a, request.cwd)) return error.ToolOutsideGrants;
        if (mem.eql(u8, request.program, "rustc")) return b.probed(a, name, request, why);
        if (mem.eql(u8, request.program, "pkg-config")) return b.library(a, name, request.args);
        const call: native_tool.Call = .{
            .host = b.host,
            .source = b.o.source,
            .out = b.o.out,
            .nowhere = try join(a, &.{ b.dir, "cache", "null" }),
        };
        why.* = file;
        const stdin_text = try stdinInput(a, request, why);
        if (native_tool.unknown(call, request.program, request.args)) |no| {
            try b.write(a, name, ".err", try fmt.allocPrint(a, "{s}: \"{s}\"\n", no));
            return "1";
        }
        if (try native_tool.told(a, request.args)) |words| {
            try b.write(a, name, ".out", words);
            return "0";
        }
        const command = try native_tool.argv(a, call, request, why);
        why.* = request.program;
        // The output would be refused in the end, after all that is still to compile. The first command comes after the
        // links of cxx-build. Each time the number doubles, one look more costs little.
        b.commands += 1;
        if (std.math.isPowerOfTwo(b.commands)) {
            if (try cache.escape(a, b.io, b.o.out, try mem.concat(a, S, &.{ &.{b.o.source}, b.o.reads }))) |link| {
                why.* = link;
                return error.UnsupportedHostFile;
            }
        }
        const sdk = try b.apple(a, request.cwd, command, stdin_text, why);
        const ran = if (sdk) |one|
            try b.runWithStdin(
                a,
                request.cwd,
                try mem.concat(a, S, &.{ command, &try one.flags(a) }),
                &.{one.dir},
                stdin_text,
            )
        else if (b.headers and (mem.eql(u8, command[0], "cc") or mem.eql(u8, command[0], "c++"))) ran: {
            // After a library of this machine, a compiler reads its headers, and those of the system after Zig's, as
            // with the SDK. `ar` would take `-idirafter` for its letters.
            const system = try libraries.present(a, b.io, &libraries.include);
            var words: ArrayList(S) = .empty;
            try words.appendSlice(a, command);
            for (system) |dir| try words.appendSlice(a, &.{ "-idirafter", dir });
            break :ran try b.runWithStdin(
                a,
                request.cwd,
                words.items,
                try mem.concat(a, S, &.{ system, b.includes.items }),
                stdin_text,
            );
        } else try b.runWithStdin(a, request.cwd, command, &.{}, stdin_text);
        try b.log.writer.print("+ {s} {f}\n{s}", .{ request.program, json.fmt(request.args, .{}), ran.stderr });
        host.Runner.ended(ran.term) catch |err| {
            why.* = try fmt.allocPrint(a, "{s}: {s}", .{
                request.program,
                try b.tool_limits.met(a, ran.term) orelse ran.stderr,
            });
            if (err != error.HostGuestFailed) return err;
            // The words of our own confinement and of a machine that ran out, never of the source. Linux refuses a file
            // with the error that a file's own mode also gives, so there a script that takes the right to read from its
            // own source is refused by name too, and does not see the compiler's error.
            const refusals: []const S = if (@import("builtin").os.tag == .linux)
                &.{ "Operation not permitted", "PermissionDenied", "Permission denied", "AccessDenied" }
            else
                &.{ "Operation not permitted", "PermissionDenied" };
            for (refusals) |words| if (mem.find(u8, ran.stderr, words) != null) return error.ToolOutsideGrants;
            for ([_]S{
                "File too large",         "Too many open files",
                "ProcessFdQuotaExceeded", "Resource temporarily unavailable",
                "SystemResources",        "No space left",
                "NoSpaceLeft",            "OutOfMemory",
            }) |words| {
                if (mem.find(u8, ran.stderr, words) != null) return error.HostToolKilled;
            }
            // cc-rs asks every compiler `-?` to know a clang-cl by its help, so this refusal is no reason of the
            // script.
            const asks = for (request.args) |arg| {
                if (mem.eql(u8, arg, "-?")) break true;
            } else false;
            if (!asks) b.said = try b.kept.allocator().dupe(u8, why.*[0..@min(why.len, 4096)]);
        };
        try b.write(a, name, ".out", ran.stdout);
        try b.write(a, name, ".err", ran.stderr);
        return if (ran.term.exited == 0) "0" else "1";
    }

    /// Extracts and decodes bounded standard input for a C/C++ command that reads `-`, and rejects mismatched payloads.
    fn stdinInput(a: A, request: native_tool.Request, why: *S) error{ OutOfMemory, InvalidToolRequest }!?S {
        if (request.files.len != 0) return error.InvalidToolRequest;
        if (!native_tool.readsStdin(request.program, request.args)) {
            if (request.stdin_b64 != null or request.stdin_too_large) return error.InvalidToolRequest;
            return null;
        }
        if (request.stdin_too_large) {
            why.* = fmt.comptimePrint("standard input exceeds {d} bytes", .{native_tool.stdin_limit_bytes});
            return error.InvalidToolRequest;
        }
        const encoded = request.stdin_b64 orelse return error.InvalidToolRequest;
        const decoded_len = base64.standard.Decoder.calcSizeForSlice(encoded) catch
            return error.InvalidToolRequest;
        if (decoded_len > native_tool.stdin_limit_bytes) {
            why.* = fmt.comptimePrint("standard input exceeds {d} bytes", .{native_tool.stdin_limit_bytes});
            return error.InvalidToolRequest;
        }
        const decoded = try a.alloc(u8, decoded_len);
        base64.standard.Decoder.decode(decoded, encoded) catch return error.InvalidToolRequest;
        return decoded;
    }

    /// The SDK, if `command` compiles for macOS and names a header that only the SDK has. The script's record then
    /// holds which one it was. The script itself never reads it.
    fn apple(b: *Broker, a: A, cwd: S, command: []const S, stdin_text: ?S, why: *S) !?apple_sdk.Sdk {
        if (command.len < 4 or !mem.eql(u8, command[1], "-target") or mem.find(u8, command[2], "-macos") == null) {
            return null;
        }
        const keep = b.kept.allocator();
        if (b.finder == null) {
            b.finder = .{
                .a = keep,
                .io = b.io,
                .zig = try join(keep, &.{ b.o.tools.zig, "lib" }),
                .fixed = try mem.concat(keep, S, &.{ &.{b.o.source}, b.o.reads }),
                .out = b.o.out,
            };
        }
        const finder = &b.finder.?;
        const header = try finder.needWithStdin(a, cwd, command[3..], stdin_text) orelse return null;
        const asked = apple_sdk.asked(finder.sdk);
        for (b.asked.items) |old| {
            if (std.meta.eql(old, asked)) break;
        } else {
            try b.asked.append(keep, asked);
            if (b.o.probes) |records| if (finder.sdk) |sdk| try records.named(a, asked, sdk.version, sdk.build);
        }
        why.* = header;
        return finder.sdk orelse error.MissingAppleSdk;
    }

    fn probed(b: *Broker, a: A, name: S, r: native_tool.Request, why: *S) !S {
        why.* = try fmt.allocPrint(a, "{f}", .{json.fmt(r.args, .{})});
        const records = b.o.probes orelse return error.UnansweredCompilerProbe;
        const q: probes.Question = try .placed(a, b.host, b.target, r.args, r.files, b.o.source, b.o.out);
        var asked: probes.Asked = undefined;
        const kind: S, const text: S, const status: S = switch (try records.answer(a, q, &asked)) {
            .stdout => |text| .{ ".out", text, "0" },
            .rejected => |text| .{ ".err", try mem.concat(a, u8, &.{ "error: ", text, "\n" }), "1" },
            .gap => |text| {
                why.* = try fmt.allocPrint(a, "{s}: {s}", .{ text, why.* });
                return error.UnansweredCompilerProbe;
            },
        };
        for (b.asked.items) |old| {
            if (std.meta.eql(old, asked)) break;
        } else try b.asked.append(b.kept.allocator(), asked);
        try b.write(a, name, kind, text);
        return status;
    }

    fn library(b: *Broker, a: A, name: S, args: []const S) !S {
        const keep = b.kept.allocator();
        var have: ArrayList(libraries.Library) = .empty;
        try have.appendSlice(a, b.o.tools.libraries);
        // What the tool set lacks, this machine may have: each name that the script asked for is in its record.
        if (b.o.tools.machine and try libraries.answer(a, have.items, args) == .missing) {
            for (try libraries.asks(a, args)) |want| {
                const found = try libraries.machine(keep, b.io, &libraries.places, want);
                const asked = libraries.asked(want, found);
                for (b.asked.items) |old| {
                    if (std.meta.eql(old, asked)) break;
                } else {
                    try b.asked.append(keep, asked);
                    if (b.o.probes) |records| try records.library(a, asked, want);
                }
                const lib = found.library orelse continue;
                try have.append(a, lib);
                b.headers = true;
                try b.includes.appendSlice(keep, try libraries.headers(keep, b.io, lib));
            }
        }

        const text = switch (try libraries.answer(a, have.items, args)) {
            .stdout => |text| {
                try b.write(a, name, ".out", text);
                return "0";
            },
            .missing => |what| blk: {
                for (b.missing.items) |old| {
                    if (mem.eql(u8, old, what)) break;
                } else try b.missing.append(b.kept.allocator(), try b.kept.allocator().dupe(u8, what));
                break :blk try fmt.allocPrint(a, "Package {s} was not found in the pkg-config search path.\n", .{what});
            },
            .unknown => |what| try fmt.allocPrint(a, "pkg-config: {s}\n", .{what}),
        };
        try b.write(a, name, ".err", text);
        return "1";
    }

    /// `more`: what only this command reads.
    pub fn run(b: *Broker, a: A, cwd: S, command: []const S, more: []const S) !process.RunResult {
        return b.runWithStdin(a, cwd, command, more, null);
    }

    /// Runs a C toolchain command, optionally staging bounded standard input read-only in the tool cache.
    pub fn runWithStdin(
        b: *Broker,
        a: A,
        cwd: S,
        command: []const S,
        more: []const S,
        stdin_text: ?S,
    ) !process.RunResult {
        var stdin_path: ?S = null;
        defer if (stdin_path) |path| {
            Dir.cwd().deleteFile(b.io, path) catch |err| switch (err) {
                error.FileNotFound => {},
                else => debug.print("{s}: {t}\n", .{ path, err }),
            };
        };
        if (stdin_text) |text| {
            debug.assert(text.len <= native_tool.stdin_limit_bytes);
            const path = try join(a, &.{ b.dir, "cache", "stdin" });
            const f = try Dir.cwd().createFile(b.io, path, .{ .exclusive = true });
            stdin_path = path;
            defer f.close(b.io);
            try f.writeStreamingAll(b.io, text);
        }
        if (@import("builtin").os.tag == .linux) {
            // One broker services commands serially. Keep the intermediate out of the script's output.
            const temporary = try join(a, &.{ b.dir, "cache", "assembly.s" });
            if (try native_tool.assembly(a, command, temporary)) |jobs| {
                defer Dir.cwd().deleteFile(b.io, temporary) catch {};
                const pre = try b.job(a, cwd, jobs.preprocess, more, stdin_path, null);
                if (pre.term != .exited or pre.term.exited != 0) return pre;
                return b.job(a, cwd, jobs.assemble, more, null, pre);
            }
        }
        return b.job(a, cwd, command, more, stdin_path, null);
    }

    /// Both jobs share the command's output budget and report diagnostics in order.
    fn job(
        b: *Broker,
        a: A,
        cwd: S,
        command: []const S,
        more: []const S,
        stdin_path: ?S,
        prior: ?process.RunResult,
    ) !process.RunResult {
        const zig = try join(a, &.{ b.o.tools.zig, "zig" });
        const lib = try join(a, &.{ b.o.tools.zig, "lib" });
        const store = try join(a, &.{ b.dir, "cache" });
        var args: ArrayList(S) = .empty;
        try args.appendSlice(
            a,
            &.{ b.o.worker, try b.tool_limits.text(a), zig, b.o.source, b.o.out, "+tool", store, cwd },
        );
        if (stdin_path) |path| try args.appendSlice(a, &.{ "+stdin", path });
        try args.append(a, lib);
        try args.appendSlice(a, b.o.reads);
        try args.appendSlice(a, more);
        for ([_]S{
            "ZIG_GLOBAL_CACHE_DIR",
            "ZIG_LOCAL_CACHE_DIR",
            "TMPDIR",
            "ZIG_LIB_DIR",
        }, [_]S{ store, store, store, lib }) |name, value| {
            try args.append(a, try mem.concat(a, u8, &.{ name, "=", value }));
        }
        // The worker puts the program's own name in its place.
        try args.append(a, "--");
        try args.appendSlice(a, command);
        var clean = process.Environ.Map.init(a);
        var result = try process.run(a, b.io, .{
            .argv = args.items,
            .environ_map = &clean,
            .stdout_limit = .limited((64 << 20) - if (prior) |p| p.stdout.len else 0),
            .stderr_limit = .limited((8 << 20) - if (prior) |p| p.stderr.len else 0),
        });
        if (prior) |p| {
            if (p.stdout.len != 0) result.stdout = try mem.concat(a, u8, &.{ p.stdout, result.stdout });
            if (p.stderr.len != 0) result.stderr = try mem.concat(a, u8, &.{ p.stderr, result.stderr });
        }
        return result;
    }

    fn granted(b: *Broker, a: A, path: S) !bool {
        if (path.len < 2 or path[0] != '/' or mem.findScalar(u8, path, 0) != null) return false;
        if (!mem.eql(u8, path, Dir.cwd().realPathFileAlloc(b.io, path, a) catch return false)) return false;
        const roots = try mem.concat(a, S, &.{ &.{ b.o.source, b.o.out }, b.o.reads });
        for (roots) |root| {
            if (mem.startsWith(u8, path, root) and (path.len == root.len or path[root.len] == '/')) return true;
        }
        return false;
    }

    /// The shim reads a file once it is whole.
    fn write(b: *Broker, a: A, name: S, kind: S, text: S) !void {
        const part = try mem.concat(a, u8, &.{ name, kind, ".part" });
        try b.answer.writeFile(b.io, .{ .sub_path = part, .data = text, .flags = .{ .exclusive = true } });
        try b.answer.rename(part, b.answer, try mem.concat(a, u8, &.{ name, kind }), b.io);
    }
};

const testing = std.testing;

/// `tool` is the toolchain's directory: the pinned one, or the hostile fixture as `zig`.
const Fixture = struct {
    arena: heap.ArenaAllocator,
    root: S,
    runner: host.Runner,
    count: usize = 0,
    secret: S,
    zig: S,

    fn init(f: *Fixture, tool: S) !void {
        if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
        const root = testing.environ.getPosix("BLAZE_HOST_FIXTURE") orelse return error.SkipZigTest;
        f.* = .{
            .arena = .init(testing.allocator),
            .root = root,
            .runner = undefined,
            .secret = undefined,
            .zig = undefined,
        };
        const a = f.arena.allocator();
        f.secret = try join(a, &.{ root, "secret" });
        const zig = if (tool.len != 0)
            try join(a, &.{ root, tool })
        else
            fs.path.dirname(testing.environ.getPosix("BLAZE_HOST_ZIG").?).?;
        f.zig = try join(a, &.{ zig, "zig" });
        f.runner = .{
            .io = testing.io,
            .worker = try join(a, &.{ root, "worker" }),
            .program = .{ .script = .{ .zig = zig, .shims = try join(a, &.{ root, "shims" }), .digest = @splat(0) } },
        };
    }

    fn out(f: *Fixture, name: S) !S {
        f.count += 1;
        const path = try fmt.allocPrint(f.arena.allocator(), "{s}/tool-{s}-{d}", .{ f.root, name, f.count });
        try Dir.cwd().createDir(testing.io, path, .default_dir);
        return path;
    }

    const Ran = struct { S, @typeInfo(@typeInfo(@TypeOf(host.Runner.run)).@"fn".return_type.?).error_union.payload };

    /// With programs already in OUT_DIR: a script might be refused the mode, and then their start would show nothing.
    fn child(f: *Fixture, case: S) !Ran {
        const a = f.arena.allocator();
        const dir = try f.out(case);
        for ([_]struct { S, posix.mode_t }{
            .{ "plain", 0o755 },
            .{ "setuid", 0o4755 },
            .{ "setgid", 0o2755 },
        }) |file| {
            const path = try join(a, &.{ dir, file[0] });
            try Dir.cwd().copyFile(try join(a, &.{ f.root, "tool_fixture" }), Dir.cwd(), path, testing.io, .{});
            try testing.expectEqual(0, std.c.chmod(try a.dupeSentinel(u8, path, 0), file[1]));
            const info = try Dir.cwd().statFile(testing.io, path, .{});
            // The system drops the bit without an error where the group of the directory is not one of the user's.
            try testing.expectEqual(file[1], info.permissions.toMode() & 0o7777);
        }
        return f.in(dir, try mem.concat(a, u8, &.{ "child-", case }));
    }

    fn script(f: *Fixture, case: S) !Ran {
        return f.in(try f.out(case), case);
    }

    fn in(f: *Fixture, dir: S, case: S) !Ran {
        const a = f.arena.allocator();
        const env = [_]Env{
            .{ .name = "CASE", .value = case },
            .{ .name = "HOST", .value = "aarch64-apple-darwin" },
            .{ .name = "TARGET", .value = "aarch64-apple-darwin" },
            .{ .name = "PATH", .value = try join(a, &.{ f.root, "shims" }) },
            .{ .name = "TMPDIR", .value = try @import("environment.zig").temporary(a, dir) },
            .{ .name = "SECRET", .value = f.secret },
            .{ .name = "ZIG", .value = f.zig },
        };
        const result = try f.runner.run(
            a,
            try join(a, &.{ f.root, "tool_fixture" }),
            try join(a, &.{ f.root, "csrc" }),
            dir,
            &env,
        );
        try testing.expectError(
            error.FileNotFound,
            Dir.cwd().access(testing.io, try mem.concat(a, u8, &.{ dir, ".tools" }), .{}),
        );
        return .{ dir, result };
    }
};

test "rust.host a confined script compiles C, twice with the same bytes" {
    var f: Fixture = undefined;
    try f.init("");
    defer f.arena.deinit();
    const a = f.arena.allocator();
    var made: [2][2]S = undefined;
    for (&made) |*files| {
        const dir, const result = f.script("build") catch |err| {
            debug.print("{s}\n", .{f.runner.diagnostic});
            return err;
        };
        try testing.expectEqualStrings("cc=1\ncc=0\nar=0\n", result.stdout);
        for (files, [_]S{ "t.o", "libt.a" }) |*file, name| {
            file.* = try Dir.cwd().readFileAlloc(testing.io, try join(a, &.{ dir, name }), a, .limited(1 << 20));
        }
        try testing.expect(files[0].len > 0 and mem.find(u8, files[0], f.root) == null);
    }
    for ([_]S{ "flags", "null", "version" }) |case| try testing.expectStringEndsWith((f.script(case) catch |err| {
        debug.print("{s}: {s}\n", .{ case, f.runner.diagnostic });
        return err;
    })[1].stdout, "cc=0\n");
    for (made[0], made[1]) |one, two| try testing.expectEqualStrings(one, two);
    const dir, _ = f.script("cross") catch |err| {
        debug.print("cross: {s}\n", .{f.runner.diagnostic});
        return err;
    };
    try testing.expectStringStartsWith(
        try Dir.cwd().readFileAlloc(testing.io, try join(a, &.{ dir, "t.o" }), a, .limited(1 << 20)),
        "\x7fELF",
    );
    const with, const wrote = try f.script("temporary");
    try testing.expectEqualStrings("write 0\n", wrote.stdout);
    var left = try Dir.cwd().openDir(testing.io, with, .{ .iterate = true });
    defer left.close(testing.io);
    var it = left.iterate();
    try testing.expect(try it.next(testing.io) == null);
}

test "rust.host only the C compiler reads the Apple SDK, and nothing beside it" {
    var f: Fixture = undefined;
    try f.init("");
    defer f.arena.deinit();
    const a = f.arena.allocator();
    const sdk = try apple_sdk.installed(a, testing.io) orelse return error.SkipZigTest;
    _ = try f.script("flags");
    try testing.expect(!apple_sdk.among(f.runner.asked));
    _, const compiled = f.script("sdk") catch |err| {
        debug.print("{s}\n", .{f.runner.diagnostic});
        return err;
    };
    try testing.expectEqualStrings("cc=0\n", compiled.stdout);
    try testing.expectEqualDeep(&[_]probes.Asked{apple_sdk.asked(sdk)}, f.runner.asked);
    const settings = try join(a, &.{ sdk.dir, "SDKSettings.json" });

    const beside = try join(a, &.{ fs.path.dirname(fs.path.dirname(sdk.dir).?).?, "usr/bin/clang" });
    try Dir.cwd().access(testing.io, beside, .{});
    f.secret = settings;
    try testing.expectEqualStrings("read 1\n", (try f.script("read"))[1].stdout);
    var h: Fixture = undefined;
    try h.init("hostile");
    defer h.arena.deinit();
    const src = try join(a, &.{ f.root, "csrc" });
    var b = try Broker.init(a, testing.io, .{
        .worker = f.runner.worker,
        .tools = h.runner.program.?.script.?,
        .source = src,
        .out = try f.out("sdk"),
        .reads = &.{},
        .probes = null,
        .env = &.{
            .{ .name = "HOST", .value = "aarch64-apple-darwin" },
            .{ .name = "TARGET", .value = "aarch64-apple-darwin" },
        },
    });
    defer b.deinit();
    for ([_]struct { S, S, S }{
        .{ "read", settings, "0" },  .{ "read", beside, "1" }, .{ "exec", beside, "1" },
        .{ "write", settings, "1" },
    }) |case| {
        const ran = try b.run(a, src, &.{ case[0], case[1] }, &.{sdk.dir});
        try testing.expectEqualStrings(try fmt.allocPrint(a, "{s} {s}\n", .{ case[0], case[2] }), ran.stdout);
    }
}

test "rust.host a supervisor that is stopped stops its script" {
    // A process has no signals there.
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    var f: Fixture = undefined;
    try f.init("");
    defer f.arena.deinit();
    const a = f.arena.allocator();
    const io = testing.io;
    const dir = try f.out("wait");
    var clean = process.Environ.Map.init(a);
    var worker = try process.spawn(io, .{
        .argv = &.{
            f.runner.worker,
            try host.Limits.program.text(a),
            try join(a, &.{ f.root, "tool_fixture" }),
            try join(a, &.{ f.root, "csrc" }),
            dir,
            "+exec",
            "CASE=wait",
            try mem.concat(a, u8, &.{ "OUT_DIR=", dir }),
        },
        .environ_map = &clean,
    });
    const pid = for (0..5000) |_| {
        const text = Dir.cwd().readFileAlloc(io, try join(a, &.{ dir, "pid" }), a, .limited(32)) catch "";
        if (mem.endsWith(u8, text, "\n")) break try fmt.parseInt(posix.pid_t, text[0 .. text.len - 1], 10);
        try Io.sleep(io, .fromMilliseconds(1), .awake);
    } else return error.ScriptDidNotStart;
    try posix.kill(worker.id.?, .TERM);
    try testing.expectEqual(process.Child.Term{ .exited = 71 }, try worker.wait(io));
    try testing.expectError(error.ProcessNotFound, posix.kill(pid, @fromBackingInt(@intCast(0))));
}

test "rust.host a refused command or a limit fails the script by name" {
    var f: Fixture = undefined;
    try f.init("");
    defer f.arena.deinit();
    for ([_]struct { S, anyerror, S }{
        .{ "flag", error.UnsupportedNativeFlag, "-fplugin=x.so" },
        .{ "outside", error.NativeOutputOutsideOutDir, "t.o" },
        .{ "limit", error.HostToolKilled, "cc" },
        .{ "junk", error.InvalidToolRequest, "x.json" },
        .{ "base-refuses", error.UnsupportedBaseProgram, "ls: the option -S" },
        .{
            "secret",
            error.ToolOutsideGrants,
            if (@import("builtin").os.tag == .linux) "Permission denied" else "Operation not permitted",
        },
        .{ "escape", error.UnsupportedHostFile, "x.h leads to " },
    }) |case| {
        try testing.expectError(case[1], f.script(case[0]));
        errdefer debug.print("{s}: {s}\n", .{ case[0], f.runner.diagnostic });
        try testing.expect(mem.find(u8, f.runner.diagnostic, case[2]) != null);
        try testing.expect(mem.find(u8, f.runner.diagnostic, "SECRET") == null);
    }
}

test "rust.host a script runs a configure script that starts what it compiled, and make" {
    var f: Fixture = undefined;
    try f.init("");
    defer f.arena.deinit();
    const dir, const result = f.script("base") catch |err| {
        debug.print("{s}\n", .{f.runner.diagnostic});
        return err;
    };
    try testing.expectEqualStrings(
        "unknown 1\ncompiler works\nsize 8\n8\ne.o: e.c\nno input\nmade f\nsh=0\nran a b\nspawn 0\nran c\n",
        result.stdout,
    );
    const a = f.arena.allocator();
    try testing.expectError(
        error.FileNotFound,
        Dir.cwd().access(
            testing.io,
            try join(a, &.{ dir, "..", try mem.concat(a, u8, &.{ fs.path.basename(dir), ".log" }) }),
            .{},
        ),
    );
    try testing.expectEqualStrings(
        "#define SIZE 8\n",
        try Dir.cwd().readFileAlloc(testing.io, try join(a, &.{ dir, "config.h" }), a, .limited(64)),
    );
}

test "rust.host a script starts programs below its OUT_DIR, which have its confinement and its limits" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    var f: Fixture = undefined;
    try f.init("hostile");
    defer f.arena.deinit();
    const a = f.arena.allocator();
    const io = testing.io;
    // "1" is the sandbox's refusal. `plain` shows that only the mode is what stops the two after it.
    for ([_][2]S{
        .{ "plain", "plain 0" },     .{ "setuid", "setuid 1" },     .{ "setgid", "setgid 1" },
        .{ "symlink", "symlink 1" }, .{ "hardlink", "hardlink 1" }, .{ "dots", "dots 1" },
        .{ "script", "script 1" },   .{ "write-out", "write 0" },   .{ "become", "write 0" },
        .{ "connect", "connect 1" }, .{ "read", "read 1" },         .{ "write", "write 1" },
        .{ "exec", "exec 1" },
    }) |case| {
        const result = try f.child(case[0]);
        errdefer debug.print("child {s}: {s}\n", .{ case[0], result[1].stdout });
        try testing.expectEqualStrings(case[1], mem.trimEnd(u8, result[1].stdout, "\n"));
    }

    const dir, _ = try f.child("leave");
    const text = try Dir.cwd().readFileAlloc(io, try join(a, &.{ dir, "pid" }), a, .limited(32));
    const pid = try fmt.parseInt(posix.pid_t, mem.trimEnd(u8, text, "\n"), 10);
    try testing.expectError(error.ProcessNotFound, posix.kill(pid, @fromBackingInt(@intCast(0))));

    try testing.expectError(error.HostProcessesExceeded, f.child("swarm"));
    // Four processes, each below the limit that they exceed together.
    var small = host.Limits.program;
    small.memory = 256 << 20;
    f.runner.limits = small;
    try testing.expectError(error.HostMemoryExceeded, f.child("grow"));
    small = host.Limits.program;
    small.cpu = 1;
    f.runner.limits = small;
    try testing.expectError(error.HostTimeExceeded, f.child("burn"));
    // Only the seconds that nothing works in count for this one.
    small = host.Limits.program;
    small.wall = 1;
    f.runner.limits = small;
    _ = try f.child("work");
    try testing.expectError(error.HostTimeExceeded, f.child("sleep"));
    f.runner.limits = null;

    // As proc macros run.
    f.runner.program.?.script = null;
    try testing.expectEqualStrings("become 1\n", (try f.child("become"))[1].stdout);
}

test "rust.host only a script with tools reads the random devices" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    var f: Fixture = undefined;
    try f.init("hostile");
    defer f.arena.deinit();
    const refused = " 1\nwrite 1\nboth 1\n";
    const read = " 0\nwrite 1\nboth 1\n";
    const others = "/dev/zero" ++ refused ++ "/dev/ptmx" ++ refused;
    try testing.expectEqualStrings(
        "getentropy 0\n/dev/urandom" ++ read ++ "/dev/random" ++ read ++ others,
        (try f.script("devices"))[1].stdout,
    );
    f.runner.program.?.script = null;
    try testing.expectEqualStrings(
        "getentropy 0\n/dev/urandom" ++ refused ++ "/dev/random" ++ refused ++ others,
        (try f.script("devices"))[1].stdout,
    );
}

test "rust.host neither a script nor its tool reaches past its grants" {
    var f: Fixture = undefined;
    try f.init("hostile");
    defer f.arena.deinit();
    const a = f.arena.allocator();
    const eperm = "1";
    for ([_]S{ "connect", "exec", "zig", "read", "write", "fifo", "link", "answer" }) |case| {
        _, const result = try f.script(case);
        const said = mem.trimEnd(u8, result.stdout, "\n");
        errdefer debug.print("script {s}: {s}\n", .{ case, said });
        try testing.expect(mem.endsWith(u8, said, " " ++ eperm));
    }
    const src = try join(a, &.{ f.root, "csrc" });
    const dir = try f.out("direct");
    var b = try Broker.init(a, testing.io, .{
        .worker = f.runner.worker,
        .tools = f.runner.program.?.script.?,
        .source = src,
        .out = dir,
        .reads = &.{},
        .probes = null,
        .env = &.{
            .{ .name = "HOST", .value = "aarch64-apple-darwin" },
            .{ .name = "TARGET", .value = "aarch64-apple-darwin" },
        },
    });
    defer b.deinit();
    const inside = try join(a, &.{ dir, "x" });
    for ([_]struct { S, S, S }{
        .{ "connect", "", eperm },
        .{ "exec", "/bin/ls", eperm },
        .{ "exec", b.o.worker, eperm },
        .{ "read", f.secret, eperm },
        .{ "write", try join(a, &.{ src, "x" }), eperm },
        .{ "write", try join(a, &.{ b.dir, "answer", "x" }), eperm },
        .{ "write", inside, "0" },
        .{ "read", inside, "0" },
    }) |case| {
        const ran = try b.run(a, src, &.{ case[0], case[1] }, &.{});
        errdefer debug.print("tool {s} {s}: {s}{s}\n", .{ case[0], case[1], ran.stdout, ran.stderr });
        try testing.expectEqualStrings(try fmt.allocPrint(a, "{s} {s}\n", .{ case[0], case[2] }), ran.stdout);
    }
    b.tool_limits.processes = 16;
    try testing.expectError(
        error.HostProcessesExceeded,
        host.Runner.ended((try b.run(a, src, &.{"forks"}, &.{})).term),
    );
}

fn encodeB64(a: A, raw: S) !S {
    const out = try a.alloc(u8, base64.standard.Encoder.calcSize(raw.len));
    return base64.standard.Encoder.encode(out, raw);
}

fn askBroker(b: *Broker, a: A, name: S, req: native_tool.Request, why: *S) !S {
    const file = try mem.concat(a, u8, &.{ name, ".json" });
    try b.ask.writeFile(b.io, .{ .sub_path = file, .data = try fmt.allocPrint(a, "{f}", .{json.fmt(req, .{})}) });
    defer b.ask.deleteFile(b.io, file) catch |err| switch (err) {
        error.FileNotFound => {},
        else => debug.print("{s}: {t}\n", .{ file, err }),
    };
    return b.answered(a, file, name, why);
}

fn runShim(a: A, io: Io, cc_shim: S, cwd: S, tools_dir: S, args: []const S, input: S) !struct {
    term: process.Child.Term,
    stdout: S,
    stderr: S,
} {
    var env = process.Environ.Map.init(a);
    try env.put("BLAZE_TOOLS", tools_dir);
    var argv: ArrayList(S) = .empty;
    try argv.append(a, cc_shim);
    try argv.appendSlice(a, args);
    var child = try process.spawn(io, .{
        .argv = argv.items,
        .cwd = .{ .path = cwd },
        .environ_map = &env,
        .stdin = .pipe,
        .stdout = .pipe,
        .stderr = .pipe,
    });
    defer child.kill(io);
    try child.stdin.?.writeStreamingAll(io, input);
    child.stdin.?.close(io);
    child.stdin = null;
    var mr_buf: Io.File.MultiReader.Buffer(2) = undefined;
    var mr: Io.File.MultiReader = undefined;
    mr.init(a, io, mr_buf.toStreams(), &.{ child.stdout.?, child.stderr.? });
    defer mr.deinit();
    while (mr.fill(4096, .{ .duration = .{
        .raw = .fromSeconds(30),
        .clock = .awake,
    } })) |_| {} else |err| switch (err) {
        error.EndOfStream => {},
        else => return err,
    }
    try mr.checkAnyError();
    const stdout = try mr.toOwnedSlice(0);
    const stderr = try mr.toOwnedSlice(1);
    return .{ .term = try child.wait(io), .stdout = stdout, .stderr = stderr };
}

test "rust.host broker validates stdin payloads on C toolchain requests" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var why: S = "";

    // Valid ASCII, empty, and binary/control/non-UTF-8 payloads round-trip bit-for-bit.
    const binary = "/* \x00\x01\x1f\xff\xfe */\nint x;\n";
    try t.expectEqualStrings(
        binary,
        (try Broker.stdinInput(a, .{
            .program = "cc",
            .cwd = "/s",
            .args = &.{ "-E", "-" },
            .stdin_b64 = try encodeB64(a, binary),
        }, &why)).?,
    );
    try t.expectEqualStrings(
        "",
        (try Broker.stdinInput(a, .{
            .program = "cc",
            .cwd = "/s",
            .args = &.{ "-dM", "-E", "-" },
            .stdin_b64 = "",
        }, &why)).?,
    );
    try t.expectEqual(
        null,
        try Broker.stdinInput(a, .{ .program = "cc", .cwd = "/s", .args = &.{ "-c", "a.c" } }, &why),
    );
    try t.expectEqual(
        null,
        try Broker.stdinInput(a, .{ .program = "cc", .cwd = "/s", .args = &.{ "--version", "-" } }, &why),
    );
    try t.expectEqual(
        null,
        try Broker.stdinInput(a, .{ .program = "cc", .cwd = "/s", .args = &.{ "-print-search-dirs", "-" } }, &why),
    );

    // Mismatched or invalid payloads are refused, including on told/unknown commands.
    for ([_]native_tool.Request{
        .{ .program = "cc", .cwd = "/s", .args = &.{ "-E", "-" } },
        .{ .program = "cc", .cwd = "/s", .args = &.{ "-E", "-" }, .stdin_b64 = "not!valid!base64" },
        .{ .program = "cc", .cwd = "/s", .args = &.{ "-E", "-" }, .files = &.{.{ .name = "-", .text = "x" }} },
        .{ .program = "cc", .cwd = "/s", .args = &.{ "-c", "a.c" }, .stdin_b64 = "" },
        .{ .program = "cc", .cwd = "/s", .args = &.{ "-c", "a.c" }, .stdin_too_large = true },
        .{ .program = "cc", .cwd = "/s", .args = &.{"-print-search-dirs"}, .stdin_b64 = "" },
        .{ .program = "cc", .cwd = "/s", .args = &.{"-print-search-dirs"}, .files = &.{.{ .name = "-", .text = "x" }} },
        .{ .program = "cc", .cwd = "/s", .args = &.{"-V"}, .stdin_b64 = "" },
    }) |bad| {
        try t.expectError(error.InvalidToolRequest, Broker.stdinInput(a, bad, &why));
    }

    // Oversized stdin (by flag or decoded length) fails naming the limit.
    why = "";
    try t.expectError(
        error.InvalidToolRequest,
        Broker.stdinInput(a, .{ .program = "cc", .cwd = "/s", .args = &.{ "-E", "-" }, .stdin_too_large = true }, &why),
    );
    try t.expect(mem.find(u8, why, "1048576") != null);

    const oversized = try a.alloc(u8, native_tool.stdin_limit_bytes + 1);
    @memset(oversized, 'a');
    why = "";
    try t.expectError(
        error.InvalidToolRequest,
        Broker.stdinInput(a, .{
            .program = "cc",
            .cwd = "/s",
            .args = &.{ "-E", "-" },
            .stdin_b64 = try encodeB64(a, oversized),
        }, &why),
    );
    try t.expect(mem.find(u8, why, "1048576") != null);
}

const ConfinedTooling = struct {
    worker: S,
    zig_dir: S,
    host_triple: S,
};

fn confinedTooling(a: A) !ConfinedTooling {
    const builtin = @import("builtin");
    if (builtin.os.tag != .linux and builtin.os.tag != .macos) return error.SkipZigTest;
    const t = testing;
    const worker_path: S = blk: {
        if (t.environ.getPosix("BLAZE_HOST_FIXTURE")) |root| {
            const p = try join(a, &.{ root, "worker" });
            if (Dir.cwd().access(t.io, p, .{})) |_| break :blk p else |_| {}
        }
        if (Dir.cwd().realPathFileAlloc(t.io, "zig-out/bin/blaze-host-worker", a)) |p| break :blk p else |_| {}
        return error.SkipZigTest;
    };
    const zig_dir: S = blk: {
        if (t.environ.getPosix("BLAZE_HOST_ZIG")) |z| break :blk fs.path.dirname(z).?;
        if (t.environ.getPosix("HOME")) |home| {
            const p = try join(a, &.{ home, ".blaze", "zig", "0.17.1" });
            if (Dir.cwd().access(t.io, try join(a, &.{ p, "zig" }), .{})) |_| break :blk p else |_| {}
        }
        return error.SkipZigTest;
    };
    const host_triple = switch (builtin.os.tag) {
        .macos => if (builtin.cpu.arch == .aarch64) "aarch64-apple-darwin" else "x86_64-apple-darwin",
        .linux => if (builtin.cpu.arch == .aarch64) "aarch64-unknown-linux-gnu" else "x86_64-unknown-linux-gnu",
        else => unreachable,
    };
    return .{ .worker = worker_path, .zig_dir = zig_dir, .host_triple = host_triple };
}

test "rust.host broker runs confined zig cc with stdin dash" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .linux and builtin.os.tag != .macos) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const tooling = try confinedTooling(a);
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const src = try join(a, &.{ base, "src" });
    const out = try join(a, &.{ base, "out" });
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.createDirPath(t.io, "out");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/local.h", .data = "#define LOCAL_VAL 77\n" });
    var b = try Broker.init(a, t.io, .{
        .worker = tooling.worker,
        .tools = .{ .zig = tooling.zig_dir, .shims = out, .digest = @splat(0) },
        .source = src,
        .out = out,
        .reads = &.{},
        .probes = null,
        .env = &.{
            .{ .name = "HOST", .value = tooling.host_triple },
            .{ .name = "TARGET", .value = tooling.host_triple },
        },
    });
    defer b.deinit();
    const stdin_cache = try join(a, &.{ b.dir, "cache", "stdin" });
    var why: S = "";

    // 1. `cc -E -` reads stdin and resolves `#include "local.h"` from cwd.
    try t.expectEqualStrings("0", try askBroker(&b, a, "e", .{
        .program = "cc",
        .cwd = src,
        .args = &.{ "-E", "-" },
        .stdin_b64 = try encodeB64(a, "#include \"local.h\"\nint v = LOCAL_VAL;\n"),
    }, &why));
    try t.expect(mem.find(u8, try b.answer.readFileAlloc(t.io, "e.out", a, .limited(1 << 20)), "int v = 77;") != null);
    try t.expectError(error.FileNotFound, Dir.cwd().access(t.io, stdin_cache, .{}));

    // 2. `cc -E -o - -` writes preprocessed output to stdout even when cwd is outside OUT_DIR.
    try t.expectEqualStrings("0", try askBroker(&b, a, "eo", .{
        .program = "cc",
        .cwd = src,
        .args = &.{ "-E", "-o", "-", "-" },
        .stdin_b64 = try encodeB64(a, "#define K 123\nint k = K;\n"),
    }, &why));
    try t.expect(mem.find(
        u8,
        try b.answer.readFileAlloc(t.io, "eo.out", a, .limited(1 << 20)),
        "int k = 123;",
    ) != null);

    // 3. `cc -x c -c - -o out/a.o` compiles stdin C into a real object file.
    const c_obj = try join(a, &.{ out, "a.o" });
    try t.expectEqualStrings("0", try askBroker(&b, a, "c", .{
        .program = "cc",
        .cwd = src,
        .args = &.{ "-x", "c", "-c", "-", "-o", c_obj },
        .stdin_b64 = try encodeB64(a, "int add_one(int x) { return x + 1; }\n"),
    }, &why));
    const c_bytes = try Dir.cwd().readFileAlloc(t.io, c_obj, a, .limited(1 << 20));
    try t.expect(c_bytes.len > 0);
    if (builtin.os.tag == .linux) try t.expectStringStartsWith(c_bytes, "\x7fELF");

    // 4. `cc -c -` without `-E` or `-x` returns compiler status 1 and cleans up staged stdin.
    try t.expectEqualStrings("1", try askBroker(&b, a, "nox", .{
        .program = "cc",
        .cwd = src,
        .args = &.{ "-c", "-" },
        .stdin_b64 = try encodeB64(a, "int x;\n"),
    }, &why));
    const nox_err = try b.answer.readFileAlloc(t.io, "nox.err", a, .limited(1 << 20));
    try t.expect(mem.find(u8, nox_err, "-E or -x required") != null);
    try t.expectError(error.FileNotFound, Dir.cwd().access(t.io, stdin_cache, .{}));

    // 5. `c++ -x c++ -E -` and `cc -x assembler-with-cpp -c - -o out/asm.o` work from stdin on Linux and macOS.
    try t.expectEqualStrings("0", try askBroker(&b, a, "cpp", .{
        .program = "c++",
        .cwd = src,
        .args = &.{ "-x", "c++", "-E", "-" },
        .stdin_b64 = try encodeB64(a, "#ifdef __cplusplus\nint cpp_ok = 1;\n#endif\n"),
    }, &why));
    try t.expect(
        mem.find(u8, try b.answer.readFileAlloc(t.io, "cpp.out", a, .limited(1 << 20)), "int cpp_ok = 1;") != null,
    );

    const asm_obj = try join(a, &.{ out, "asm.o" });
    try t.expectEqualStrings("0", try askBroker(&b, a, "asm", .{
        .program = "cc",
        .cwd = src,
        .args = &.{ "-x", "assembler-with-cpp", "-c", "-", "-o", asm_obj },
        .stdin_b64 = try encodeB64(a, "#define ASM_VAL 42\n.data\n.globl asm_sym\nasm_sym:\n.long ASM_VAL\n"),
    }, &why));
    const asm_bytes = try Dir.cwd().readFileAlloc(t.io, asm_obj, a, .limited(1 << 20));
    try t.expect(asm_bytes.len > 0);
    if (builtin.os.tag == .linux) try t.expectStringStartsWith(asm_bytes, "\x7fELF");

    // 6. Full shim round-trip: normal C, binary/non-UTF-8 bytes, exact 1 MiB limit, and 1 MiB + 1 immediate refusal.
    const shim_src: ?S = blk: {
        if (t.environ.getPosix("BLAZE_HOST_FIXTURE")) |root| {
            const p = try join(a, &.{ root, "shims", "cc" });
            if (Dir.cwd().access(t.io, p, .{})) |_| break :blk p else |_| {}
        }
        if (Dir.cwd().realPathFileAlloc(t.io, "zig-out/bin/blaze-host-tool", a)) |p| break :blk p else |_| {}
        break :blk null;
    };
    const src_shim = shim_src orelse return error.SkipZigTest;
    const cc_shim = try join(a, &.{ out, "cc" });
    try Dir.cwd().copyFile(src_shim, Dir.cwd(), cc_shim, t.io, .{});
    try b.start();
    defer b.finish();

    const basic = try runShim(
        a,
        t.io,
        cc_shim,
        src,
        b.dir,
        &.{ "-E", "-" },
        "#define SHIM_VAL 321\nint s = SHIM_VAL;\n",
    );
    try t.expectEqual(process.Child.Term{ .exited = 0 }, basic.term);
    try t.expect(mem.find(u8, basic.stdout, "int s = 321;") != null);

    const non_utf8 = try runShim(
        a,
        t.io,
        cc_shim,
        src,
        b.dir,
        &.{ "-E", "-" },
        "/* \x01\xff\xfe */\nint bin_ok = 9;\n",
    );
    try t.expectEqual(process.Child.Term{ .exited = 0 }, non_utf8.term);
    try t.expect(mem.find(u8, non_utf8.stdout, "int bin_ok = 9;") != null);

    const suffix_c = "*/\nint max_ok = 1;\n";
    const exact = try a.alloc(u8, native_tool.stdin_limit_bytes);
    @memset(exact, ' ');
    @memcpy(exact[0..2], "/*");
    @memcpy(exact[exact.len - suffix_c.len ..], suffix_c);
    const at_limit = try runShim(a, t.io, cc_shim, src, b.dir, &.{ "-E", "-" }, exact);
    try t.expectEqual(process.Child.Term{ .exited = 0 }, at_limit.term);
    try t.expect(mem.find(u8, at_limit.stdout, "int max_ok = 1;") != null);

    const too_big = try a.alloc(u8, native_tool.stdin_limit_bytes + 1);
    @memset(too_big, ' ');
    const over_limit = try runShim(a, t.io, cc_shim, src, b.dir, &.{ "-E", "-" }, too_big);
    try t.expectEqual(process.Child.Term{ .exited = 1 }, over_limit.term);
    b.finish();
    try t.expectEqual(@as(?anyerror, error.InvalidToolRequest), b.failed);
    try t.expect(mem.find(u8, b.why, "1048576") != null);
}

test "rust.host broker runs confined zig cc with --include on C and assembly and blocks outside grants" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .linux and builtin.os.tag != .macos) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const tooling = try confinedTooling(a);
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const src = try join(a, &.{ base, "src" });
    const out = try join(a, &.{ base, "out" });
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.createDirPath(t.io, "out");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/prefix.h", .data = "#define PREFIX_VAL 42\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/use.c", .data = "int get_val(void) { return PREFIX_VAL; }\n" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "src/use.S",
        .data = "#if !defined(PREFIX_VAL) || PREFIX_VAL != 42\n#error missing prefix\n#endif\n" ++
            ".data\n.globl asm_prefix_sym\nasm_prefix_sym:\n.long PREFIX_VAL\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "secret.h", .data = "#define SECRET_VAL 99\n" });
    var b = try Broker.init(a, t.io, .{
        .worker = tooling.worker,
        .tools = .{ .zig = tooling.zig_dir, .shims = out, .digest = @splat(0) },
        .source = src,
        .out = out,
        .reads = &.{},
        .probes = null,
        .env = &.{
            .{ .name = "HOST", .value = tooling.host_triple },
            .{ .name = "TARGET", .value = tooling.host_triple },
        },
    });
    defer b.deinit();
    const prefix = try join(a, &.{ src, "prefix.h" });
    const prefix_eq = try mem.concat(a, u8, &.{ "--include=", prefix });
    const secret = try join(a, &.{ base, "secret.h" });
    const secret_eq = try mem.concat(a, u8, &.{ "--include=", secret });
    var why: S = "";

    for ([_]struct { S, []const S, S }{
        .{ "ceq", &.{ prefix_eq, "-c", "use.c", "-o", try join(a, &.{ out, "c_eq.o" }) }, "c_eq.o" },
        .{ "csp", &.{ "--include", prefix, "-c", "use.c", "-o", try join(a, &.{ out, "c_sp.o" }) }, "c_sp.o" },
        .{ "aeq", &.{ prefix_eq, "-c", "use.S", "-o", try join(a, &.{ out, "a_eq.o" }) }, "a_eq.o" },
        .{ "asp", &.{ "--include", prefix, "-c", "use.S", "-o", try join(a, &.{ out, "a_sp.o" }) }, "a_sp.o" },
    }) |case| {
        try t.expectEqualStrings("0", try askBroker(&b, a, case[0], .{
            .program = "cc",
            .cwd = src,
            .args = case[1],
        }, &why));
        const obj = try Dir.cwd().readFileAlloc(t.io, try join(a, &.{ out, case[2] }), a, .limited(1 << 20));
        try t.expect(obj.len > 0);
        if (builtin.os.tag == .linux) try t.expectStringStartsWith(obj, "\x7fELF");
    }

    for ([_]struct { S, []const S }{
        .{ "seq", &.{ secret_eq, "-E", "use.c" } },
        .{ "ssp", &.{ "--include", secret, "-E", "use.c" } },
    }) |case| {
        why = "";
        try t.expectError(error.ToolOutsideGrants, askBroker(&b, a, case[0], .{
            .program = "cc",
            .cwd = src,
            .args = case[1],
        }, &why));
        try t.expect(mem.find(u8, why, "SECRET_VAL") == null);
    }
}
