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
        const zig_bin = if (@import("builtin").os.tag == .windows) "zig.exe" else "zig";
        cache.add(&h, &try cache.fileHash(io, Dir.cwd(), try join(a, &.{ zig, zig_bin })));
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
    /// Maximum concurrent tool requests handled simultaneously. Null reads `NUM_JOBS` from `env`
    /// (clamped to `1..Broker.max_concurrent_limit`), defaulting to `Broker.max_concurrent_limit`.
    max_concurrent: ?u32 = null,
};

pub const Broker = struct {
    io: Io,
    o: Options,
    dir: S,
    host: S,
    target: S,
    ask: Dir,
    answer: Dir,
    max_concurrent: u32,
    done: std.atomic.Value(bool) = .init(false),
    task: ?Io.Future(void) = null,
    lock: Io.Mutex = .init,
    cond: Io.Condition = .init,
    stopping: bool = false,
    active: u32 = 0,
    peak_active: u32 = 0,
    spawned_workers: u32 = 0,
    workers: [max_concurrent_limit]?Io.Future(void) = @splat(null),
    queue: ArrayList(S) = .empty,
    in_flight: std.StringHashMapUnmanaged(void) = .empty,
    temp_seq: std.atomic.Value(u64) = .init(0),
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
    /// Holds state that outlives individual requests. Guarded by `lock` while workers run.
    kept: heap.ArenaAllocator,
    tool_limits: host.Limits = host.Limits.tool,

    pub const max_concurrent_limit: u32 = 8;
    const suffix = ".json";
    const max_request_bytes: usize = 4 << 20;

    comptime {
        debug.assert(max_concurrent_limit > 0);
        const max_stdin_encoded = base64.standard.Encoder.calcSize(native_tool.stdin_limit_bytes);
        debug.assert(max_stdin_encoded + (1 << 20) <= max_request_bytes);
    }

    pub fn init(a: A, io: Io, o: Options) !Broker {
        const dir = try mem.concat(a, u8, &.{ o.out, ".tools" });
        // One that is left belongs to a run that was stopped.
        try Dir.cwd().deleteTree(io, dir);
        for ([_]S{ "ask", "answer", "cache" }) |name| try Dir.cwd().createDirPath(io, try join(a, &.{ dir, name }));
        const max_concurrent = resolveMaxConcurrent(o);
        debug.assert(max_concurrent >= 1);
        debug.assert(max_concurrent <= max_concurrent_limit);
        return .{
            .io = io,
            .o = o,
            .dir = dir,
            .host = try variable(o.env, "HOST"),
            .target = try variable(o.env, "TARGET"),
            .ask = try Dir.cwd().openDir(io, try join(a, &.{ dir, "ask" }), .{ .iterate = true }),
            .answer = try Dir.cwd().openDir(io, try join(a, &.{ dir, "answer" }), .{}),
            .max_concurrent = max_concurrent,
            .kept = .init(heap.smp_allocator),
            .log = .init(heap.smp_allocator),
        };
    }

    fn resolveMaxConcurrent(o: Options) u32 {
        const raw: u32 = o.max_concurrent orelse blk: {
            for (o.env) |v| {
                if (mem.eql(u8, v.name, "NUM_JOBS")) {
                    const parsed = fmt.parseInt(u32, v.value, 10) catch break :blk max_concurrent_limit;
                    break :blk if (parsed == 0) 1 else parsed;
                }
            }
            break :blk max_concurrent_limit;
        };
        return std.math.clamp(raw, 1, max_concurrent_limit);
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
        var it = b.in_flight.keyIterator();
        while (it.next()) |key| heap.smp_allocator.free(key.*);
        b.in_flight.deinit(heap.smp_allocator);
        b.queue.deinit(heap.smp_allocator);
        b.kept.deinit();
        b.log.deinit();
    }

    /// `text`: what the script said. A configure script asks a hundred things, and a refusal has room for the last.
    pub fn keepLog(b: *Broker, a: A, text: []const S) !void {
        debug.assert(b.active == 0);
        for (text) |part| try b.log.writer.writeAll(part);
        try Dir.cwd().writeFile(b.io, .{
            .sub_path = try mem.concat(a, u8, &.{ b.o.out, ".log" }),
            .data = b.log.written(),
        });
    }

    pub fn start(b: *Broker) !void {
        debug.assert(b.task == null);
        debug.assert(b.max_concurrent >= 1);
        b.task = try b.io.concurrent(serve, .{b});
    }

    /// Returns once no tool runs, with collected metadata canonically ordered.
    pub fn finish(b: *Broker) void {
        b.lock.lockUncancelable(b.io);
        b.done.store(true, .release);
        b.cond.broadcast(b.io);
        b.lock.unlock(b.io);
        if (b.task) |*task| task.await(b.io);
        b.task = null;
        debug.assert(b.active == 0);
        debug.assert(b.spawned_workers == 0);
        b.sortResults();
    }

    fn serve(b: *Broker) void {
        defer b.stopWorkers();
        var scan_arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer scan_arena.deinit();
        // Terminates when `finish()` sets `b.done` or scanning `ask/` fails.
        while (!b.done.load(.acquire)) {
            const dispatched = b.dispatch(&scan_arena) catch |err| {
                b.fail(err, "requests");
                b.stopWorkers();
                // Else the script's clock stands still until the last limit.
                b.ask.deleteTree(b.io, ".") catch {};
                return;
            };
            if (dispatched) continue;
            if (b.waitIfSaturated()) continue;
            // Without an answer the script waits, and its supervisor would too.
            Io.sleep(b.io, .fromMilliseconds(1), .awake) catch return;
        }
    }

    fn stopWorkers(b: *Broker) void {
        b.lock.lockUncancelable(b.io);
        b.stopping = true;
        b.cond.broadcast(b.io);
        b.lock.unlock(b.io);
        for (b.workers[0..b.spawned_workers]) |*slot| {
            if (slot.*) |*worker_task| {
                worker_task.await(b.io);
                slot.* = null;
            }
        }
        b.spawned_workers = 0;
    }

    fn waitIfSaturated(b: *Broker) bool {
        b.lock.lockUncancelable(b.io);
        defer b.lock.unlock(b.io);
        if (b.active < b.max_concurrent) return false;
        // Terminates when a worker decrements `b.active` or `finish()` sets `b.done`.
        while (b.active >= b.max_concurrent and !b.done.load(.acquire)) {
            b.cond.waitUncancelable(b.io, &b.lock);
        }
        return true;
    }

    fn dispatch(b: *Broker, scan_arena: *heap.ArenaAllocator) !bool {
        _ = scan_arena.reset(.retain_capacity);
        const a = scan_arena.allocator();
        const capacity: u32 = blk: {
            b.lock.lockUncancelable(b.io);
            defer b.lock.unlock(b.io);
            if (b.active >= b.max_concurrent) return false;
            break :blk b.max_concurrent - b.active;
        };
        debug.assert(capacity > 0);
        debug.assert(capacity <= b.max_concurrent);
        var found: ArrayList(S) = .empty;
        var it = b.ask.iterate();
        while (try it.next(b.io)) |entry| {
            if (!mem.endsWith(u8, entry.name, suffix)) continue;
            const claimed = blk: {
                b.lock.lockUncancelable(b.io);
                defer b.lock.unlock(b.io);
                break :blk b.in_flight.contains(entry.name);
            };
            if (claimed) continue;
            // Re-check existence without following symlinks after `!in_flight`: a buffered directory entry may belong
            // to a request that finished, deleted its `.json` file, and left `in_flight` before this scan reached it.
            _ = b.ask.statFile(b.io, entry.name, .{ .follow_symlinks = false }) catch |err| switch (err) {
                error.FileNotFound => continue,
                else => return err,
            };
            try found.append(a, try a.dupe(u8, entry.name));
        }
        if (found.items.len == 0) return false;
        // Sort discovered request filenames so batch dispatch order never depends on filesystem readdir order.
        mem.sort(S, found.items, {}, lessString);
        const take = @min(found.items.len, @as(usize, capacity));
        for (found.items[0..take]) |entry_name| try b.enqueueOrRun(entry_name);
        return true;
    }

    fn enqueueOrRun(b: *Broker, entry_name: S) !void {
        debug.assert(mem.endsWith(u8, entry_name, suffix));
        const owned = try heap.smp_allocator.dupe(u8, entry_name);
        errdefer heap.smp_allocator.free(owned);
        var need_worker = false;
        {
            b.lock.lockUncancelable(b.io);
            defer b.lock.unlock(b.io);
            debug.assert(!b.in_flight.contains(owned));
            try b.in_flight.put(heap.smp_allocator, owned, {});
            errdefer _ = b.in_flight.remove(owned);
            try b.queue.append(heap.smp_allocator, owned);
            b.active += 1;
            if (b.active > b.peak_active) b.peak_active = b.active;
            debug.assert(b.active <= b.max_concurrent);
            need_worker = b.spawned_workers < b.active;
            b.cond.broadcast(b.io);
        }
        if (!need_worker) return;
        debug.assert(b.spawned_workers < b.workers.len);
        if (b.io.concurrent(workerLoop, .{b})) |task| {
            b.workers[b.spawned_workers] = task;
            b.spawned_workers += 1;
        } else |err| switch (err) {
            error.ConcurrencyUnavailable => if (b.spawned_workers == 0) {
                var inline_arena = heap.ArenaAllocator.init(heap.smp_allocator);
                defer inline_arena.deinit();
                const inline_file = blk: {
                    b.lock.lockUncancelable(b.io);
                    defer b.lock.unlock(b.io);
                    debug.assert(b.queue.items.len > 0);
                    break :blk b.queue.orderedRemove(0);
                };
                b.processFile(&inline_arena, inline_file);
            },
            // Otherwise existing workers in `b.workers[0..b.spawned_workers]` will drain `b.queue`.
        }
    }

    fn workerLoop(b: *Broker) void {
        var req_arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer req_arena.deinit();
        // Terminates when `stopWorkers()` sets `b.stopping = true` and `b.queue` is drained.
        while (true) {
            const file: S = blk: {
                b.lock.lockUncancelable(b.io);
                defer b.lock.unlock(b.io);
                while (b.queue.items.len == 0 and !b.stopping) {
                    b.cond.waitUncancelable(b.io, &b.lock);
                }
                if (b.queue.items.len == 0) return;
                break :blk b.queue.orderedRemove(0);
            };
            b.processFile(&req_arena, file);
        }
    }

    fn processFile(b: *Broker, req_arena: *heap.ArenaAllocator, file: S) void {
        debug.assert(mem.endsWith(u8, file, suffix));
        var removed_from_disk = false;
        defer {
            b.lock.lockUncancelable(b.io);
            debug.assert(b.active > 0);
            b.active -= 1;
            if (removed_from_disk) {
                const removed = b.in_flight.remove(file);
                debug.assert(removed);
            }
            b.cond.broadcast(b.io);
            b.lock.unlock(b.io);
            if (removed_from_disk) heap.smp_allocator.free(file);
        }
        _ = req_arena.reset(.retain_capacity);
        const a = req_arena.allocator();
        const name = file[0 .. file.len - suffix.len];
        var why: S = file;
        const status: S = if (b.done.load(.acquire))
            "1"
        else if (b.answered(a, file, name, &why)) |code|
            code
        else |err| blk: {
            b.fail(err, why);
            break :blk "1";
        };
        b.write(a, name, ".status", status) catch |err| b.fail(err, file);
        // The script's clock runs again from here, and only after removal from disk may `in_flight` release `file`.
        // Keeping an undeletable filename in `in_flight` (freed in `deinit`) prevents re-dispatching it in a tight
        // loop.
        if (b.ask.deleteFile(b.io, file)) |_| {
            removed_from_disk = true;
        } else |err| switch (err) {
            error.FileNotFound => removed_from_disk = true,
            else => b.fail(err, file),
        }
    }

    /// Records the failure deterministically: when concurrent requests fail simultaneously, the canonically smallest
    /// `(@errorName(err), why)` wins so the verdict never depends on worker completion order.
    fn fail(b: *Broker, err: anyerror, why: S) void {
        b.lock.lockUncancelable(b.io);
        defer b.lock.unlock(b.io);
        const clipped = why[0..@min(why.len, 4096)];
        if (b.failed) |old| {
            const order = mem.order(u8, @errorName(err), @errorName(old));
            if (order == .gt or (order == .eq and !mem.lessThan(u8, clipped, b.why))) return;
        }
        b.failed = err;
        b.why = b.kept.allocator().dupe(u8, clipped) catch "";
    }

    fn hasFailed(b: *Broker) bool {
        b.lock.lockUncancelable(b.io);
        defer b.lock.unlock(b.io);
        return b.failed != null;
    }

    fn nextTempId(b: *Broker) u64 {
        return b.temp_seq.fetchAdd(1, .monotonic);
    }

    fn appendAskedLocked(b: *Broker, asked: probes.Asked) !bool {
        for (b.asked.items) |old| {
            if (std.meta.eql(old, asked)) return false;
        }
        try b.asked.append(b.kept.allocator(), asked);
        return true;
    }

    fn appendIncludeLocked(b: *Broker, dir: S) !void {
        for (b.includes.items) |old| {
            if (mem.eql(u8, old, dir)) return;
        }
        try b.includes.append(b.kept.allocator(), try b.kept.allocator().dupe(u8, dir));
        mem.sort(S, b.includes.items, {}, lessString);
    }

    fn sortResults(b: *Broker) void {
        b.lock.lockUncancelable(b.io);
        defer b.lock.unlock(b.io);
        mem.sort(probes.Asked, b.asked.items, {}, lessAsked);
        mem.sort(S, b.missing.items, {}, lessString);
    }

    fn lessString(_: void, l: S, r: S) bool {
        return mem.lessThan(u8, l, r);
    }

    fn lessAsked(_: void, l: probes.Asked, r: probes.Asked) bool {
        return switch (mem.order(u8, &l.question, &r.question)) {
            .lt => true,
            .gt => false,
            .eq => mem.lessThan(u8, &l.answer, &r.answer),
        };
    }

    /// The script writes every byte of a request, so nothing in it is followed or trusted.
    fn answered(b: *Broker, a: A, file: S, name: S, why: *S) !S {
        // Later commands of a script that failed already.
        if (b.hasFailed()) return "1";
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
        const nowhere = try join(a, &.{ b.dir, "cache", try fmt.allocPrint(a, "null-{d}", .{b.nextTempId()}) });
        defer deleteIgnoreMissing(b.io, Dir.cwd(), nowhere);
        const call: native_tool.Call = .{
            .host = b.host,
            .source = b.o.source,
            .out = b.o.out,
            .nowhere = nowhere,
        };
        why.* = file;
        const effective = try b.prepareNativeRequest(a, call, name, request, why) orelse return "1";
        why.* = file;
        const stdin_text = try stdinInput(a, effective, why);
        if (native_tool.unknown(call, effective.program, effective.args)) |no| {
            try b.write(a, name, ".err", try fmt.allocPrint(a, "{s}: \"{s}\"\n", no));
            return "1";
        }
        if (try native_tool.told(a, effective.args)) |words| {
            try b.write(a, name, ".out", words);
            return "0";
        }
        const command = try native_tool.argv(a, call, effective, why);
        why.* = effective.program;
        // The output would be refused in the end, after all that is still to compile. The first command comes after the
        // links of cxx-build. Each time the number doubles, one look more costs little.
        const command_count = blk: {
            b.lock.lockUncancelable(b.io);
            defer b.lock.unlock(b.io);
            b.commands += 1;
            break :blk b.commands;
        };
        if (std.math.isPowerOfTwo(command_count)) {
            if (try cache.escape(a, b.io, b.o.out, try mem.concat(a, S, &.{ &.{b.o.source}, b.o.reads }))) |link| {
                why.* = link;
                return error.UnsupportedHostFile;
            }
        }
        const sdk = try b.apple(a, effective.cwd, command, stdin_text, why);
        const machine_includes: ?[]const S = if (sdk == null and
            (mem.eql(u8, command[0], "cc") or mem.eql(u8, command[0], "c++")))
        blk: {
            b.lock.lockUncancelable(b.io);
            defer b.lock.unlock(b.io);
            if (!b.headers) break :blk null;
            break :blk try a.dupe(S, b.includes.items);
        } else null;
        const ran = if (sdk) |one|
            try b.runWithStdin(
                a,
                effective.cwd,
                try mem.concat(a, S, &.{ command, &try one.flags(a) }),
                &.{one.dir},
                stdin_text,
            )
        else if (machine_includes) |includes| ran: {
            // After a library of this machine, a compiler reads its headers, and those of the system after Zig's, as
            // with the SDK. `ar` would take `-idirafter` for its letters.
            const system = try libraries.present(a, b.io, &libraries.include);
            var words: ArrayList(S) = .empty;
            try words.appendSlice(a, command);
            for (system) |dir| try words.appendSlice(a, &.{ "-idirafter", dir });
            break :ran try b.runWithStdin(
                a,
                effective.cwd,
                words.items,
                try mem.concat(a, S, &.{ system, includes }),
                stdin_text,
            );
        } else try b.runWithStdin(a, effective.cwd, command, &.{}, stdin_text);
        {
            b.lock.lockUncancelable(b.io);
            defer b.lock.unlock(b.io);
            try b.log.writer.print("+ {s} {f}\n{s}", .{ effective.program, json.fmt(effective.args, .{}), ran.stderr });
        }
        host.Runner.ended(ran.term) catch |err| {
            why.* = try fmt.allocPrint(a, "{s}: {s}", .{
                effective.program,
                try b.tool_limits.met(a, ran.term) orelse ran.stderr,
            });
            if (err != error.HostGuestFailed) return err;
            // The words of our own confinement and of a machine that ran out, never of the source. Linux refuses a file
            // with the error that a file's own mode also gives, so there a script that takes the right to read from its
            // own source is refused by name too, and does not see the compiler's error.
            const refusals: []const S = switch (@import("builtin").os.tag) {
                .linux => &.{ "Operation not permitted", "PermissionDenied", "Permission denied", "AccessDenied" },
                .windows => &.{ "Operation not permitted", "PermissionDenied", "Access is denied", "AccessDenied" },
                else => &.{ "Operation not permitted", "PermissionDenied" },
            };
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
            const asks = for (effective.args) |arg| {
                if (mem.eql(u8, arg, "-?")) break true;
            } else false;
            if (!asks) {
                b.lock.lockUncancelable(b.io);
                defer b.lock.unlock(b.io);
                const clipped = why.*[0..@min(why.len, 4096)];
                if (b.said.len == 0 or mem.lessThan(u8, clipped, b.said)) {
                    b.said = try b.kept.allocator().dupe(u8, clipped);
                }
            }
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
        b.lock.lockUncancelable(b.io);
        defer b.lock.unlock(b.io);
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
        if (try b.appendAskedLocked(asked)) {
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
        const reply = blk: {
            b.lock.lockUncancelable(b.io);
            defer b.lock.unlock(b.io);
            const ans = try records.answer(a, q, &asked);
            if (ans != .gap) _ = try b.appendAskedLocked(asked);
            break :blk ans;
        };
        const kind: S, const text: S, const status: S = switch (reply) {
            .stdout => |text| .{ ".out", text, "0" },
            .rejected => |text| .{ ".err", try mem.concat(a, u8, &.{ "error: ", text, "\n" }), "1" },
            .gap => |text| {
                why.* = try fmt.allocPrint(a, "{s}: {s}", .{ text, why.* });
                return error.UnansweredCompilerProbe;
            },
        };
        try b.write(a, name, kind, text);
        return status;
    }

    fn library(b: *Broker, a: A, name: S, args: []const S) !S {
        var have: ArrayList(libraries.Library) = .empty;
        try have.appendSlice(a, b.o.tools.libraries);
        // What the tool set lacks, this machine may have, and the headers of the rest: each name that the script asked
        // for is in its record.
        if (b.o.tools.machine) {
            const missing = try libraries.answer(a, have.items, args) == .missing;
            for (try libraries.asks(a, args)) |want| {
                const found = try libraries.machine(a, b.io, &libraries.places, want);
                const asked = libraries.asked(want, found);
                const dirs = if (found.library) |lib| try libraries.headers(a, b.io, lib) else &[_]S{};
                {
                    b.lock.lockUncancelable(b.io);
                    defer b.lock.unlock(b.io);
                    if (try b.appendAskedLocked(asked)) {
                        if (b.o.probes) |records| try records.library(a, asked, want);
                    }
                    if (found.library != null) {
                        b.headers = true;
                        for (dirs) |dir| try b.appendIncludeLocked(dir);
                    }
                }
                const lib = found.library orelse continue;
                if (missing) try have.append(a, lib);
            }
        }

        const text = switch (try libraries.answer(a, have.items, args)) {
            .stdout => |text| {
                try b.write(a, name, ".out", text);
                return "0";
            },
            .missing => |what| blk: {
                {
                    b.lock.lockUncancelable(b.io);
                    defer b.lock.unlock(b.io);
                    for (b.missing.items) |old| {
                        if (mem.eql(u8, old, what)) break;
                    } else try b.missing.append(b.kept.allocator(), try b.kept.allocator().dupe(u8, what));
                }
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
        const temp_id = b.nextTempId();
        var stdin_path: ?S = null;
        defer if (stdin_path) |path| deleteIgnoreMissing(b.io, Dir.cwd(), path);
        if (stdin_text) |text| {
            debug.assert(text.len <= native_tool.stdin_limit_bytes);
            const path = try join(a, &.{ b.dir, "cache", try fmt.allocPrint(a, "stdin-{d}", .{temp_id}) });
            const f = try Dir.cwd().createFile(b.io, path, .{ .exclusive = true });
            stdin_path = path;
            defer f.close(b.io);
            try f.writeStreamingAll(b.io, text);
        }
        if (@import("builtin").os.tag == .linux or @import("builtin").os.tag == .windows) {
            // Each concurrent invocation gets a unique intermediate outside the script's output.
            const temporary = try join(a, &.{ b.dir, "cache", try fmt.allocPrint(a, "assembly-{d}.s", .{temp_id}) });
            if (try native_tool.assembly(a, command, temporary)) |jobs| {
                defer deleteIgnoreMissing(b.io, Dir.cwd(), temporary);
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
        const zig_bin = if (@import("builtin").os.tag == .windows) "zig.exe" else "zig";
        const zig = try join(a, &.{ b.o.tools.zig, zig_bin });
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
        if (@import("builtin").os.tag == .windows) {
            for ([_]S{ "TEMP", "TMP" }) |name| {
                try args.append(a, try mem.concat(a, u8, &.{ name, "=", store }));
            }
        }
        // The worker puts the program's own name in its place.
        try args.append(a, "--");
        try args.appendSlice(a, command);
        var clean = process.Environ.Map.init(a);
        defer clean.deinit();
        if (@import("builtin").os.tag == .windows) {
            try @import("windows_box.zig").addHostEnv(&clean);
        }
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

    fn withinRoots(roots: []const S, path: S) bool {
        const is_windows = @import("builtin").os.tag == .windows;
        for (roots) |root| {
            debug.assert(root.len >= 2);
            debug.assert(fs.path.isAbsolute(root));
            const match = if (is_windows)
                std.ascii.startsWithIgnoreCase(path, root)
            else
                mem.startsWith(u8, path, root);
            if (match and (path.len == root.len or fs.path.isSep(path[root.len]))) return true;
        }
        return false;
    }

    fn granted(b: *Broker, a: A, path: S) !bool {
        if (path.len < 2 or !fs.path.isAbsolute(path) or mem.findScalar(u8, path, 0) != null) return false;
        const real = Dir.cwd().realPathFileAlloc(b.io, path, a) catch return false;
        const is_windows = @import("builtin").os.tag == .windows;
        const same = if (is_windows) std.ascii.eqlIgnoreCase(path, real) else mem.eql(u8, path, real);
        if (!same) return false;
        const roots = try mem.concat(a, S, &.{ &.{ b.o.source, b.o.out }, b.o.reads });
        return withinRoots(roots, path);
    }

    const ResponseExpanded = union(enum) {
        args: []const S,
        missing: S,
        is_dir: S,
    };

    const ResponseRead = union(enum) {
        file: struct { real_path: S, bytes: S },
        missing: S,
        is_dir: S,
    };

    const ResponseFrame = struct { args: []const S, index: usize = 0, path: ?S = null };

    fn appendExpandedArg(a: A, expanded: *ArrayList(S), expanded_bytes: *usize, arg: S, why: *S) !void {
        debug.assert(expanded.items.len <= native_tool.response_args_limit);
        debug.assert(expanded_bytes.* <= native_tool.response_total_bytes_limit);
        if (expanded.items.len >= native_tool.response_args_limit) {
            why.* = fmt.comptimePrint("response file exceeds {d} arguments", .{native_tool.response_args_limit});
            return error.InvalidNativeArgument;
        }
        if (arg.len > native_tool.response_total_bytes_limit - expanded_bytes.*) {
            why.* = fmt.comptimePrint(
                "response file arguments exceed {d} bytes",
                .{native_tool.response_total_bytes_limit},
            );
            return error.InvalidNativeArgument;
        }
        expanded_bytes.* += arg.len;
        try expanded.append(a, arg);
    }

    const LoadedFrame = union(enum) {
        frame: ResponseFrame,
        missing: S,
        is_dir: S,
    };

    fn loadResponseFrame(
        b: *Broker,
        a: A,
        roots: []const S,
        cwd: S,
        arg: S,
        active: []const ResponseFrame,
        files_opened: *u32,
        total_read_bytes: *usize,
        why: *S,
    ) !LoadedFrame {
        debug.assert(active.len > 0);
        debug.assert(total_read_bytes.* <= native_tool.response_total_bytes_limit);
        if (active.len > native_tool.response_depth_limit) {
            why.* = fmt.comptimePrint("response file nesting exceeds depth {d}", .{native_tool.response_depth_limit});
            return error.InvalidNativeArgument;
        }
        if (files_opened.* >= native_tool.response_files_limit) {
            why.* = fmt.comptimePrint("response files exceed {d}", .{native_tool.response_files_limit});
            return error.InvalidNativeArgument;
        }
        files_opened.* += 1;
        const max_read_bytes = @min(
            native_tool.response_file_limit_bytes,
            native_tool.response_total_bytes_limit - total_read_bytes.*,
        );
        const file = switch (try b.readGrantedResponseFile(a, roots, cwd, arg, max_read_bytes, why)) {
            .file => |loaded| loaded,
            .missing => |m| return .{ .missing = m },
            .is_dir => |d| return .{ .is_dir = d },
        };
        for (active) |frame| {
            if (frame.path) |open_path| {
                const same = if (@import("builtin").os.tag == .windows)
                    std.ascii.eqlIgnoreCase(open_path, file.real_path)
                else
                    mem.eql(u8, open_path, file.real_path);
                if (same) {
                    why.* = "cyclic response file";
                    return error.InvalidNativeArgument;
                }
            }
        }
        debug.assert(file.bytes.len <= max_read_bytes);
        total_read_bytes.* += file.bytes.len;
        const tokens = try native_tool.tokenizeResponseFile(
            a,
            file.bytes,
            native_tool.response_args_limit + native_tool.response_files_limit,
            native_tool.response_total_bytes_limit,
            why,
        );
        return .{ .frame = .{ .args = tokens, .path = file.real_path } };
    }

    /// Expands `@<file>` response files iteratively within granted roots so every expanded token
    /// passes through `unknown`, `told`, `readsStdin`, `apple_sdk`, and `native_tool.argv`.
    fn expandResponseFiles(b: *Broker, a: A, request: native_tool.Request, why: *S) !ResponseExpanded {
        const has_at = for (request.args) |arg| {
            if (mem.startsWith(u8, arg, "@")) break true;
        } else false;
        if (!has_at) return .{ .args = request.args };
        const roots = try mem.concat(a, S, &.{ &.{ b.o.source, b.o.out }, b.o.reads });
        var stack: [native_tool.response_depth_limit + 1]ResponseFrame = undefined;
        var depth: usize = 0;
        stack[0] = .{ .args = request.args };
        var expanded: ArrayList(S) = .empty;
        var expanded_bytes: usize = 0;
        var total_read_bytes: usize = 0;
        var files_opened: u32 = 0;
        // Terminates: each iteration advances a frame index, pops a frame, or opens a file (capped by
        // `response_files_limit` and `response_depth_limit`).
        while (true) {
            debug.assert(depth <= native_tool.response_depth_limit);
            debug.assert(stack[depth].index <= stack[depth].args.len);
            if (stack[depth].index == stack[depth].args.len) {
                if (depth == 0) break;
                depth -= 1;
                continue;
            }
            const arg = stack[depth].args[stack[depth].index];
            stack[depth].index += 1;
            if (!mem.startsWith(u8, arg, "@")) {
                try appendExpandedArg(a, &expanded, &expanded_bytes, arg, why);
                continue;
            }
            const loaded = try b.loadResponseFrame(
                a,
                roots,
                request.cwd,
                arg,
                stack[0 .. depth + 1],
                &files_opened,
                &total_read_bytes,
                why,
            );
            switch (loaded) {
                .frame => |next_frame| {
                    depth += 1;
                    stack[depth] = next_frame;
                },
                .missing => |m| return .{ .missing = m },
                .is_dir => |d| return .{ .is_dir = d },
            }
        }
        return .{ .args = expanded.items };
    }

    /// Validates request envelope and expands confined `@<file>` response files.
    /// Returns `null` after writing a tool error message when a granted response file is missing or a directory.
    fn prepareNativeRequest(
        b: *Broker,
        a: A,
        call: native_tool.Call,
        name: S,
        request: native_tool.Request,
        why: *S,
    ) !?native_tool.Request {
        debug.assert(name.len > 0);
        debug.assert(request.cwd.len >= 2);
        if (request.files.len != 0) return error.InvalidToolRequest;
        if (request.stdin_too_large) {
            why.* = fmt.comptimePrint("standard input exceeds {d} bytes", .{native_tool.stdin_limit_bytes});
            return error.InvalidToolRequest;
        }
        var effective = request;
        if (!native_tool.expandsResponseFiles(call, request.program)) return effective;
        switch (try b.expandResponseFiles(a, request, why)) {
            .args => |args| {
                effective.args = args;
                return effective;
            },
            .missing => |arg| {
                if (request.stdin_b64 != null) return error.InvalidToolRequest;
                try b.write(
                    a,
                    name,
                    ".err",
                    try fmt.allocPrint(a, "{s}: {s}: No such file or directory\n", .{ request.program, arg }),
                );
                return null;
            },
            .is_dir => |arg| {
                if (request.stdin_b64 != null) return error.InvalidToolRequest;
                try b.write(
                    a,
                    name,
                    ".err",
                    try fmt.allocPrint(a, "{s}: {s}: Is a directory\n", .{ request.program, arg }),
                );
                return null;
            },
        }
    }

    fn readBoundedRegularFile(b: *Broker, a: A, f: Io.File, max_bytes: usize, why: *S) !S {
        debug.assert(max_bytes <= native_tool.response_file_limit_bytes);
        const info = try f.stat(b.io);
        debug.assert(info.kind == .file);
        if (info.size > max_bytes) {
            why.* = try fmt.allocPrint(a, "response file exceeds {d} bytes", .{max_bytes});
            return error.InvalidNativeArgument;
        }
        var out: ArrayList(u8) = .empty;
        try out.ensureTotalCapacityPrecise(a, @intCast(info.size));
        var chunk: [4096]u8 = undefined;
        var offset: u64 = 0;
        // Terminates: offset advances by at least 1 byte per iteration and stops at EOF or `max_bytes`.
        while (out.items.len < max_bytes) {
            const want = @min(chunk.len, max_bytes - out.items.len);
            const n = try f.readPositionalAll(b.io, chunk[0..want], offset);
            if (n == 0) {
                debug.assert(out.capacity <= max_bytes);
                return out.items;
            }
            if (out.items.len + n > out.capacity) try out.ensureTotalCapacityPrecise(a, out.items.len + n);
            out.appendSliceAssumeCapacity(chunk[0..n]);
            offset += n;
        }
        var extra: [1]u8 = undefined;
        if (try f.readPositionalAll(b.io, &extra, offset) != 0) {
            why.* = try fmt.allocPrint(a, "response file exceeds {d} bytes", .{max_bytes});
            return error.InvalidNativeArgument;
        }
        debug.assert(out.items.len == max_bytes);
        debug.assert(out.capacity <= max_bytes);
        return out.items;
    }

    fn verifyOpenedRegularFile(b: *Broker, a: A, roots: []const S, f: Io.File, arg: S, why: *S) !?S {
        debug.assert(roots.len > 0);
        debug.assert(mem.startsWith(u8, arg, "@"));
        const info = try f.stat(b.io);
        if (info.kind == .directory) return null;
        if (info.kind != .file) {
            why.* = arg;
            return error.UnsupportedHostFile;
        }
        var real_buf: [fs.max_path_bytes]u8 = undefined;
        const real_len = f.realPath(b.io, &real_buf) catch |err| switch (err) {
            error.AccessDenied, error.PermissionDenied => {
                why.* = arg;
                return error.ToolOutsideGrants;
            },
            else => {
                why.* = arg;
                return error.InvalidNativeArgument;
            },
        };
        const opened_real = real_buf[0..real_len];
        if (!withinRoots(roots, opened_real)) {
            why.* = arg;
            return error.ToolOutsideGrants;
        }
        return try a.dupe(u8, opened_real);
    }

    fn readGrantedResponseFile(
        b: *Broker,
        a: A,
        roots: []const S,
        cwd: S,
        arg: S,
        max_bytes: usize,
        why: *S,
    ) !ResponseRead {
        debug.assert(mem.startsWith(u8, arg, "@"));
        debug.assert(max_bytes <= native_tool.response_file_limit_bytes);
        if (arg.len <= 1 or mem.findScalar(u8, arg, 0) != null) {
            why.* = arg;
            return error.InvalidNativeArgument;
        }
        const raw_path = arg[1..];
        const candidate = if (fs.path.isAbsolute(raw_path)) raw_path else try join(a, &.{ cwd, raw_path });
        const real = Dir.cwd().realPathFileAlloc(b.io, candidate, a) catch |err| return switch (err) {
            error.FileNotFound, error.NotDir, error.SymLinkLoop => b.classifyMissingResponsePath(
                a,
                roots,
                cwd,
                raw_path,
                arg,
                why,
            ),
            error.AccessDenied, error.PermissionDenied => blk: {
                why.* = arg;
                break :blk error.ToolOutsideGrants;
            },
            error.NameTooLong, error.BadPathName => blk: {
                why.* = arg;
                break :blk error.InvalidNativeArgument;
            },
            else => err,
        };
        if (!withinRoots(roots, real)) {
            why.* = arg;
            return error.ToolOutsideGrants;
        }
        const f = switch (try b.openResponseFileNoBlock(real, arg, why)) {
            .opened => |file| file,
            .missing => |m| return .{ .missing = m },
            .is_dir => |d| return .{ .is_dir = d },
        };
        defer f.close(b.io);
        const opened_real = try b.verifyOpenedRegularFile(a, roots, f, arg, why) orelse return .{ .is_dir = arg };
        const bytes = try b.readBoundedRegularFile(a, f, max_bytes, why);
        return .{ .file = .{ .real_path = opened_real, .bytes = bytes } };
    }

    const OpenResponse = union(enum) { opened: Io.File, missing: S, is_dir: S };

    fn openResponseFileNoBlock(b: *Broker, real: S, arg: S, why: *S) !OpenResponse {
        debug.assert(real.len >= 2);
        debug.assert(fs.path.isAbsolute(real));
        if (@import("builtin").os.tag != .windows) {
            const fd = posix.openat(
                posix.AT.FDCWD,
                real,
                .{ .ACCMODE = .RDONLY, .NONBLOCK = true, .NOFOLLOW = true, .CLOEXEC = true },
                0,
            ) catch |err| return switch (err) {
                error.FileNotFound => .{ .missing = arg },
                error.IsDir => .{ .is_dir = arg },
                error.AccessDenied, error.PermissionDenied, error.SymLinkLoop => blk: {
                    why.* = arg;
                    break :blk error.ToolOutsideGrants;
                },
                error.NameTooLong, error.BadPathName => blk: {
                    why.* = arg;
                    break :blk error.InvalidNativeArgument;
                },
                else => err,
            };
            return .{ .opened = .{ .handle = fd, .flags = .{ .nonblocking = true } } };
        }
        const f = Dir.cwd().openFile(b.io, real, .{ .follow_symlinks = false }) catch |err| return switch (err) {
            error.FileNotFound => .{ .missing = arg },
            error.IsDir => .{ .is_dir = arg },
            error.AccessDenied, error.PermissionDenied, error.SymLinkLoop => blk: {
                why.* = arg;
                break :blk error.ToolOutsideGrants;
            },
            else => err,
        };
        return .{ .opened = f };
    }

    const response_path_segments_limit: usize = 256;
    const response_symlink_hops_limit: u32 = 40;

    fn pushSegmentsReversed(a: A, stack: *ArrayList(S), text: S, why: *S) !void {
        debug.assert(stack.items.len <= response_path_segments_limit);
        const body = if (@import("builtin").os.tag == .windows and fs.path.isAbsolute(text))
            text[fs.path.diskDesignatorWindows(text).len..]
        else
            text;
        var parts: ArrayList(S) = .empty;
        var it = mem.splitAny(u8, body, if (@import("builtin").os.tag == .windows) "/\\" else "/");
        while (it.next()) |seg| {
            if (seg.len == 0 or mem.eql(u8, seg, ".")) continue;
            if (parts.items.len + stack.items.len >= response_path_segments_limit) {
                why.* = fmt.comptimePrint("response file path exceeds {d} segments", .{response_path_segments_limit});
                return error.InvalidNativeArgument;
            }
            try parts.append(a, seg);
        }
        while (parts.pop()) |seg| try stack.append(a, seg);
        debug.assert(stack.items.len <= response_path_segments_limit);
    }

    fn absRoot(a: A, path: S) !S {
        if (@import("builtin").os.tag == .windows) {
            const disk = fs.path.diskDesignatorWindows(path);
            if (disk.len != 0) return mem.concat(a, u8, &.{ disk, "\\" });
        }
        return "/";
    }

    fn stepPath(a: A, cur: S, seg: S) !S {
        debug.assert(cur.len > 0);
        debug.assert(fs.path.isAbsolute(cur));
        if (mem.eql(u8, seg, "..")) return fs.path.dirname(cur) orelse cur;
        const at_root = mem.eql(u8, cur, "/") or
            (@import("builtin").os.tag == .windows and cur.len == 3 and cur[1] == ':' and fs.path.isSep(cur[2]));
        return if (at_root) try mem.concat(a, u8, &.{ cur, seg }) else try join(a, &.{ cur, seg });
    }

    fn verifyMissingTail(
        a: A,
        roots: []const S,
        anchor: S,
        head: S,
        stack: *ArrayList(S),
        arg: S,
        why: *S,
    ) !ResponseRead {
        debug.assert(anchor.len > 0);
        debug.assert(head.len > 0);
        if (!withinRoots(roots, anchor)) {
            why.* = arg;
            return error.ToolOutsideGrants;
        }
        var tail = head;
        while (stack.pop()) |rem| tail = try stepPath(a, tail, rem);
        if (!withinRoots(roots, tail)) {
            why.* = arg;
            return error.ToolOutsideGrants;
        }
        return .{ .missing = arg };
    }

    fn followMissingSymlink(
        b: *Broker,
        a: A,
        roots: []const S,
        cur: *S,
        child: S,
        stack: *ArrayList(S),
        hops: *u32,
        arg: S,
        why: *S,
    ) !void {
        debug.assert(cur.*.len > 0);
        debug.assert(child.len > 0);
        hops.* += 1;
        if (hops.* > response_symlink_hops_limit) {
            if (!withinRoots(roots, cur.*)) {
                why.* = arg;
                return error.ToolOutsideGrants;
            }
            why.* = fmt.comptimePrint(
                "response file path exceeds {d} symlink hops",
                .{response_symlink_hops_limit},
            );
            return error.InvalidNativeArgument;
        }
        var link_buf: [fs.max_path_bytes]u8 = undefined;
        const target_len = Dir.cwd().readLink(b.io, child, &link_buf) catch |err| switch (err) {
            error.AccessDenied, error.PermissionDenied => {
                why.* = arg;
                return error.ToolOutsideGrants;
            },
            else => {
                why.* = arg;
                return error.InvalidNativeArgument;
            },
        };
        const target = try a.dupe(u8, link_buf[0..target_len]);
        if (fs.path.isAbsolute(target)) cur.* = try absRoot(a, target);
        try pushSegmentsReversed(a, stack, target, why);
    }

    /// Distinguishes a genuinely missing response file inside grants from an outside-grant path
    /// (including dangling symlinks or symlink directories leading outside grants).
    fn classifyMissingResponsePath(
        b: *Broker,
        a: A,
        roots: []const S,
        cwd: S,
        raw_path: S,
        arg: S,
        why: *S,
    ) !ResponseRead {
        debug.assert(cwd.len >= 2);
        debug.assert(raw_path.len > 0);
        var stack: ArrayList(S) = .empty;
        try pushSegmentsReversed(a, &stack, raw_path, why);
        var cur: S = if (fs.path.isAbsolute(raw_path)) try absRoot(a, raw_path) else cwd;
        var hops: u32 = 0;
        while (stack.pop()) |seg| {
            if (mem.eql(u8, seg, "..")) {
                cur = fs.path.dirname(cur) orelse cur;
                continue;
            }
            const child = try stepPath(a, cur, seg);
            const info = Dir.cwd().statFile(b.io, child, .{ .follow_symlinks = false }) catch |err| switch (err) {
                error.FileNotFound, error.NotDir => return verifyMissingTail(
                    a,
                    roots,
                    if (err == error.NotDir) cur else child,
                    child,
                    &stack,
                    arg,
                    why,
                ),
                error.AccessDenied, error.PermissionDenied => {
                    why.* = arg;
                    return error.ToolOutsideGrants;
                },
                else => {
                    why.* = arg;
                    return error.InvalidNativeArgument;
                },
            };
            if (info.kind == .sym_link) {
                try b.followMissingSymlink(a, roots, &cur, child, &stack, &hops, arg, why);
                continue;
            }
            cur = child;
        }
        if (!withinRoots(roots, cur)) {
            why.* = arg;
            return error.ToolOutsideGrants;
        }
        return .{ .missing = arg };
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
    const cache_dir = try join(a, &.{ b.dir, "cache" });
    var why: S = "";

    // 1. `cc -E -` reads stdin and resolves `#include "local.h"` from cwd.
    try t.expectEqualStrings("0", try askBroker(&b, a, "e", .{
        .program = "cc",
        .cwd = src,
        .args = &.{ "-E", "-" },
        .stdin_b64 = try encodeB64(a, "#include \"local.h\"\nint v = LOCAL_VAL;\n"),
    }, &why));
    try t.expect(mem.find(u8, try b.answer.readFileAlloc(t.io, "e.out", a, .limited(1 << 20)), "int v = 77;") != null);
    try expectNoStagedTemps(t.io, cache_dir);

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
    try expectNoStagedTemps(t.io, cache_dir);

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

    // 6. C reads the headers of a system library that the table knows, once the script asked for it.
    if (builtin.os.tag == .linux and (try libraries.machine(a, t.io, &libraries.places, "libudev")).library != null) {
        b.o.tools.libraries = libraries.of(tooling.host_triple);
        b.o.tools.machine = true;
        const udev: native_tool.Request = .{
            .program = "cc",
            .cwd = src,
            .args = &.{ "-x", "c", "-c", "-", "-o", c_obj },
            .stdin_b64 = try encodeB64(a, "#include <libudev.h>\n"),
        };
        const ask: native_tool.Request = .{ .program = "pkg-config", .cwd = src, .args = &.{ "--libs", "libudev" } };
        for ([_]native_tool.Request{ udev, ask, udev }, [_]S{ "1", "0", "0" }) |request, status| {
            try t.expectEqualStrings(status, try askBroker(&b, a, "udev", request, &why));
        }
    }

    // 7. Full shim round-trip: normal C, binary/non-UTF-8 bytes, exact 1 MiB limit, and 1 MiB + 1 immediate refusal.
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

fn deleteIgnoreMissing(io: Io, dir: Dir, sub_path: S) void {
    dir.deleteFile(io, sub_path) catch |err| switch (err) {
        error.FileNotFound => {},
        else => debug.print("{s}: {t}\n", .{ sub_path, err }),
    };
}

test "rust.host broker expands confined response files for cc, ar, and Apple SDK" {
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
    try tmp.dir.createDirPath(t.io, "src/inc dir");
    try tmp.dir.createDirPath(t.io, "out/subdir");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/inc dir/defs.h", .data = "#define RSP_HDR 7\n" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "src/main.c",
        .data = "#include \"defs.h\"\nint answer(void) { return RSP_VAL + RSP_HDR; }\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/need_sdk.c", .data = "#include <Cocoa/Cocoa.h>\n" });
    const obj_path = try join(a, &.{ out, "main.o" });
    const inc_dir = try join(a, &.{ src, "inc dir" });
    const main_c = try join(a, &.{ src, "main.c" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "out/flags.rsp",
        .data = try fmt.allocPrint(a, "-DRSP_VAL=35 -I \"{s}\" -c \"{s}\" -o \"{s}\"\r\n", .{
            inc_dir,
            main_c,
            obj_path,
        }),
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "out/inc_only.rsp",
        .data = try fmt.allocPrint(a, "\"{s}\"\n", .{inc_dir}),
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/n1.rsp", .data = "@n2.rsp\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/n2.rsp", .data = "@n3.rsp\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/n3.rsp", .data = "@n4.rsp\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/n4.rsp", .data = "-DRSP_VAL=99\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/in_src.rsp", .data = "-DRSP_VAL=12\n" });
    try tmp.dir.symLink(t.io, "../src/in_src.rsp", "out/link_inside.rsp", .{});
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/conftest.lst", .data = "main.o\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/link_script.rsp", .data = "-Wl,--script=foo.ld main.c\n" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "out/sdk.rsp",
        .data = try fmt.allocPrint(a, "-c \"{s}\"\n", .{try join(a, &.{ src, "need_sdk.c" })}),
    });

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
    var why: S = "";

    // `cc @flags.rsp`, cross-boundary `-I @inc_only.rsp`, nested depth 4, and in-grant symlink.
    try t.expectEqualStrings(
        "0",
        try askBroker(&b, a, "cc_rsp", .{ .program = "cc", .cwd = out, .args = &.{"@flags.rsp"} }, &why),
    );
    const obj = try Dir.cwd().readFileAlloc(t.io, obj_path, a, .limited(1 << 20));
    try t.expect(obj.len > 0);
    if (builtin.os.tag == .linux) try t.expectStringStartsWith(obj, "\x7fELF");

    try t.expectEqualStrings("0", try askBroker(&b, a, "nested", .{
        .program = "cc",
        .cwd = out,
        .args = &.{ "@n1.rsp", "-I", "@inc_only.rsp", "-E", main_c },
    }, &why));
    try t.expect(mem.find(
        u8,
        try b.answer.readFileAlloc(t.io, "nested.out", a, .limited(1 << 20)),
        "return 99 + 7;",
    ) != null);

    try t.expectEqualStrings("0", try askBroker(&b, a, "link_in", .{
        .program = "cc",
        .cwd = out,
        .args = &.{ "@link_inside.rsp", "-I", inc_dir, "-E", main_c },
    }, &why));
    try t.expect(mem.find(
        u8,
        try b.answer.readFileAlloc(t.io, "link_in.out", a, .limited(1 << 20)),
        "return 12 + 7;",
    ) != null);

    // Autoconf `ar cr libconftest.a @conftest.lst` succeeds on Linux and fails once object is removed.
    if (builtin.os.tag == .linux) {
        try t.expectEqualStrings("0", try askBroker(&b, a, "ar_ok", .{
            .program = "ar",
            .cwd = out,
            .args = &.{ "cr", "libconftest.a", "@conftest.lst" },
        }, &why));
        const archive = try Dir.cwd().readFileAlloc(
            t.io,
            try join(a, &.{ out, "libconftest.a" }),
            a,
            .limited(1 << 20),
        );
        try t.expectStringStartsWith(archive, "!<arch>\n");
        try tmp.dir.deleteFile(t.io, "out/main.o");
        try t.expectEqualStrings("1", try askBroker(&b, a, "ar_missing_obj", .{
            .program = "ar",
            .cwd = out,
            .args = &.{ "cr", "libconftest.a", "@conftest.lst" },
        }, &why));
    }

    // Missing file and directory strictly inside grants exit 1 cleanly without invoking zig.
    try t.expectEqualStrings("1", try askBroker(&b, a, "missing_in", .{
        .program = "cc",
        .cwd = out,
        .args = &.{ "@no_such.rsp", "-c", main_c },
    }, &why));
    try t.expect(mem.find(
        u8,
        try b.answer.readFileAlloc(t.io, "missing_in.err", a, .limited(4096)),
        "No such file or directory",
    ) != null);
    try t.expectEqualStrings("1", try askBroker(&b, a, "is_dir", .{
        .program = "cc",
        .cwd = out,
        .args = &.{ "@subdir", "-c", main_c },
    }, &why));
    try t.expect(mem.find(
        u8,
        try b.answer.readFileAlloc(t.io, "is_dir.err", a, .limited(4096)),
        "Is a directory",
    ) != null);

    // macOS host: `ar @conftest.lst` preserves refusal, `-Wl,--script=` link in rsp returns `ld: unknown options`,
    // and expanded source files trigger Apple SDK header discovery.
    var mac_broker = try Broker.init(a, t.io, .{
        .worker = tooling.worker,
        .tools = .{ .zig = tooling.zig_dir, .shims = out, .digest = @splat(0) },
        .source = src,
        .out = try join(a, &.{ out, "subdir" }),
        .reads = &.{out},
        .probes = null,
        .env = &.{
            .{ .name = "HOST", .value = "aarch64-apple-darwin" },
            .{ .name = "TARGET", .value = "aarch64-apple-darwin" },
        },
    });
    defer mac_broker.deinit();
    try t.expectEqualStrings("1", try askBroker(&mac_broker, a, "mac_ar", .{
        .program = "ar",
        .cwd = out,
        .args = &.{ "cr", "libconftest.a", "@conftest.lst" },
    }, &why));
    try t.expect(mem.find(
        u8,
        try mac_broker.answer.readFileAlloc(t.io, "mac_ar.err", a, .limited(4096)),
        "ar: No such file or directory",
    ) != null);
    try t.expectEqualStrings("1", try askBroker(&mac_broker, a, "mac_ld", .{
        .program = "cc",
        .cwd = out,
        .args = &.{"@link_script.rsp"},
    }, &why));
    try t.expect(mem.find(
        u8,
        try mac_broker.answer.readFileAlloc(t.io, "mac_ld.err", a, .limited(4096)),
        "ld: unknown options",
    ) != null);

    mac_broker.finder = .{
        .a = mac_broker.kept.allocator(),
        .io = t.io,
        .zig = try join(mac_broker.kept.allocator(), &.{ tooling.zig_dir, "lib" }),
        .fixed = try mac_broker.kept.allocator().dupe(S, &.{ src, out }),
        .out = mac_broker.o.out,
        .sdk = null,
        .looked = true,
    };
    try t.expectError(error.MissingAppleSdk, askBroker(&mac_broker, a, "mac_sdk", .{
        .program = "cc",
        .cwd = out,
        .args = &.{"@sdk.rsp"},
    }, &why));
    try t.expectEqualStrings("Cocoa/Cocoa.h", why);
}

test "rust.host broker rejects forbidden flags, escapes, and limits in response files" {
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
    const outside = try join(a, &.{ base, "outside" });
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.createDirPath(t.io, "out");
    try tmp.dir.createDirPath(t.io, "outside");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/main.c", .data = "int f(void) { return 1; }\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "outside/secret.rsp", .data = "-DSECRET_LEAK=1\n" });
    const main_c = try join(a, &.{ src, "main.c" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/bad_plugin.rsp", .data = "-fplugin=x.so -c main.c\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/bad_script.rsp", .data = "-Wl,--script=foo.ld -c main.c\n" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "out/bad_out.rsp",
        .data = try fmt.allocPrint(a, "-c \"{s}\" -o \"{s}/bad.o\"\n", .{ main_c, outside }),
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/bad_quote.rsp", .data = "-DFOO=\"unterminated\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/bad_nul.rsp", .data = "-DFOO=1\x00-c\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/self.rsp", .data = "@self.rsp\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/cyc_a.rsp", .data = "@cyc_b.rsp\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/cyc_b.rsp", .data = "@cyc_a.rsp\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/d0.rsp", .data = "@d1.rsp\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/d1.rsp", .data = "@d2.rsp\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/d2.rsp", .data = "@d3.rsp\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/d3.rsp", .data = "@d4.rsp\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/d4.rsp", .data = "-DDEEP=1\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/empty.rsp", .data = "" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "out/outer_escape.rsp",
        .data = try fmt.allocPrint(a, "@{s}/secret.rsp\n", .{outside}),
    });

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
    var why: S = "";

    // Forbidden flags inside response files are still rejected by `native_tool.argv()`.
    for ([_]struct { S, []const S, anyerror }{
        .{ "fplugin", &.{"@bad_plugin.rsp"}, error.UnsupportedNativeFlag },
        .{ "wl_script", &.{"@bad_script.rsp"}, error.UnsupportedNativeFlag },
        .{ "out_outside", &.{"@bad_out.rsp"}, error.NativeOutputOutsideOutDir },
    }) |case| {
        try t.expectError(case[2], askBroker(&b, a, case[0], .{ .program = "cc", .cwd = out, .args = case[1] }, &why));
    }

    // Outside-grant paths and symlink escapes fail with `ToolOutsideGrants` and never leak contents.
    {
        try tmp.dir.symLink(t.io, "../outside/secret.rsp", "out/link_outside.rsp", .{});
        defer deleteIgnoreMissing(t.io, tmp.dir, "out/link_outside.rsp");
        try tmp.dir.symLink(t.io, "../outside/no_such.rsp", "out/dangling_outside.rsp", .{});
        defer deleteIgnoreMissing(t.io, tmp.dir, "out/dangling_outside.rsp");
        try tmp.dir.symLink(t.io, "../outside", "out/link_outside_dir", .{});
        defer deleteIgnoreMissing(t.io, tmp.dir, "out/link_outside_dir");
        const outside_existing = try fmt.allocPrint(a, "@{s}/secret.rsp", .{outside});
        const outside_missing = try fmt.allocPrint(a, "@{s}/no_such.rsp", .{outside});
        for ([_]struct { S, S }{
            .{ "abs_out", outside_existing },
            .{ "abs_miss", outside_missing },
            .{ "rel_out", "@../outside/secret.rsp" },
            .{ "rel_miss", "@../outside/no_such.rsp" },
            .{ "sym_out", "@link_outside.rsp" },
            .{ "sym_dang", "@dangling_outside.rsp" },
            .{ "sym_dir", "@link_outside_dir/no_such.rsp" },
            .{ "nest_out", "@outer_escape.rsp" },
        }) |case| {
            why = "";
            try t.expectError(error.ToolOutsideGrants, askBroker(&b, a, case[0], .{
                .program = "cc",
                .cwd = out,
                .args = &.{ case[1], "-E", main_c },
            }, &why));
            try t.expect(mem.find(u8, why, "SECRET_LEAK") == null);
        }
    }

    // FIFO inside OUT_DIR is refused immediately without blocking.
    if (builtin.os.tag == .linux) {
        const linux = std.os.linux;
        const fifo_z = try a.dupeSentinel(u8, try join(a, &.{ out, "myfifo" }), 0);
        const made = linux.syscall4(
            .mknodat,
            @bitCast(@as(isize, linux.AT.FDCWD)),
            @intFromPtr(fifo_z.ptr),
            linux.S.IFIFO | 0o600,
            0,
        );
        try t.expectEqual(linux.E.SUCCESS, linux.errno(made));
        defer deleteIgnoreMissing(t.io, tmp.dir, "out/myfifo");
        try t.expectError(error.UnsupportedHostFile, askBroker(&b, a, "fifo", .{
            .program = "cc",
            .cwd = out,
            .args = &.{ "@myfifo", "-E", main_c },
        }, &why));
    }

    // Exact boundary checks: 64 files (with repeated siblings) vs 65, 4096 final args (plus `@empty.rsp`) vs 4097
    // split across files, and exact cumulative read budget vs cumulative overflow across two individually valid files.
    var exact_files: ArrayList(u8) = .empty;
    for (0..native_tool.response_files_limit - 1) |_| try exact_files.appendSlice(a, "@empty.rsp ");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/files64.rsp", .data = exact_files.items });
    try exact_files.appendSlice(a, "@empty.rsp");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/files65.rsp", .data = exact_files.items });
    const expanded_64 = try b.expandResponseFiles(a, .{
        .program = "cc",
        .cwd = out,
        .args = &.{ "@files64.rsp", "-c", main_c },
    }, &why);
    try t.expectEqual(@as(usize, 2), expanded_64.args.len);

    var args_4096: ArrayList(u8) = .empty;
    for (0..native_tool.response_args_limit) |_| try args_4096.appendSlice(a, "-DX=1 ");
    try args_4096.appendSlice(a, "@empty.rsp");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/args4096.rsp", .data = args_4096.items });
    const expanded_4096 = try b.expandResponseFiles(a, .{
        .program = "cc",
        .cwd = out,
        .args = &.{"@args4096.rsp"},
    }, &why);
    try t.expectEqual(@as(usize, native_tool.response_args_limit), expanded_4096.args.len);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/one_arg.rsp", .data = "-DY=1\n" });
    try t.expectError(error.InvalidNativeArgument, b.expandResponseFiles(a, .{
        .program = "cc",
        .cwd = out,
        .args = &.{ "@args4096.rsp", "@one_arg.rsp" },
    }, &why));

    const half = native_tool.response_total_bytes_limit / 2;
    const half_buf = try a.alloc(u8, half);
    @memset(half_buf, ' ');
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/half_a.rsp", .data = half_buf });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/half_b.rsp", .data = half_buf });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/one_byte.rsp", .data = " " });
    const exact_bytes = try b.expandResponseFiles(a, .{
        .program = "cc",
        .cwd = out,
        .args = &.{ "@half_a.rsp", "@half_b.rsp" },
    }, &why);
    try t.expectEqual(@as(usize, 0), exact_bytes.args.len);
    try t.expectError(error.InvalidNativeArgument, b.expandResponseFiles(a, .{
        .program = "cc",
        .cwd = out,
        .args = &.{ "@half_a.rsp", "@half_b.rsp", "@one_byte.rsp" },
    }, &why));

    const arg_half = try a.alloc(u8, half);
    @memset(arg_half, 'a');
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/arg_half_a.rsp", .data = arg_half });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/arg_half_b.rsp", .data = arg_half });
    const exact_arg_bytes = try b.expandResponseFiles(a, .{
        .program = "cc",
        .cwd = out,
        .args = &.{ "@arg_half_a.rsp", "@arg_half_b.rsp" },
    }, &why);
    try t.expectEqual(@as(usize, 2), exact_arg_bytes.args.len);
    try t.expectError(error.InvalidNativeArgument, b.expandResponseFiles(a, .{
        .program = "cc",
        .cwd = out,
        .args = &.{ "@arg_half_a.rsp", "@arg_half_b.rsp", "-DX" },
    }, &why));

    const too_large = try a.alloc(u8, native_tool.response_file_limit_bytes + 1);
    @memset(too_large, ' ');
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/huge.rsp", .data = too_large });

    for ([_]struct { S, S }{
        .{ "empty_at", "@" },
        .{ "self_cyc", "@self.rsp" },
        .{ "two_cyc", "@cyc_a.rsp" },
        .{ "deep", "@d0.rsp" },
        .{ "fanout", "@files65.rsp" },
        .{ "huge", "@huge.rsp" },
        .{ "quote", "@bad_quote.rsp" },
        .{ "nul", "@bad_nul.rsp" },
    }) |case| {
        try t.expectError(error.InvalidNativeArgument, askBroker(&b, a, case[0], .{
            .program = "cc",
            .cwd = out,
            .args = &.{ case[1], "-E", main_c },
        }, &why));
    }
}

test "rust.host shim and broker handle response files with stdin" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .linux and builtin.os.tag != .macos) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const tooling = try confinedTooling(a);
    const shim_src: S = blk: {
        if (t.environ.getPosix("BLAZE_HOST_FIXTURE")) |root| {
            const p = try join(a, &.{ root, "shims", "cc" });
            if (Dir.cwd().access(t.io, p, .{})) |_| break :blk p else |_| {}
        }
        if (Dir.cwd().realPathFileAlloc(t.io, "zig-out/bin/blaze-host-tool", a)) |p| break :blk p else |_| {}
        return error.SkipZigTest;
    };
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const src = try join(a, &.{ base, "src" });
    const out = try join(a, &.{ base, "out" });
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.createDirPath(t.io, "out");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/defs.rsp", .data = "-DRSP_VAL=12\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/stdin_inner.rsp", .data = "-E -\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/stdin_outer.rsp", .data = "@defs.rsp @stdin_inner.rsp\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/told.rsp", .data = "-print-search-dirs\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/ver.rsp", .data = "--version\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "out/unk.rsp", .data = "-V\n" });
    const cc_shim = try join(a, &.{ out, "cc" });
    try Dir.cwd().copyFile(shim_src, Dir.cwd(), cc_shim, t.io, .{});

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
    try b.start();
    defer b.finish();

    // 1. Raw `-` combined with `@defs.rsp`.
    const combined = try runShim(
        a,
        t.io,
        cc_shim,
        out,
        b.dir,
        &.{ "-E", "-", "@defs.rsp" },
        "int from_raw = RSP_VAL;\n",
    );
    try t.expectEqual(process.Child.Term{ .exited = 0 }, combined.term);
    try t.expect(mem.find(u8, combined.stdout, "int from_raw = 12;") != null);

    // 2. Stdin `-` introduced strictly via nested response files (`@stdin_outer.rsp` -> `@stdin_inner.rsp`).
    const nested = try runShim(a, t.io, cc_shim, out, b.dir, &.{"@stdin_outer.rsp"}, "int from_rsp = RSP_VAL;\n");
    try t.expectEqual(process.Child.Term{ .exited = 0 }, nested.term);
    try t.expect(mem.find(u8, nested.stdout, "int from_rsp = 12;") != null);

    // 3. Expanded `-print-search-dirs`, `--version`, and `-V` combined with raw `-` suppress stdin cleanly.
    const told_res = try runShim(a, t.io, cc_shim, out, b.dir, &.{ "-E", "-", "@told.rsp" }, "");
    try t.expectEqual(process.Child.Term{ .exited = 0 }, told_res.term);
    try t.expectEqualStrings("programs: =\nlibraries: =\n", told_res.stdout);

    const ver_res = try runShim(a, t.io, cc_shim, out, b.dir, &.{ "-E", "-", "@ver.rsp" }, "");
    try t.expectEqual(process.Child.Term{ .exited = 0 }, ver_res.term);
    try t.expect(ver_res.stdout.len > 0);

    const unk_res = try runShim(a, t.io, cc_shim, out, b.dir, &.{ "-E", "-", "@unk.rsp" }, "");
    try t.expectEqual(process.Child.Term{ .exited = 1 }, unk_res.term);
    try t.expect(mem.find(u8, unk_res.stderr, "error: unknown clang option") != null);

    b.finish();
    try t.expectEqual(@as(?anyerror, null), b.failed);
}

fn expectNoStagedTemps(io: Io, cache_dir: S) !void {
    var dir = try Dir.cwd().openDir(io, cache_dir, .{ .iterate = true });
    defer dir.close(io);
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (mem.startsWith(u8, entry.name, "stdin-") or
            mem.startsWith(u8, entry.name, "assembly-") or
            mem.startsWith(u8, entry.name, "null-"))
        {
            debug.print("leftover staged temp file: {s}\n", .{entry.name});
            return error.LeftoverStagedTempFile;
        }
    }
}

fn builtShimPath(a: A) !?S {
    const t = testing;
    if (t.environ.getPosix("BLAZE_HOST_FIXTURE")) |root| {
        const p = try join(a, &.{ root, "shims", "cc" });
        if (Dir.cwd().access(t.io, p, .{})) |_| return p else |_| {}
    }
    if (Dir.cwd().realPathFileAlloc(t.io, "zig-out/bin/blaze-host-tool", a)) |p| return p else |_| {}
    return null;
}

fn builtParentsPath(a: A) !?S {
    const t = testing;
    const lib_name = if (@import("builtin").os.tag == .macos)
        "libblaze-host-parents.dylib"
    else
        "libblaze-host-parents.so";
    if (t.environ.getPosix("BLAZE_HOST_FIXTURE")) |root| {
        const p = try join(a, &.{ root, "shims", lib_name });
        if (Dir.cwd().access(t.io, p, .{})) |_| return p else |_| {}
    }
    if (Dir.cwd().realPathFileAlloc(t.io, try join(a, &.{ "zig-out/bin", lib_name }), a)) |p| return p else |_| {}
    return null;
}

test "rust.host broker runs 8 concurrent cc requests with stdin, assembly, and /dev/null identically to sequential" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .linux and builtin.os.tag != .macos) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const tooling = try confinedTooling(a);
    const shim_src = try builtShimPath(a) orelse return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const src = try join(a, &.{ base, "src" });
    const shims = try join(a, &.{ base, "shims" });
    const out_seq = try join(a, &.{ base, "out_seq" });
    const out_par = try join(a, &.{ base, "out_par" });
    for ([_]S{ "src", "shims", "out_seq", "out_par" }) |sub| try tmp.dir.createDirPath(t.io, sub);
    const cc_shim = try join(a, &.{ shims, "cc" });
    try Dir.cwd().copyFile(shim_src, Dir.cwd(), cc_shim, t.io, .{});

    for ([_][2]S{
        .{ "src/c0.c", "int f0(int x) { return x * 3 + 1; }\n" },
        .{ "src/c1.c", "int f1(int x) { return x * 5 + 2; }\n" },
        .{ "src/c2.c", "int f2(int x) { return x * 7 + 3; }\n" },
        .{ "src/a0.S", "#define V0 11\n.data\n.globl sym0\nsym0:\n.long V0\n" },
        .{ "src/a1.S", "#define V1 22\n.data\n.globl sym1\nsym1:\n.long V1\n" },
    }) |file| try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });

    const JobSpec = struct {
        out_name: ?S,
        args: []const S,
        stdin_text: S = "",
    };
    const makeSpecs = struct {
        fn build(alloc: A, out_dir: S) ![8]JobSpec {
            return .{
                .{
                    .out_name = "c0.o",
                    .args = try alloc.dupe(S, &.{ "-O2", "-c", "c0.c", "-o", try join(alloc, &.{ out_dir, "c0.o" }) }),
                },
                .{
                    .out_name = "c1.o",
                    .args = try alloc.dupe(S, &.{ "-O2", "-c", "c1.c", "-o", try join(alloc, &.{ out_dir, "c1.o" }) }),
                },
                .{
                    .out_name = "c2.o",
                    .args = try alloc.dupe(S, &.{ "-O2", "-c", "c2.c", "-o", try join(alloc, &.{ out_dir, "c2.o" }) }),
                },
                .{
                    .out_name = "a0.o",
                    .args = try alloc.dupe(S, &.{ "-c", "a0.S", "-o", try join(alloc, &.{ out_dir, "a0.o" }) }),
                },
                .{
                    .out_name = "a1.o",
                    .args = try alloc.dupe(S, &.{ "-c", "a1.S", "-o", try join(alloc, &.{ out_dir, "a1.o" }) }),
                },
                .{
                    .out_name = "s0.o",
                    .args = try alloc.dupe(
                        S,
                        &.{ "-x", "c", "-O2", "-c", "-", "-o", try join(alloc, &.{ out_dir, "s0.o" }) },
                    ),
                    .stdin_text = "int s0(int x) { return x + 101; }\n",
                },
                .{
                    .out_name = "s1.o",
                    .args = try alloc.dupe(
                        S,
                        &.{ "-x", "c", "-O2", "-c", "-", "-o", try join(alloc, &.{ out_dir, "s1.o" }) },
                    ),
                    .stdin_text = "int s1(int x) { return x + 202; }\n",
                },
                .{ .out_name = null, .args = &.{ "-c", "c0.c", "-o", "/dev/null" } },
            };
        }
    }.build;

    const seq_specs = try makeSpecs(a, out_seq);
    var seq_broker = try Broker.init(a, t.io, .{
        .worker = tooling.worker,
        .tools = .{ .zig = tooling.zig_dir, .shims = shims, .digest = @splat(0) },
        .source = src,
        .out = out_seq,
        .reads = &.{},
        .probes = null,
        .env = &.{
            .{ .name = "HOST", .value = tooling.host_triple },
            .{ .name = "TARGET", .value = tooling.host_triple },
            .{ .name = "NUM_JOBS", .value = "1" },
        },
    });
    defer seq_broker.deinit();
    try t.expectEqual(@as(u32, 1), seq_broker.max_concurrent);
    try seq_broker.start();
    for (seq_specs) |spec| {
        const res = try runShim(a, t.io, cc_shim, src, seq_broker.dir, spec.args, spec.stdin_text);
        errdefer debug.print("seq stderr: {s}\n", .{res.stderr});
        try t.expectEqual(process.Child.Term{ .exited = 0 }, res.term);
    }
    seq_broker.finish();
    try t.expectEqual(@as(?anyerror, null), seq_broker.failed);
    try t.expectEqual(@as(u32, 1), seq_broker.peak_active);

    const par_specs = try makeSpecs(a, out_par);
    var par_broker = try Broker.init(a, t.io, .{
        .worker = tooling.worker,
        .tools = .{ .zig = tooling.zig_dir, .shims = shims, .digest = @splat(0) },
        .source = src,
        .out = out_par,
        .reads = &.{},
        .probes = null,
        .env = &.{
            .{ .name = "HOST", .value = tooling.host_triple },
            .{ .name = "TARGET", .value = tooling.host_triple },
            .{ .name = "NUM_JOBS", .value = "8" },
        },
    });
    defer par_broker.deinit();
    try t.expectEqual(@as(u32, 8), par_broker.max_concurrent);
    try par_broker.start();

    const RunSlot = struct {
        io: Io,
        cc_shim: S,
        cwd: S,
        tools_dir: S,
        spec: JobSpec,
        err: ?anyerror = null,
        exited: ?u8 = null,

        fn run(slot: *@This()) void {
            var local = heap.ArenaAllocator.init(heap.smp_allocator);
            defer local.deinit();
            const res = runShim(
                local.allocator(),
                slot.io,
                slot.cc_shim,
                slot.cwd,
                slot.tools_dir,
                slot.spec.args,
                slot.spec.stdin_text,
            ) catch |err| {
                slot.err = err;
                return;
            };
            slot.exited = switch (res.term) {
                .exited => |code| code,
                else => 255,
            };
        }
    };
    var slots: [par_specs.len]RunSlot = undefined;
    var group: Io.Group = .init;
    defer group.cancel(t.io);
    for (&slots, par_specs) |*slot, spec| {
        slot.* = .{ .io = t.io, .cc_shim = cc_shim, .cwd = src, .tools_dir = par_broker.dir, .spec = spec };
        try group.concurrent(t.io, RunSlot.run, .{slot});
    }
    try group.await(t.io);
    par_broker.finish();
    try t.expectEqual(@as(?anyerror, null), par_broker.failed);
    try t.expect(par_broker.peak_active >= 2);
    try expectNoStagedTemps(t.io, try join(a, &.{ par_broker.dir, "cache" }));
    for (slots, par_specs) |slot, spec| {
        try t.expectEqual(@as(?anyerror, null), slot.err);
        try t.expectEqual(@as(?u8, 0), slot.exited);
        if (spec.out_name) |out_name| {
            const seq_bytes = try Dir.cwd().readFileAlloc(
                t.io,
                try join(a, &.{ out_seq, out_name }),
                a,
                .limited(1 << 20),
            );
            const par_bytes = try Dir.cwd().readFileAlloc(
                t.io,
                try join(a, &.{ out_par, out_name }),
                a,
                .limited(1 << 20),
            );
            try t.expect(seq_bytes.len > 0);
            try t.expectEqualSlices(u8, seq_bytes, par_bytes);
        }
    }
}

test "rust.host broker propagates concurrent failure cleanly and orders metadata canonically" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .linux and builtin.os.tag != .macos) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const tooling = try confinedTooling(a);
    const shim_src = try builtShimPath(a) orelse return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const src = try join(a, &.{ base, "src" });
    const shims = try join(a, &.{ base, "shims" });
    const out = try join(a, &.{ base, "out" });
    for ([_]S{ "src", "shims", "out" }) |sub| try tmp.dir.createDirPath(t.io, sub);
    const cc_shim = try join(a, &.{ shims, "cc" });
    try Dir.cwd().copyFile(shim_src, Dir.cwd(), cc_shim, t.io, .{});
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/ok.c", .data = "int ok(void) { return 7; }\n" });

    // `resolveMaxConcurrent` honors explicit override, clamps `NUM_JOBS` to `1..max_concurrent_limit`, and defaults to
    // max.
    try t.expectEqual(@as(u32, 4), Broker.resolveMaxConcurrent(.{
        .worker = "",
        .tools = .{ .zig = "", .shims = "", .digest = @splat(0) },
        .source = "",
        .out = "",
        .reads = &.{},
        .probes = null,
        .env = &.{.{ .name = "NUM_JOBS", .value = "4" }},
    }));
    try t.expectEqual(Broker.max_concurrent_limit, Broker.resolveMaxConcurrent(.{
        .worker = "",
        .tools = .{ .zig = "", .shims = "", .digest = @splat(0) },
        .source = "",
        .out = "",
        .reads = &.{},
        .probes = null,
        .env = &.{.{ .name = "NUM_JOBS", .value = "99" }},
    }));
    try t.expectEqual(@as(u32, 1), Broker.resolveMaxConcurrent(.{
        .worker = "",
        .tools = .{ .zig = "", .shims = "", .digest = @splat(0) },
        .source = "",
        .out = "",
        .reads = &.{},
        .probes = null,
        .env = &.{.{ .name = "NUM_JOBS", .value = "0" }},
    }));
    try t.expectEqual(@as(u32, 3), Broker.resolveMaxConcurrent(.{
        .worker = "",
        .tools = .{ .zig = "", .shims = "", .digest = @splat(0) },
        .source = "",
        .out = "",
        .reads = &.{},
        .probes = null,
        .env = &.{.{ .name = "NUM_JOBS", .value = "8" }},
        .max_concurrent = 3,
    }));

    // Canonical ordering of `missing` regardless of request arrival order.
    var order_a = try Broker.init(a, t.io, .{
        .worker = tooling.worker,
        .tools = .{ .zig = tooling.zig_dir, .shims = shims, .digest = @splat(0) },
        .source = src,
        .out = try join(a, &.{ out, "ma" }),
        .reads = &.{},
        .probes = null,
        .env = &.{
            .{ .name = "HOST", .value = tooling.host_triple },
            .{ .name = "TARGET", .value = tooling.host_triple },
        },
    });
    defer order_a.deinit();
    var order_b = try Broker.init(a, t.io, .{
        .worker = tooling.worker,
        .tools = .{ .zig = tooling.zig_dir, .shims = shims, .digest = @splat(0) },
        .source = src,
        .out = try join(a, &.{ out, "mb" }),
        .reads = &.{},
        .probes = null,
        .env = &.{
            .{ .name = "HOST", .value = tooling.host_triple },
            .{ .name = "TARGET", .value = tooling.host_triple },
        },
    });
    defer order_b.deinit();
    var why: S = "";
    _ = try askBroker(
        &order_a,
        a,
        "z",
        .{ .program = "pkg-config", .cwd = src, .args = &.{ "--libs", "z-missing" } },
        &why,
    );
    _ = try askBroker(
        &order_a,
        a,
        "a",
        .{ .program = "pkg-config", .cwd = src, .args = &.{ "--libs", "a-missing" } },
        &why,
    );
    _ = try askBroker(
        &order_b,
        a,
        "a",
        .{ .program = "pkg-config", .cwd = src, .args = &.{ "--libs", "a-missing" } },
        &why,
    );
    _ = try askBroker(
        &order_b,
        a,
        "z",
        .{ .program = "pkg-config", .cwd = src, .args = &.{ "--libs", "z-missing" } },
        &why,
    );
    const q1: probes.Asked = .{ .question = @splat(1), .answer = @splat(9) };
    const q2: probes.Asked = .{ .question = @splat(2), .answer = @splat(3) };
    try order_a.asked.appendSlice(order_a.kept.allocator(), &.{ q2, q1 });
    try order_b.asked.appendSlice(order_b.kept.allocator(), &.{ q1, q2 });
    order_a.fail(error.UnsupportedNativeFlag, "-fplugin=z.so");
    order_a.fail(error.NativeOutputOutsideOutDir, "a.o");
    order_b.fail(error.NativeOutputOutsideOutDir, "a.o");
    order_b.fail(error.UnsupportedNativeFlag, "-fplugin=z.so");
    order_a.finish();
    order_b.finish();
    try t.expectEqualDeep(&[_]S{ "a-missing", "z-missing" }, order_a.missing.items);
    try t.expectEqualDeep(order_a.missing.items, order_b.missing.items);
    try t.expectEqualDeep(&[_]probes.Asked{ q1, q2 }, order_a.asked.items);
    try t.expectEqualDeep(order_a.asked.items, order_b.asked.items);
    try t.expectEqual(@as(?anyerror, error.NativeOutputOutsideOutDir), order_a.failed);
    try t.expectEqual(order_a.failed, order_b.failed);
    try t.expectEqualStrings("a.o", order_a.why);
    try t.expectEqualStrings(order_a.why, order_b.why);

    // Concurrent failure drains all in-flight tasks cleanly without hangs or use-after-free.
    var b = try Broker.init(a, t.io, .{
        .worker = tooling.worker,
        .tools = .{ .zig = tooling.zig_dir, .shims = shims, .digest = @splat(0) },
        .source = src,
        .out = out,
        .reads = &.{},
        .probes = null,
        .env = &.{
            .{ .name = "HOST", .value = tooling.host_triple },
            .{ .name = "TARGET", .value = tooling.host_triple },
        },
        .max_concurrent = 4,
    });
    defer b.deinit();
    try b.start();

    const Slot = struct {
        io: Io,
        cc_shim: S,
        cwd: S,
        tools_dir: S,
        args: []const S,
        err: ?anyerror = null,
        exited: ?u8 = null,

        fn run(slot: *@This()) void {
            var local = heap.ArenaAllocator.init(heap.smp_allocator);
            defer local.deinit();
            const res = runShim(
                local.allocator(),
                slot.io,
                slot.cc_shim,
                slot.cwd,
                slot.tools_dir,
                slot.args,
                "",
            ) catch |err| {
                slot.err = err;
                return;
            };
            slot.exited = switch (res.term) {
                .exited => |code| code,
                else => 255,
            };
        }
    };
    const cases = [_][]const S{
        &.{ "-c", "ok.c", "-o", try join(a, &.{ out, "ok0.o" }) },
        &.{ "-fplugin=x.so", "-c", "ok.c", "-o", try join(a, &.{ out, "bad.o" }) },
        &.{ "-c", "ok.c", "-o", try join(a, &.{ out, "ok1.o" }) },
        &.{ "-c", "ok.c", "-o", try join(a, &.{ out, "ok2.o" }) },
    };
    var slots: [cases.len]Slot = undefined;
    var group: Io.Group = .init;
    defer group.cancel(t.io);
    for (&slots, cases) |*slot, args| {
        slot.* = .{ .io = t.io, .cc_shim = cc_shim, .cwd = src, .tools_dir = b.dir, .args = args };
        try group.concurrent(t.io, Slot.run, .{slot});
    }
    try group.await(t.io);
    b.finish();
    for (slots) |slot| {
        try t.expectEqual(@as(?anyerror, null), slot.err);
        try t.expect(slot.exited != null);
    }
    try t.expectEqual(@as(?u8, 1), slots[1].exited);
    try t.expectEqual(@as(?anyerror, error.UnsupportedNativeFlag), b.failed);
    try t.expect(mem.find(u8, b.why, "-fplugin=x.so") != null);
}

test "rust.host confined +tools script runs 8 parallel cc jobs and make -j8 under builder limits" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .linux and builtin.os.tag != .macos) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const tooling = try confinedTooling(a);
    const shim_src = try builtShimPath(a) orelse return error.SkipZigTest;
    const parents_src = try builtParentsPath(a) orelse return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const src = try join(a, &.{ base, "src" });
    const shims = try join(a, &.{ base, "shims" });
    const out_par = try join(a, &.{ base, "out_par" });
    const out_seq = try join(a, &.{ base, "out_seq" });
    for ([_]S{ "src", "shims", "out_par", "out_seq" }) |sub| try tmp.dir.createDirPath(t.io, sub);

    const parents_name = if (builtin.os.tag == .macos) "libblaze-host-parents.dylib" else "libblaze-host-parents.so";
    try Dir.cwd().copyFile(parents_src, Dir.cwd(), try join(a, &.{ shims, parents_name }), t.io, .{});
    for ([_]S{ "sh", "make", "cc", "ar", "ranlib", "echo", "rm", "cat" }) |tool_name| {
        try Dir.cwd().copyFile(shim_src, Dir.cwd(), try join(a, &.{ shims, tool_name }), t.io, .{});
    }
    for (0..8) |i| {
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fmt.allocPrint(a, "src/s{d}.c", .{i}),
            .data = try fmt.allocPrint(a, "int fn_{d}(int x) {{ return x + {d}; }}\n", .{ i, i + 10 }),
        });
    }
    const driver_c = try join(a, &.{ base, "driver.c" });
    const driver_bin = try join(a, &.{ base, "driver" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "driver.c",
        .data =
        \\#include <spawn.h>
        \\#include <stdio.h>
        \\#include <stdlib.h>
        \\#include <sys/wait.h>
        \\#include <unistd.h>
        \\extern char **environ;
        \\static int run_sh(const char *cmd) {
        \\    char sh_path[4096];
        \\    snprintf(sh_path, sizeof(sh_path), "%s/sh", getenv("PATH"));
        \\    char *argv[] = {"sh", "-c", (char *)cmd, NULL};
        \\    pid_t pid;
        \\    if (posix_spawn(&pid, sh_path, NULL, NULL, argv, environ) != 0) return 1;
        \\    int st = 0;
        \\    if (waitpid(pid, &st, 0) != pid) return 1;
        \\    return WIFEXITED(st) ? WEXITSTATUS(st) : 1;
        \\}
        \\int main(void) {
        \\    const char *jobs = getenv("NUM_JOBS");
        \\    if (!jobs || atoi(jobs) < 1) return 2;
        \\    if (run_sh(
        \\        "cc -O2 -c s0.c -o \"$OUT_DIR/p0.o\" &\n"
        \\        "cc -O2 -c s1.c -o \"$OUT_DIR/p1.o\" &\n"
        \\        "cc -O2 -c s2.c -o \"$OUT_DIR/p2.o\" &\n"
        \\        "cc -O2 -c s3.c -o \"$OUT_DIR/p3.o\" &\n"
        \\        "cc -O2 -c s4.c -o \"$OUT_DIR/p4.o\" &\n"
        \\        "cc -O2 -c s5.c -o \"$OUT_DIR/p5.o\" &\n"
        \\        "cc -O2 -c s6.c -o \"$OUT_DIR/p6.o\" &\n"
        \\        "cc -O2 -c s7.c -o \"$OUT_DIR/p7.o\" &\n"
        \\        "wait\n"
        \\    ) != 0) return 3;
        \\    if (run_sh(
        \\        "cat > \"$OUT_DIR/Makefile\" <<'EOF'\n"
        \\        "all: libmade.a\n"
        \\        "m0.o: s0.c ; @$(CC) -O2 -c $< -o $@\n"
        \\        "m1.o: s1.c ; @$(CC) -O2 -c $< -o $@\n"
        \\        "m2.o: s2.c ; @$(CC) -O2 -c $< -o $@\n"
        \\        "m3.o: s3.c ; @$(CC) -O2 -c $< -o $@\n"
        \\        "libmade.a: m0.o m1.o m2.o m3.o ; @$(AR) rcs $@ $^\n"
        \\        "EOF\n"
        \\        "make -C \"$OUT_DIR\" VPATH=\"$CARGO_MANIFEST_DIR\" -j\"$NUM_JOBS\" CC=cc AR=ar all\n"
        \\    ) != 0) return 4;
        \\    puts("cargo:ok=1");
        \\    return 0;
        \\}
        ,
    });
    const compiled = try process.run(a, t.io, .{
        .argv = &.{ try join(a, &.{ tooling.zig_dir, "zig" }), "cc", driver_c, "-o", driver_bin },
    });
    errdefer debug.print("driver build failed: {s}\n", .{compiled.stderr});
    try t.expectEqual(process.Child.Term{ .exited = 0 }, compiled.term);

    var runner: host.Runner = .{
        .io = t.io,
        .worker = tooling.worker,
        .program = .{ .script = .{ .zig = tooling.zig_dir, .shims = shims, .digest = @splat(0) } },
    };
    for ([_]struct { out: S, jobs: S }{
        .{ .out = out_par, .jobs = "8" },
        .{ .out = out_seq, .jobs = "1" },
    }) |case| {
        const res = runner.run(a, driver_bin, src, case.out, &.{
            .{ .name = "HOST", .value = tooling.host_triple },
            .{ .name = "TARGET", .value = tooling.host_triple },
            .{ .name = "PATH", .value = shims },
            .{ .name = "NUM_JOBS", .value = case.jobs },
            .{ .name = "TMPDIR", .value = try @import("environment.zig").temporary(a, case.out) },
        }) catch |err| {
            debug.print("confined parallel script (NUM_JOBS={s}) failed: {s}\n", .{ case.jobs, runner.diagnostic });
            return err;
        };
        try t.expectEqualStrings("cargo:ok=1\n", res.stdout);
    }

    for ([_]S{
        "p0.o", "p1.o", "p2.o", "p3.o", "p4.o",      "p5.o", "p6.o", "p7.o",
        "m0.o", "m1.o", "m2.o", "m3.o", "libmade.a",
    }) |art| {
        const par_bytes = try Dir.cwd().readFileAlloc(t.io, try join(a, &.{ out_par, art }), a, .limited(1 << 20));
        const seq_bytes = try Dir.cwd().readFileAlloc(t.io, try join(a, &.{ out_seq, art }), a, .limited(1 << 20));
        try t.expect(par_bytes.len > 0);
        try t.expectEqualSlices(u8, seq_bytes, par_bytes);
    }
}
