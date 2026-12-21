//! Source-backed sessions. A request owns its compiler world. Only validated
//! declarations and binding source survive into the next request.
const std = @import("std");
const builtin = @import("builtin");
const Io = std.Io;
const A = std.mem.Allocator;
const Bytes = []const u8;
const V = std.json.Value;
const Init = std.process.Init;
const common = @import("common.zig");
const eq = common.eq;
const workspace = @import("../sema/workspace.zig");
const resolve = @import("../sema/resolve.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const jit = @import("../codegen/jit.zig");
const arm = @import("../codegen/aarch64.zig");
const max_size = 1 << 20;
const supported = builtin.cpu.arch == .aarch64 and builtin.os.tag.isDarwin();

fn json(a: A, value: anytype) !Bytes {
    return std.json.Stringify.valueAlloc(a, value, .{});
}
fn trim(s: Bytes) Bytes {
    return std.mem.trim(u8, s, " \r\n\t");
}
const Result = struct {
    ok: bool = true,
    value: V = .null,
    stdout: Bytes = "",
    diagnostics: []const typeck.Diagnostic = &.{},
    session: Bytes = "default",
    elapsed_ms: f64 = 0,

    fn failure(a: A, kind: Bytes) !Result {
        return .{ .ok = false, .diagnostics = try a.dupe(typeck.Diagnostic, &.{.{ .kind = kind }}) };
    }
};

extern "c" fn sandbox_init(profile: [*:0]const u8, flags: u64, message: ?*?[*:0]u8) c_int;

// Drain stdout concurrently with execution. A successful child appends its
// scalar return register as a fixed-size trailer, outside the text protocol.
fn execute(a: A, module: *lower.LoweredModule, ty: typeck.TypeId) !Result {
    if (comptime !supported) return error.UnsupportedPlatform;
    const entry = module.main_fn orelse return error.NoMain;
    var compiled = try arm.compileModule(a, &module.module, .native);
    defer compiled.deinit(a);
    var fds: [2]c_int = undefined;
    if (std.c.pipe(&fds) != 0) return error.PipeFailed;
    defer _ = std.c.close(fds[0]);
    const pid = std.c.fork();
    if (pid == 0) {
        _ = std.c.close(fds[0]);
        if (std.c.dup2(fds[1], 1) < 0) std.c._exit(1);
        _ = std.c.close(fds[1]);
        _ = std.c.close(0);
        _ = std.c.alarm(5);
        // MAP_JIT mappings and their write protection belong to the executing process.
        const loaded = jit.JitArena.loadNamed(std.heap.page_allocator, &compiled, &module.module) catch std.c._exit(5);
        if (sandbox_init("(version 1)(deny default)", 0, null) != 0) std.c._exit(4);
        const word = loaded.call0(entry) catch std.c._exit(2);
        if (std.c.write(1, std.mem.asBytes(&word), 8) != 8) std.c._exit(3);
        std.c._exit(0);
    }
    _ = std.c.close(fds[1]);
    if (pid < 0) return error.ForkFailed;
    var output: std.ArrayList(u8) = .empty;
    var buf: [8192]u8 = undefined;
    var failed = false;
    while (true) {
        const n = std.c.read(fds[0], &buf, buf.len);
        if (n < 0 and std.c.errno(n) == .INTR) continue;
        if (n <= 0) {
            failed = failed or n < 0;
            break;
        }
        if (output.items.len + @as(usize, @intCast(n)) > max_size + 8) failed = true;
        if (!failed) output.appendSlice(a, buf[0..@intCast(n)]) catch {
            failed = true;
        };
    }
    var status: c_int = 0;
    while (std.c.waitpid(pid, &status, 0) < 0) if (std.c.errno(-1) != .INTR) return error.WaitFailed;
    if (failed) return error.OutputCaptureFailed;
    if (status == 5 << 8) return error.JitLoadFailed;
    if (status == 4 << 8) return error.SandboxFailed;
    if (status & 0x7f == @backingInt(std.c.SIG.ALRM)) return error.JitTimeout;
    if (status != 0 or output.items.len < 8) return error.JitExecutionFailed;
    const end = output.items.len - 8;
    const value = std.mem.readInt(i64, output.items[end..][0..8], .little);
    return .{ .stdout = output.items[0..end], .value = switch (ty) {
        typeck.TY_BOOL => .{ .bool = value != 0 },
        typeck.TY_VOID => .null,
        else => .{ .integer = value },
    } };
}

fn rejected(a: A, diagnostics: []const typeck.Diagnostic) !Result {
    const copy = try a.dupe(typeck.Diagnostic, diagnostics);
    for (copy) |*d| {
        inline for (.{ "kind", "symbol", "file", "fn_name", "message" }) |key| {
            @field(d, key) = try a.dupe(u8, @field(d, key));
        }
    }
    return .{ .ok = false, .diagnostics = copy };
}

fn compile(a: A, src: Bytes) !Result {
    var ws = try workspace.Workspace.loadFromSource(a, "repl", src);
    defer ws.deinit(a);
    if (ws.totalParseErrors() + ws.totalInvalidTokens() != 0) return error.ParseError;
    var res = try resolve.resolveWorkspace(a, &ws);
    defer res.deinit(a);
    var tc = try typeck.checkWorkspace(a, &ws, &res);
    defer tc.deinit(a);
    if (tc.error_count != 0) return rejected(a, tc.diagnostics.items);
    if (res.error_count != 0) return error.ResolveError;
    var module = try lower.lowerWorkspace(a, &ws, &res, &tc, .{ .jobs = 1, .collect_errors = 16 });
    defer module.deinit(a);
    if (module.diagnostics.items.len != 0) return rejected(a, module.diagnostics.items);
    // Read the identity specialization's inferred type before the wrapper
    // coerces it to a machine word. Never present an aggregate address as i64.
    const identity = ws.interner.lookup("__blaze_value");
    const names = res.items.items(.name);
    const ty = for (module.fn_abis.items) |abi| {
        if (abi.item_id < names.len and names[abi.item_id] == identity) break abi.ret_ty;
    } else typeck.TY_VOID;
    switch (ty) {
        typeck.TY_VOID, typeck.TY_BOOL, typeck.TY_U8...typeck.TY_ISIZE => return execute(a, &module, ty),
        else => return error.UnsupportedResultType,
    }
}

const History = struct { items: Bytes = "", bindings: Bytes = "" };
const Session = struct {
    pool: A,
    id: Bytes = "default",
    path: ?Bytes = null,
    items: std.ArrayList(u8) = .empty,
    bindings: std.ArrayList(u8) = .empty,

    fn read(a: A, io: Io, path: Bytes) !History {
        const bytes = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(max_size)) catch |err| switch (err) {
            error.FileNotFound => return .{},
            else => return err,
        };
        return std.json.parseFromSliceLeaky(History, a, bytes, .{});
    }
    fn eval(self: *Session, a: A, io: Io, code: Bytes, reset: bool) !Result {
        const start = Io.Clock.Timestamp.now(io, .boot);
        var result = self.submit(a, io, trim(code), reset) catch |err| try Result.failure(a, @errorName(err));
        result.session = self.id;
        result.elapsed_ms = common.elapsedMs(start, .now(io, .boot));
        return result;
    }
    fn submit(self: *Session, a: A, io: Io, code: Bytes, reset: bool) !Result {
        var lock: ?Io.File = null;
        defer if (lock) |file| file.close(io);
        var next = History{ .items = self.items.items, .bindings = self.bindings.items };
        if (self.path) |path| {
            lock = try Io.Dir.cwd().createFile(io, try std.fmt.allocPrint(a, "{s}.lock", .{path}), .{ .lock = .exclusive, .truncate = false });
            if (!reset) next = try read(a, io, path);
        }
        if (reset) next = .{};
        if (eq(code, ":defs")) return .{ .value = .{ .string = try std.mem.concat(a, u8, &.{ next.items, next.bindings }) } };
        const declaration = trim(if (std.mem.startsWith(u8, code, "pub ")) code[4..] else code);
        var words = std.mem.tokenizeAny(u8, declaration, " \t\n\r");
        const keyword = words.next() orelse "";
        const item = eq(keyword, "fn") or eq(keyword, "struct") or eq(keyword, "enum") or eq(keyword, "const") or eq(keyword, "impl");
        const binding = eq(keyword, "let");
        const definition = item or binding;
        if (definition) {
            const dest = if (item) &next.items else &next.bindings;
            dest.* = try std.mem.concat(a, u8, &.{ dest.*, code, if (binding and !std.mem.endsWith(u8, code, ";")) ";\n" else "\n" });
        }
        const statement = definition or code.len == 0 or std.mem.endsWith(u8, code, ";");
        // Take the function address so demand-driven lowering also checks
        // the body of a newly submitted non-generic function.
        var probe: Bytes = "";
        if (eq(keyword, "fn")) {
            const name = trim(std.mem.sliceTo(declaration[2..], '('));
            if (std.mem.indexOfScalar(u8, name, '<') == null)
                probe = try std.mem.concat(a, u8, &.{ "let _ = ", name, ";\n" });
        }
        const src = try std.mem.concat(a, u8, &.{
            next.items,                                "\nfn __blaze_value<T>(x:T)->T{x}\nfn main() -> i64 {\n",
            next.bindings,                             probe,
            if (statement) "" else "__blaze_value(\n", if (definition) "" else code,
            if (statement) "\n0" else "\n)",           "\n}\n",
        });
        var result = if (code.len == 0 and reset) Result{} else try compile(a, src);
        if (!result.ok) return result;
        if (statement) result.value = .null;
        if (definition or reset) {
            if (self.path) |path| {
                const data = try json(a, next);
                if (data.len >= max_size) return error.SessionTooLarge;
                var file = try Io.Dir.cwd().createFileAtomic(io, path, .{ .replace = true, .permissions = if (builtin.os.tag == .windows) .default_file else @fromBackingInt(@intCast(0o600)) });
                defer file.deinit(io);
                try file.file.writeStreamingAll(io, data);
                try file.file.sync(io);
                try file.replace(io);
            } else {
                try self.items.ensureTotalCapacity(self.pool, next.items.len);
                try self.bindings.ensureTotalCapacity(self.pool, next.bindings.len);
                if (reset or item) {
                    self.items.clearRetainingCapacity();
                    self.items.appendSliceAssumeCapacity(next.items);
                }
                if (reset or binding) {
                    self.bindings.clearRetainingCapacity();
                    self.bindings.appendSliceAssumeCapacity(next.bindings);
                }
            }
        }
        return result;
    }
};

const Method = enum { check, @"store.status", @"toolchain.list", @"env.generations" };
fn rpc(init: Init, method: Method, path: Bytes) !Bytes {
    const a = init.arena.allocator();
    var buf: Io.Writer.Allocating = .init(a);
    const out = &buf.writer;
    const rc = switch (method) {
        .check => {
            if (path.len == 0) return error.MissingPath;
            const start = Io.Clock.Timestamp.now(init.io, .boot);
            var ws = try workspace.Workspace.loadFromPath(init.gpa, init.io, path);
            defer ws.deinit(init.gpa);
            var res = try resolve.resolveWorkspace(init.gpa, &ws);
            defer res.deinit(init.gpa);
            var tc = try typeck.checkWorkspace(init.gpa, &ws, &res);
            defer tc.deinit(init.gpa);
            const errors = ws.totalParseErrors() + ws.totalInvalidTokens() + res.error_count + tc.error_count;
            return json(a, .{ .ok = errors == 0, .files = ws.files.len, .items = res.items.len, .fns = ws.totalFns(), .errors = errors, .elapsed_ms = common.elapsedMs(start, .now(init.io, .boot)) });
        },
        .@"store.status" => try @import("store_cmd.zig").cmdStore(init, &.{ "status", "--json" }, out),
        .@"toolchain.list" => try @import("toolchain_cmd.zig").command(init, "toolchain", &.{ "list", "--json" }, out),
        .@"env.generations" => try @import("env_cmd.zig").command(init, &.{ "generations", "--json" }, out),
    };
    if (rc != 0) return error.CommandFailed;
    return trim(buf.written());
}

const tools =
    \\{"tools":[{"name":"blaze_eval","description":"Evaluate Blaze source in a session","inputSchema":{"type":"object","required":["code"],"properties":{"code":{"type":"string"},"session":{"type":"string"},"reset":{"type":"boolean"}}}},
    \\{"name":"blaze_rpc","description":"Query Blaze. check requires params.path","inputSchema":{"type":"object","required":["method"],"properties":{"method":{"type":"string","enum":["check","store.status","toolchain.list","env.generations"]},"params":{"type":"object","properties":{"path":{"type":"string"}}}}}}]}
;
fn field(v: V, key: Bytes) ?V {
    return if (v == .object) v.object.get(key) else null;
}
fn string(v: V, key: Bytes) ?Bytes {
    const x = field(v, key) orelse return null;
    return if (x == .string) x.string else null;
}
fn fault(a: A, id: V, code: i32, message: Bytes) !Bytes {
    return json(a, .{ .jsonrpc = "2.0", .id = id, .@"error" = .{ .code = code, .message = message } });
}
const Server = struct {
    pool: A,
    sessions: std.StringHashMapUnmanaged(Session) = .empty,

    fn call(self: *Server, init: Init, params: V) !Bytes {
        const a = init.arena.allocator();
        const name = string(params, "name") orelse return error.InvalidParams;
        const args = field(params, "arguments") orelse return error.InvalidParams;
        if (eq(name, "blaze_rpc")) {
            const method = std.meta.stringToEnum(Method, string(args, "method") orelse return error.InvalidParams) orelse return error.InvalidParams;
            const p = field(args, "params");
            if (p != null and p.? != .object) return error.InvalidParams;
            return rpc(init, method, string(p orelse .null, "path") orelse "");
        }
        if (!eq(name, "blaze_eval")) return error.UnknownTool;
        const code = string(args, "code") orelse return error.InvalidParams;
        const id = field(args, "session") orelse V{ .string = "default" };
        const reset = field(args, "reset") orelse V{ .bool = false };
        if (id != .string or reset != .bool) return error.InvalidParams;
        const slot = try self.sessions.getOrPut(self.pool, id.string);
        if (!slot.found_existing) {
            slot.key_ptr.* = try self.pool.dupe(u8, id.string);
            slot.value_ptr.* = .{ .id = slot.key_ptr.*, .pool = self.pool };
        }
        return json(a, try slot.value_ptr.eval(a, init.io, code, reset.bool));
    }

    fn reply(self: *Server, init: Init, line: Bytes) !?Bytes {
        const a = init.arena.allocator();
        const req = std.json.parseFromSliceLeaky(V, a, line, .{}) catch return try fault(a, .null, -32700, "Parse error");
        const id = field(req, "id") orelse V.null;
        const method = string(req, "method") orelse return try fault(a, .null, -32600, "Invalid Request");
        if (!eq(string(req, "jsonrpc") orelse "", "2.0") or (id != .null and id != .integer and id != .string and id != .float)) return try fault(a, .null, -32600, "Invalid Request");
        if (field(req, "id") == null or eq(method, "notifications/initialized")) return null;
        if (eq(method, "initialize")) return try json(a, .{ .jsonrpc = "2.0", .id = id, .result = .{ .protocolVersion = "2024-11-05", .serverInfo = .{ .name = "blaze", .version = @import("../store/toolchain.zig").current_version }, .capabilities = .{ .tools = struct {}{} } } });
        if (eq(method, "tools/list")) return try json(a, .{ .jsonrpc = "2.0", .id = id, .result = try std.json.parseFromSliceLeaky(V, a, tools, .{}) });
        if (!eq(method, "tools/call")) return try fault(a, id, -32601, "Method not found");
        const payload = self.call(init, field(req, "params") orelse .null) catch |err| return try fault(a, id, -32602, @errorName(err));
        const parsed = try std.json.parseFromSliceLeaky(V, a, payload, .{});
        const ok = field(parsed, "ok") orelse V{ .bool = true };
        return try json(a, .{ .jsonrpc = "2.0", .id = id, .result = .{ .content = .{.{ .type = "text", .text = payload }}, .isError = ok == .bool and !ok.bool } });
    }
};

fn display(init: Init, s: *Session, out: *Io.Writer, code: Bytes, reset: bool, machine: bool) !u8 {
    const a = init.arena.allocator();
    const query: ?Method = if (eq(code, ":store")) .@"store.status" else if (std.mem.startsWith(u8, code, ":check ")) .check else null;
    if (query) |method| {
        const data = rpc(init, method, trim(code[6..])) catch |err| {
            try out.print("{s}\n", .{try json(a, try Result.failure(a, @errorName(err)))});
            return 1;
        };
        try out.print("{s}\n", .{data});
        return 0;
    }
    const result = if (eq(code, ":reset")) try s.eval(a, init.io, "", true) else try s.eval(a, init.io, code, reset);
    if (machine) {
        try out.print("{s}\n", .{try json(a, result)});
    } else if (!result.ok) {
        for (result.diagnostics) |d| try out.print("{s} {s} {s}\n", .{ d.kind, d.symbol, d.message });
    } else {
        try out.writeAll(result.stdout);
        switch (result.value) {
            .string => |defs| try out.writeAll(defs),
            .null => if (result.stdout.len == 0) try out.writeAll("ok\n"),
            else => try out.print("{s}\n", .{try json(a, result.value)}),
        }
    }
    return @intFromBool(!result.ok);
}

pub fn run(init: Init, cmd: Bytes, args: []const Bytes, out: *Io.Writer) !u8 {
    const pool = init.arena.allocator();
    const io = init.io;
    var session: Session = .{ .pool = pool };
    var machine = false;
    var reset = false;
    var code: ?Bytes = null;
    for (args) |arg| {
        if (eq(arg, "--json")) machine = true else if (eq(arg, "--reset")) reset = true else if (std.mem.startsWith(u8, arg, "--session=")) {
            const id = arg[10..];
            if (id.len == 0 or id.len > 128) return error.InvalidSession;
            for (id) |c| if (!std.ascii.isAlphanumeric(c) and c != '-' and c != '_') return error.InvalidSession;
            const home = workspace.lookupEnv(init.minimal.environ, "HOME") orelse workspace.lookupEnv(init.minimal.environ, "TMPDIR") orelse return error.MissingHome;
            const dir = try std.fs.path.join(pool, &.{ home, ".blaze", "store", "sessions" });
            try Io.Dir.cwd().createDirPath(io, dir);
            session.id = id;
            session.path = try std.fmt.allocPrint(pool, "{s}/{s}.session", .{ dir, id });
        } else if (code == null) code = arg else return error.InvalidArguments;
    }
    if (eq(cmd, "eval")) return display(init, &session, out, trim(code orelse if (reset) "" else return error.MissingCode), reset, machine);
    const mcp = eq(cmd, "mcp");
    var server: Server = .{ .pool = pool };
    const tty = !mcp and !machine and try Io.File.stdin().isTty(io);
    var input = Io.File.stdin().readerStreaming(io, try pool.alloc(u8, max_size));
    const r = &input.interface;
    while (true) {
        if (tty) {
            try out.writeAll("blaze> ");
            try out.flush();
        }
        const line = trim(try r.takeDelimiter('\n') orelse break);
        if (line.len == 0) continue;
        var arena = std.heap.ArenaAllocator.init(init.gpa);
        defer arena.deinit();
        var request = init;
        request.arena = &arena;
        if (mcp) {
            const header = "Content-Length:";
            const framed = std.ascii.startsWithIgnoreCase(line, header);
            const body = if (framed) blk: {
                const len = try std.fmt.parseInt(usize, trim(line[header.len..]), 10);
                if (len > max_size) return error.FrameTooLarge;
                while (trim(try r.takeDelimiter('\n') orelse return error.EndOfStream).len != 0) {}
                break :blk try r.take(len);
            } else line;
            const response = try server.reply(request, body) orelse continue;
            if (framed) try out.print("Content-Length: {d}\r\n\r\n", .{response.len});
            try out.writeAll(response);
            if (!framed) try out.writeByte('\n');
        } else {
            if (eq(line, ":quit")) break;
            _ = try display(request, &session, out, line, reset, machine);
            reset = false;
        }
        try out.flush();
    }
    return 0;
}

test "e2e_tests. repl JIT expressions and session rollback across reload" {
    if (!supported) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(io, ".", a);
    const path = try std.fs.path.join(a, &.{ dir, "test.session" });
    var session: Session = .{ .pool = a };
    const answer = try session.eval(a, io, "21 * 2", false);
    try std.testing.expectEqual(@as(i64, 42), answer.value.integer);
    try std.testing.expect((try session.eval(a, io, "true", false)).value.bool);
    const printed = try session.eval(a, io, "println!(\"hello\");", false);
    try std.testing.expect(printed.ok);
    try std.testing.expectEqualStrings("hello\n", printed.stdout);
    for ([_]?Bytes{ null, path }) |disk| {
        session.path = disk;
        try std.testing.expect((try session.eval(a, io, "fn sq(x: i64) -> i64 { x * x }", true)).ok);
        try std.testing.expect((try session.eval(a, io, "let b = 6;", false)).ok);
        const bad = try session.eval(a, io, "let broken = missing(;", false);
        try std.testing.expect(!bad.ok and bad.diagnostics.len > 0);
        const invalid = try session.eval(a, io, "fn bad() -> i64 { missing() }", false);
        try std.testing.expect(!invalid.ok and eq(invalid.diagnostics[0].kind, "UnknownFunction"));
        if (disk != null) session = .{ .pool = a, .path = disk };
        const value = try session.eval(a, io, "sq(b) + 6", false);
        try std.testing.expect(value.ok and value.value.integer == 42);
        try std.testing.expect((try session.eval(a, io, "", true)).ok);
        try std.testing.expectEqualStrings("", (try session.eval(a, io, ":defs", false)).value.string);
    }
}

test "e2e_tests. repl MCP round trip" {
    if (!supported) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var init: Init = undefined;
    init.arena = &arena;
    init.gpa = std.testing.allocator;
    init.io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(init.io, ".", a);
    const env = try std.fmt.allocPrintSentinel(a, "BLAZE_STORE_DIR={s}", .{root}, 0);
    init.minimal.environ = .{ .block = .{ .slice = &.{env.ptr} } };
    var server: Server = .{ .pool = a };
    try std.testing.expect(try server.reply(init,
        \\{"jsonrpc":"2.0","method":"notifications/initialized"}
    ) == null);
    const requests = [_]Bytes{
        \\{"jsonrpc":"2.0","id":1,"method":"initialize"}
        ,
        \\{"jsonrpc":"2.0","id":2,"method":"tools/list"}
        ,
        \\{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"blaze_eval","arguments":{"code":"21 * 2"}}}
        ,
        \\{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"blaze_rpc","arguments":{"method":"store.status"}}}
        ,
        "{",
    };
    for (requests, [_]Bytes{ "2024-11-05", "blaze_rpc", "42", "used_store", "-32700" }) |req, needle| {
        const response = (try server.reply(init, req)).?;
        _ = try std.json.parseFromSliceLeaky(V, a, response, .{});
        try std.testing.expect(std.mem.indexOf(u8, response, needle) != null);
    }
}
